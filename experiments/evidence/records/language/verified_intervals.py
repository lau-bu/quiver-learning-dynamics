"""Outward binary64 intervals with Arb trigonometry and bounded-remainder exponentials.

Matmul/sum bounds assume IEEE754 round-to-nearest binary64 arithmetic, including
fused multiply-add, without overflow. Dot products of length k use the deliberately
loose bound 8(k+1)*eps, plus a normal-underflow allowance. This dominates the usual
gamma_(2k) bound in the permitted range. No unbounded-error libm exponential is used.
The mathematical inputs are the exact stored binary64 coefficients.
"""
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import math
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tmp'/'verification-deps'))
from flint import arb, fmpq, ctx

EPS=np.finfo(np.float64).eps
TINY=np.finfo(np.float64).tiny
def down(x):return np.nextafter(np.asarray(x,dtype=np.float64),-np.inf)
def up(x):return np.nextafter(np.asarray(x,dtype=np.float64),np.inf)

def error_factor(k):
    value=8*(int(k)+1)*EPS
    if value>=.01:raise ValueError('Dot/reduction length exceeds the verified range')
    return float(up(value))

def upper_sum_nonnegative(a,axis=None,keepdims=False):
    a=np.asarray(a,dtype=float)
    if np.any(a<0):raise ValueError('Nonnegative array required')
    axes=tuple(range(a.ndim)) if axis is None else ((axis,) if isinstance(axis,int) else axis)
    k=math.prod(a.shape[i] for i in axes)
    result=np.sum(a,axis=axis,keepdims=keepdims)
    return up(up(result*up(1+error_factor(k)))+up(8*(k+1)*TINY))

def upper_dot_nonnegative(a,b):
    a,b=np.asarray(a,dtype=float),np.asarray(b,dtype=float)
    if np.any(a<0) or np.any(b<0):raise ValueError('Nonnegative arrays required')
    k=a.shape[-1]
    result=a@b
    return up(up(result*up(1+error_factor(k)))+up(8*(k+1)*TINY))

@dataclass
class Interval:
    lo:np.ndarray
    hi:np.ndarray
    def __post_init__(self):
        self.lo=np.asarray(self.lo,dtype=float);self.hi=np.asarray(self.hi,dtype=float)
    def __add__(self,other):
        other=as_interval(other);return Interval(down(self.lo+other.lo),up(self.hi+other.hi))
    __radd__=__add__
    def __neg__(self):return Interval(-self.hi,-self.lo)
    def __sub__(self,other):return self+-as_interval(other)
    def __rsub__(self,other):return as_interval(other)+-self
    def __mul__(self,other):
        other=as_interval(other)
        lower=np.asarray(self.lo*other.lo);upper=lower.copy()
        for left,right in ((self.lo,other.hi),(self.hi,other.lo),(self.hi,other.hi)):
            product=left*right
            np.minimum(lower,product,out=lower);np.maximum(upper,product,out=upper)
        return Interval(down(lower),up(upper))
    __rmul__=__mul__
    def reciprocal(self):
        if np.any((self.lo<=0)&(self.hi>=0)):raise ValueError('Interval division by zero')
        return Interval(down(1/self.hi),up(1/self.lo))
    def __truediv__(self,other):return self*as_interval(other).reciprocal()
    def __getitem__(self,key):return Interval(self.lo[key],self.hi[key])
    @property
    def T(self):return Interval(self.lo.T,self.hi.T)
    def reshape(self,*shape):return Interval(self.lo.reshape(*shape),self.hi.reshape(*shape))
    def sum(self,axis=None,keepdims=False):
        axes=tuple(range(self.lo.ndim)) if axis is None else ((axis,) if isinstance(axis,int) else axis)
        k=math.prod(self.lo.shape[i] for i in axes)
        errors=[]
        for a in (self.lo,self.hi):
            errors.append(up(error_factor(k)*upper_sum_nonnegative(abs(a),axis,keepdims)+up(8*(k+1)*TINY)))
        return Interval(down(np.sum(self.lo,axis=axis,keepdims=keepdims)-errors[0]),
                        up(np.sum(self.hi,axis=axis,keepdims=keepdims)+errors[1]))
    def midpoint_radius(self):
        center=self.lo*.5+self.hi*.5
        radius=up(np.maximum(center-self.lo,self.hi-center))
        return center,radius
    def sqrt(self):
        if np.any(self.hi<0):raise ValueError('Negative square-root interval')
        return Interval(np.maximum(0.,down(np.sqrt(np.maximum(0.,self.lo)))),up(np.sqrt(np.maximum(0.,self.hi))))
    def finite(self):
        return bool(np.all(np.isfinite(self.lo)) and np.all(np.isfinite(self.hi)) and np.all(self.lo<=self.hi))

def as_interval(x):return x if isinstance(x,Interval) else Interval(x,x)

def matmul(a,b):
    a,b=as_interval(a),as_interval(b)
    ac,ar=a.midpoint_radius();bc,br=b.midpoint_radius()
    k=ac.shape[-1]
    center=ac@bc
    radius=up(upper_dot_nonnegative(abs(ac),br)+upper_dot_nonnegative(ar,abs(bc)))
    radius=up(radius+upper_dot_nonnegative(ar,br))
    rounding=up(error_factor(k)*upper_dot_nonnegative(abs(ac),abs(bc))+up(8*(k+1)*TINY))
    radius=up(radius+rounding)
    return Interval(down(center-radius),up(center+radius))

def norm_upper(x):
    x=as_interval(x)
    maximum=np.maximum(abs(x.lo),abs(x.hi))
    return float(up(np.sqrt(upper_sum_nonnegative(up(maximum*maximum)))))

def exact_arb(x):
    n,d=float(x).as_integer_ratio()
    return arb(fmpq(n,d))

def arb_float_bound(value,upper):
    endpoint=value.upper() if upper else value.lower()
    mantissa,exponent=endpoint.man_exp()
    mantissa,exponent=int(mantissa),int(exponent)
    rational=Fraction(mantissa*(1<<exponent),1) if exponent>=0 else Fraction(mantissa,1<<(-exponent))
    result=float(rational)
    return float(up(result) if upper else down(result))

def trig_box(theta,radii=None,boundary_index=None,chart_center=None):
    ctx.prec=160
    theta=np.asarray(theta,dtype=float)
    radii=np.zeros_like(theta) if radii is None else np.asarray(radii,dtype=float)
    co_lo=[];co_hi=[];si_lo=[];si_hi=[]
    for j,(center,radius) in enumerate(zip(theta,radii)):
        if j==boundary_index:
            angle=exact_arb(chart_center)
            co,si=-angle.sin(),angle.cos()
        else:
            interval=exact_arb(float(down(center-radius))).union(exact_arb(float(up(center+radius))))
            co,si=interval.cos(),interval.sin()
        co_lo.append(arb_float_bound(co,False));co_hi.append(arb_float_bound(co,True))
        si_lo.append(arb_float_bound(si,False));si_hi.append(arb_float_bound(si,True))
    return Interval(co_lo,co_hi),Interval(si_lo,si_hi)

def _exp_negative_squaring(x):
    """Enclose exp(-x) for nonnegative x using positive Taylor sums and squaring."""
    x=as_interval(x)
    maximum=float(np.max(x.hi))
    if maximum>600 or np.min(x.lo)<0:raise ValueError('Exponential input outside verified finite range')
    k=0
    while maximum/(2.**k)>.25:k+=1
    u=x/(2.**k)
    if np.max(u.hi)>.5:raise AssertionError('Taylor range reduction failed')
    term=as_interval(np.ones_like(x.lo));total=term
    for j in range(1,19):
        term=term*u/j
        total=total+term
    # For 0<=u<=1/2, the tail after degree18 is <=2*(1/2)^19/19! <2^-72.
    total=Interval(total.lo,up(total.hi+2.**-72))
    for _ in range(k):total=total*total
    return total.reciprocal()

def exp_negative(x):
    """Enclose exp(-x); logarithmic range reduction avoids amplified error near zero."""
    x=as_interval(x)
    if np.max(x.hi)>600 or np.min(x.lo)<0:raise ValueError('Exponential input outside verified finite range')
    ctx.prec=160
    logarithm=arb(2).log()
    log2=Interval(arb_float_bound(logarithm,False),arb_float_bound(logarithm,True))
    # This approximate choice of integer affects efficiency only; check the exact enclosed remainder.
    midpoint,_=x.midpoint_radius()
    n=np.rint(midpoint/math.log(2)).astype(np.int64)
    remainder=x-as_interval(n)*log2
    if np.max(np.maximum(abs(remainder.lo),abs(remainder.hi)))>.5:
        return _exp_negative_squaring(x)
    u=-remainder
    polynomial=as_interval(np.ones_like(x.lo))
    for j in range(18,0,-1):polynomial=1+(u/j)*polynomial
    polynomial=Interval(down(polynomial.lo-2.**-72),up(polynomial.hi+2.**-72))
    result=polynomial*np.ldexp(np.ones_like(x.lo),-n)
    # x>=0 implies exp(-x)<=1, independent of numerical enclosure width.
    return Interval(np.maximum(0.,result.lo),np.minimum(1.,result.hi))

def loss_derivative_bounds(obj,theta,radii=None,boundary_index=None,chart_center=None,chunk=128,heartbeat=None):
    """Enclose the complete gradient and Hessian over an angular box, all data/classes."""
    co,si=trig_box(theta,radii,boundary_index,chart_center)
    O0,O1=as_interval(obj.O0),as_interval(obj.O1)
    o=co[:,None]*O0+si[:,None]*O1
    op=-si[:,None]*O0+co[:,None]*O1
    total_g=as_interval(np.zeros(obj.blocks));total_h=as_interval(np.zeros((obj.blocks,obj.blocks)))
    for first in range(0,obj.nexamples,chunk):
        if heartbeat:heartbeat()
        last=min(first+chunk,obj.nexamples)
        h0,h1=as_interval(obj.H0[first:last]),as_interval(obj.H1[first:last])
        h=h0*co+h1*si;hp=-h0*si+h1*co
        logits=as_interval(obj.A[first:last])+matmul(h,o)
        shift=np.max(logits.hi,axis=1,keepdims=True)
        positive=as_interval(shift)-logits
        positive=Interval(np.maximum(0.,positive.lo),positive.hi)
        exponential=exp_negative(positive)
        probability=exponential/exponential.sum(axis=1,keepdims=True)
        probability=Interval(np.maximum(0.,probability.lo),np.minimum(1.,probability.hi))
        derivative=hp[:,None,:]*o.T[None,:,:]+h[:,None,:]*op.T[None,:,:]
        second=2*(hp[:,None,:]*op.T[None,:,:]-h[:,None,:]*o.T[None,:,:])
        mean=(probability[:,:,None]*derivative).sum(axis=1)
        target=derivative[np.arange(last-first),obj.y[first:last],:]
        total_g=total_g+(mean-target).sum(axis=0)
        weighted=probability[:,:,None]*derivative
        cov=matmul(derivative.reshape(-1,obj.blocks).T,weighted.reshape(-1,obj.blocks))-matmul(mean.T,mean)
        residual=Interval(probability.lo.copy(),probability.hi.copy())
        ix=(np.arange(last-first),obj.y[first:last])
        residual.lo[ix]=down(residual.lo[ix]-1);residual.hi[ix]=up(residual.hi[ix]-1)
        diagonal=(residual[:,:,None]*second).sum(axis=(0,1))
        cov.lo[np.diag_indices(obj.blocks)]=down(cov.lo.diagonal()+diagonal.lo)
        cov.hi[np.diag_indices(obj.blocks)]=up(cov.hi.diagonal()+diagonal.hi)
        total_h=total_h+cov
    gradient=total_g/obj.nexamples;hessian=total_h/obj.nexamples
    hessian=Interval(np.maximum(hessian.lo,hessian.lo.T),np.minimum(hessian.hi,hessian.hi.T))
    if not gradient.finite() or not hessian.finite():raise FloatingPointError('Nonfinite or inconsistent enclosure')
    return gradient,hessian

def global_amplitudes(obj):
    hr=(as_interval(obj.H0)*obj.H0+as_interval(obj.H1)*obj.H1).sqrt().hi
    on=(as_interval(obj.O0)*obj.O0+as_interval(obj.O1)*obj.O1).sqrt().hi.max(axis=1)
    return up(up(hr*on)*.5)

def global_hessian_upper(obj):
    """Absolute global angular-Hessian bound, including all softmax coupling."""
    amplitude=global_amplitudes(obj)
    result=(as_interval(upper_dot_nonnegative(amplitude.T,amplitude))*4/obj.nexamples).hi
    extra=(as_interval(upper_sum_nonnegative(amplitude,axis=0))*8/obj.nexamples).hi
    result[np.diag_indices(obj.blocks)]=up(result.diagonal()+extra)
    return result

def hessian_variation_upper(amplitude,radii):
    """Global third-derivative bound integrated along any segment in an angular box."""
    M=np.asarray(amplitude);r=np.asarray(radii);n=len(M)
    weighted_radius=upper_dot_nonnegative(M,r[:,None])
    gram=as_interval(upper_dot_nonnegative(M.T,M))/n
    first=as_interval(upper_dot_nonnegative(M.T,up(M*weighted_radius)))*64/n
    other=gram*(as_interval(r[:,None])+r[None,:])*8
    result=(first+other).hi
    diagonal=(as_interval(upper_sum_nonnegative(up(M*weighted_radius),axis=0))*8/n
        +as_interval(upper_sum_nonnegative(M,axis=0))*as_interval(r)*16/n).hi
    result[np.diag_indices(len(r))]=up(result.diagonal()+diagonal)
    return result

def gershgorin_bounds(matrix):
    matrix=as_interval(matrix)
    off=np.maximum(abs(matrix.lo),abs(matrix.hi)).copy();np.fill_diagonal(off,0.)
    radii=upper_sum_nonnegative(off,axis=1)
    return float(np.min(down(matrix.lo.diagonal()-radii))),float(np.max(up(matrix.hi.diagonal()+radii)))

def original_chart_metric_lower(theta,radii,centers,exclude):
    # The subtraction itself is rounded: enlarge the input radii to cover it.
    diff=as_interval(theta)-as_interval(centers)
    mid,rad=diff.midpoint_radius()
    co,_=trig_box(mid,up(rad+np.asarray(radii)))
    lower=np.where(co.lo>0,co.lo,np.where(co.hi<0,-co.hi,0.))
    lower=down(down(lower*lower)*down(lower*lower))
    return max(0.,float(np.min(np.delete(lower,exclude))))

def verify_boundary_minimum(obj,theta,block,center,centers,heartbeat=None,save_attempt=None,cache_dir=None,refine=False):
    """Prove a nearby transverse minimum and a closed invariant region when bounds permit."""
    theta=np.asarray(theta,dtype=float);indices=np.delete(np.arange(obj.blocks),block)
    def bounds(label,radii,point_data=None):
        radius_array=np.zeros(obj.blocks) if radii is None else np.asarray(radii,dtype=float)
        source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        path=None if cache_dir is None else Path(cache_dir)/(label+'.npz')
        if path is not None and path.exists():
            with np.load(path) as z:
                assert np.array_equal(z['theta'],theta) and np.array_equal(z['radii'],radius_array)
                assert int(z['block'])==block and float(z['chart_center'])==center and str(z['source'])==source
                return Interval(z['gradient_lower'].copy(),z['gradient_upper'].copy()),Interval(z['hessian_lower'].copy(),z['hessian_upper'].copy())
        if point_data is None:
            gradient,hessian=loss_derivative_bounds(obj,theta,radii,block,center,heartbeat=heartbeat)
        else:
            if heartbeat:heartbeat()
            point_g,point_H,amplitude,globalH=point_data
            variation=hessian_variation_upper(amplitude,radii)
            gvariation=upper_dot_nonnegative(globalH,radii[:,None])[:,0]
            gradient=Interval(down(point_g.lo-gvariation),up(point_g.hi+gvariation))
            hessian=Interval(down(point_H.lo-variation),up(point_H.hi+variation))
        if path is not None:
            import larger_replication_base as io
            io.save_npz(path,theta=theta,radii=radius_array,block=np.array(block),chart_center=np.array(center),source=np.array(source),
                gradient_lower=gradient.lo,gradient_upper=gradient.hi,hessian_lower=hessian.lo,hessian_upper=hessian.hi)
        return gradient,hessian
    g0,H0=bounds('interval_point',None)
    Hpoint=H0[np.ix_(indices,indices)]
    midpoint,_=Hpoint.midpoint_radius()
    try:W=np.linalg.inv(np.linalg.cholesky(midpoint))
    except np.linalg.LinAlgError:
        return dict(verified=False,reason='Center transverse Hessian midpoint not positive definite',attempts=[])
    if not np.all(np.isfinite(W)):
        return dict(verified=False,reason='Nonfinite preconditioner',attempts=[])
    T=W.T
    transformed_gradient=matmul(as_interval(W),g0[indices].reshape(-1,1))
    gradient_bound=norm_upper(transformed_gradient)
    row_norm=up(np.sqrt(upper_sum_nonnegative(up(T*T),axis=1)))
    initial_radius=min(.001,.01/max(float(np.max(row_norm)),1.))
    globalH=global_hessian_upper(obj)
    amplitude=global_amplitudes(obj)
    attempts=[]
    factors=(1.,.1,.01,.001,.0001,.00001,.000001)
    point_minimum,_=gershgorin_bounds(matmul(W,matmul(Hpoint,T)))
    if refine:
        eligible=[(number,factor) for number,factor in enumerate(factors)
            if gradient_bound<float(down(down(point_minimum*(initial_radius*factor))*.125))]
        chosen=eligible[-1:] # Smallest tested neighborhood with room for the gradient error.
        if not chosen:return dict(verified=False,reason='Point gradient enclosure leaves no tested radius for direct refinement',attempts=[])
    else:chosen=list(enumerate(factors))
    for number,factor in chosen:
        radius=float(initial_radius*factor)
        radii=np.zeros(obj.blocks);radii[indices]=up(radius*row_norm)
        method='direct_interval_box' if refine else 'global_third_derivative'
        gbox,Hbox=bounds(method+'_'+str(number),radii,None if refine else (g0,H0,amplitude,globalH))
        preconditioned=matmul(W,matmul(Hbox[np.ix_(indices,indices)],T))
        minimum,maximum=gershgorin_bounds(preconditioned)
        normal=(float(gbox.lo[block]),float(gbox.hi[block]))
        direction=1 if normal[1]<0 else (-1 if normal[0]>0 else 0)
        metric_lower=original_chart_metric_lower(theta,radii,centers,block)
        threshold=float(down(down(minimum*radius)*.25))
        passed=minimum>0 and gradient_bound<threshold and direction!=0 and metric_lower>0
        attempt=dict(enclosure_method=method,radius=radius,preconditioned_hessian_lower=minimum,preconditioned_hessian_upper=maximum,
            center_transverse_gradient_upper=gradient_bound,normal_derivative_interval=normal,
            original_transverse_chart_metric_lower=metric_lower,conditions_verified=bool(passed))
        attempts.append(attempt)
        if save_attempt:save_attempt(attempt)
        if not passed:continue
        epsilon=float(down(down(down(minimum*radius)*radius)/8))
        tangent_gradient_lower=float((as_interval(2)*minimum*epsilon).sqrt().lo)
        angular_gradient_lower=float(down(tangent_gradient_lower/norm_upper(T)))
        cross_bound=norm_upper(globalH[indices,block])
        normal_margin=-normal[1] if direction==1 else normal[0]
        delta=min(.25,float((as_interval(normal_margin)/(2*globalH[block,block])).lo),
            float((as_interval(metric_lower)*angular_gradient_lower/(2*cross_bound)).lo))
        if epsilon<=0 or delta<=0 or not np.isfinite(delta):
            attempt['conditions_verified']=False
            attempt['reason']='Explicit invariant-region constants underflowed'
            continue
        ctx.prec=160
        cot=exact_arb(delta).cos()/exact_arb(delta).sin()
        return dict(verified=True,mathematical_object='Exact saved binary64 coefficients; exact original chart centers',
            block_index=int(block),normal_direction=int(direction),normal_derivative_interval=normal,
            center_theta=theta.tolist(),transverse_indices=indices.tolist(),T=T.tolist(),
            transformed_radius=radius,angular_box_radii=radii.tolist(),
            strong_convexity_lower=minimum,transformed_hessian_upper=maximum,
            center_transverse_gradient_upper=gradient_bound,sublevel_offset=epsilon,
            normal_strip_width=delta,normal_gradient_lower=float(down(normal_margin/2)),
            original_chart_metric_lower=metric_lower,transverse_boundary_gradient_lower=angular_gradient_lower,
            cot_delta_interval=[arb_float_bound(cot,False),arb_float_bound(cot,True)],
            invariant_region='sigma*z_b >= cot(delta), y=theta_center+T*s with ||s||<=r and V(y)<=V(theta_center)+epsilon; V(y)=F(missing_line,y)',
            explicit_initial_model='theta_b=p_b+sigma*(pi/2-delta/2), other theta_j=the saved center; equivalently z_b=sigma*cot(delta/2), z_j=tan(theta_j-p_j).',
            theorem_conclusion='Every Euclidean gradient-flow trajectory starting in this closed region exists globally and diverges in norm.',
            actual_trajectory_entry_verified=False,attempts=attempts)
    return dict(verified=False,reason='No tested neighborhood met all rigorous margins',
        center_transverse_gradient_upper=gradient_bound,attempts=attempts)
