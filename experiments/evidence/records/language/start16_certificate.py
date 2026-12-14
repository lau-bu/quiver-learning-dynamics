"""Interval checks and replay for the Start 16 Euclidean flow certificate."""
from pathlib import Path
import hashlib, json, sys
import numpy as np
from verified_intervals import Interval, as_interval as I, exp_negative, matmul

BASE = Path(__file__).resolve().parent / 'feature_reconstruction'
OUT = BASE / 'start16_certificate'
OUT.mkdir(exist_ok=True)
source = BASE / 'lowdim_features.npz'
digest = hashlib.sha256(source.read_bytes()).hexdigest()
assert digest == '652793e75a487918b1d7059bc94bc12ec20806b13de956740f2f0cde9b8248b1'
with np.load(source) as data:
    A = np.ascontiguousarray(data['A4'][data['split']=='fit'])
assert A.shape == (7544,4)
def save(name, obj):
    (OUT/name).write_text(json.dumps(obj,indent=2,allow_nan=False)+'\n',encoding='utf-8')
def load(path):
    return json.loads(path.read_text(encoding='utf-8'))
def rat(n,d=1000): return I(n)/d
def bounds(x): return [float(x.lo),float(x.hi)]
def tanh(t):
    def endpoint(x):
        e=exp_negative(I(abs(x)*2))
        return ((1-e)/(1+e))*np.sign(x)
    return Interval(endpoint(t.lo).lo,endpoint(t.hi).hi)

def moment(z):
    # M(z) and half its derivative. z is a vector of intervals.
    x,y=I(A[:,0]),I(A[:,1])
    z=z[:,None]
    R=1+z*z
    Y=z*x+y
    t=Y/R
    dt=(x-2*z*t)/R
    f,g=tanh(z*t),tanh(t)
    E=Y-z*f-g
    dE=x-f-z*(1-f*f)*(t+z*dt)-(1-g*g)*dt
    return (Y*Y-E*E).sum(axis=1)/len(A),(Y*x-E*dE).sum(axis=1)/len(A)

def covariance():
    C=matmul(A.T,A)/len(A)
    return C,(-C[0,2],-C[1,2],-C[0,3],-C[1,3],C[2,2],C[2,3],C[3,3])

def verify_tail(C,coeff):
    p,q,u,v,H,h,J=coeff
    z=rat(700)
    M,P=moment(z.reshape(1))
    M,P=M[0],P[0]
    R=1+z*z
    c=[R*P-z*M,R*p-2*z*(p*z+q),2*z*(u*z+v)-R*u,P-z*H,2*z*h,P-z*J,p-u]
    assert all(t.lo > rat(b).hi for t,b in zip(c,[439,184,173,21,658,209,311]))
    assert (p-u).lo>0 and ((p-u)*z+q-v).lo>0
    assert (H-J).lo>.26 and h.lo>.47 and (J-h).hi<.44 and min(u.lo,v.lo)>.19
    assert (H-h).lo>.705 and q.lo>0
    for start,lb in [(z,.33),(rat(1300),.43)]:
        assert min(p.lo,((p*start+q)/(1+start*start).sqrt()).lo)>lb
    assert (C[0,0]+C[0,1]).hi<1.32 and C[0,0].lo>C[1,1].hi and C[0,1].lo>0
    assert (C[1,1]+(C[0,0]-C[1,1])*rat(1690)/rat(2690)+C[0,1]).hi<1.08
    for k,b in [(rat(330),rat(375)),(rat(430),rat(615))]:
        assert (H-J-4*b*b*b/(27*k*k)).lo>.06
    return [float(t.lo) for t in c]

def verify_exit():
    # All 128 draws equal fitting row 5 (zero based), at the first step.
    z,a,w=I(.09539490001672651),I(.6809306887186897),I(.7159686192357536)
    slack=[z-rat(90),rat(700)-z,a-rat(740)+rat(700)*z,rat(640)+rat(750)*z-a,
           w-rat(665)-rat(480)*z,rat(610)+rat(2200)*z-w]
    assert min(s.lo for s in slack)>rat(5).hi
    x,y,b,c=map(I,A[5])
    R=1+z*z
    Y=z*x+y
    t=Y/R
    E=Y-z*tanh(z*t)-tanh(t)
    D=R*a*a+w*w+1
    B=a*Y-w*b+c
    N=B*B-a*a*E*E
    # Bound both z and w to exclude the union.
    dt=(x-2*z*t)/R
    dE=x-tanh(z*t)-z*(1-tanh(z*t)*tanh(z*t))*(t+z*dt)-(1-tanh(t)*tanh(t))*dt
    zn=z+rat(300)*((B*a*x-a*a*E*dE)*D-z*a*a*N)/(2*D*D)
    wn=w+rat(300)*(-B*b*D-w*N)/(2*D*D)
    assert zn.hi<.7 and (wn-rat(665)-rat(480)*zn).hi<-.08
    return dict(initial=[float(i.lo) for i in (z,a,w)],initial_min_slack_lower=min(float(i.lo) for i in slack),
                row_zero_based=5,next_z=bounds(zn),next_w=bounds(wn))

def field(z,a,w,M,P,coeff):
    p,q,u,v,H,h,J=coeff
    R=1+z*z
    K,G=p*z+q,u*z+v
    D=R*a*a+w*w+1
    N=M*a*a+2*a*(K*w-G)+H*w*w-2*h*w+J
    return ((P*a*a+a*(p*w-u))*D-z*a*a*N,
            (M*a+K*w-G)*D-R*a*N,
            (K*a+H*w-h)*D-w*N)

def corridor(n=128,bins=128):
    C,coeff=covariance()
    p,q,u,v,H,h,J=coeff
    grid=rat(90)+rat(610)*I(np.arange(n+1))/n
    Z=Interval(grid.lo[:-1],grid.hi[1:])
    mesh=np.arange(bins+1)/bins
    T=Interval(mesh[:-1],mesh[1:])[None,:]
    margins=np.full(5,np.inf)
    for first in range(0,n,8):
        z=Z[first:first+8]
        M,P=moment(z)
        z,M,P=z[:,None],M[:,None],P[:,None]
        b,t=rat(740)-rat(700)*z,rat(640)+rat(750)*z
        l,r=rat(665)+rat(480)*z,rat(610)+rat(2200)*z
        a,w=b+(t-b)*T,l+(r-l)*T
        dz,da,_=field(z,b,w,M,P,coeff)
        va=da+rat(700)*dz
        dz,da,_=field(z,t,w,M,P,coeff)
        vb=rat(750)*dz-da
        dz,_,dw=field(z,a,l,M,P,coeff)
        vc=dw-rat(480)*dz
        dz,_,dw=field(z,a,r,M,P,coeff)
        vd=rat(2200)*dz-dw
        # Prove z increases throughout the corridor. Factor dz/a as a
        # polynomial in a, with separately bounded coefficients.
        R=1+z*z
        K,G=p*z+q,u*z+v
        c3=R*P-z*M
        c2=R*(p*w-u)-2*z*(K*w-G)
        c1=(P-z*H)*w*w+2*z*h*w+P-z*J
        c0=(p*w-u)*(w*w+1)
        vz=c3*Interval(b.lo,t.hi)*Interval(b.lo,t.hi)*Interval(b.lo,t.hi)+c2*Interval(b.lo,t.hi)*Interval(b.lo,t.hi)+c1*Interval(b.lo,t.hi)+c0
        margins=np.minimum(margins,[np.min(e.lo) for e in (va,vb,vc,vd,vz)])
        if first%64==0:print(first,margins,flush=True)
    M,P=moment(rat(np.array([700])))
    report=dict(data_sha256=digest,rows=len(A),covariance_lower=C.lo.tolist(),covariance_upper=C.hi.tolist(),
                tail_coefficients_lower=verify_tail(C,coeff),possible_exit=verify_exit(),
                M_at_07=bounds(M[0]),half_Mprime_at_07=bounds(P[0]),z_bins=n,face_bins=bins,
                margins=dict(zip(['lower_a','upper_a','lower_w','upper_w','dz_over_a'],margins.tolist())))
    print(report,flush=True)
    assert np.all(margins>0)
    if (n,bins)==(128,128):
        assert np.all(margins>rat(np.array([37,354,33,419,427])).hi)
    save('corridor.json',report)

if __name__=='__main__':
    corridor(*map(int,sys.argv[1:]))
