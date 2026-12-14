import numpy as np
from itertools import product

def rep(z,i,j):
    v=np.array([1.,1.]); v[1-i]=z[0]
    c=np.ones(3); free=[k for k in range(3) if k!=j];c[free]=z[1:]
    dv=np.zeros((2,3));dv[1-i,0]=1
    dc=np.zeros((3,3));dc[free,[1,2]]=1
    return v,c,dv,dc

def change(v,c,i,j):
    c=c.copy();c[0]*=v[i];v=v/v[i];c/=c[j]
    return np.r_[v[1-i],c[[k for k in range(3) if k!=j]]]

def best(v,c):
    i=int(np.argmax(abs(v)));d=c.copy();d[0]*=v[i]
    return i,int(np.argmax(abs(d)))

def pred(X,v,c,dv=None,dc=None):
    w=np.r_[c[0]*v,c[1:]]
    l=np.linalg.norm(v);m=np.linalg.norm(w);q=v/l;r=w/m
    y=X[:,:2]@q; a=y[:,None]*q; b=np.tanh(a)
    S=np.c_[b,X[:,2:]]; k=S@r; f=k[:,None]*r
    if dv is None:return f
    dw=np.r_[c[0]*dv+v[:,None]*dc[0],dc[1:]]
    dq=(dv-q[:,None]*(q@dv))/l
    dr=(dw-r[:,None]*(r@dw))/m
    db=(1-b*b)[:,:,None]*((X[:,:2]@dq)[:,None,:]*q[None,:,None]+y[:,None,None]*dq)
    dk=S@dr+np.einsum('nip,i->np',db,r[:2])
    jac=dk[:,None,:]*r[None,:,None]+k[:,None,None]*dr
    return f,jac,dq.T@dq+dr.T@dr

ms=['fixed','best-fixed','aligned-fixed','atlas','metric-atlas','sphere']
def fit(X,Y,v,c,method,eta,lim):
    sphere=method=='sphere'
    i,j=(best(v,c) if method=='best-fixed' else (1,1) if method=='aligned-fixed' else (0,0))
    if not sphere:z=change(v,c,i,j)
    else:
        c=np.r_[c[0]*np.linalg.norm(v),c[1:]];v=v/np.linalg.norm(v);c=c/np.linalg.norm(c)
    nsw=0;diff=0; used=0
    for it in range(lim):
        if sphere:
            dv=np.c_[np.eye(2)-np.outer(v,v),np.zeros((2,3))]
            dc=np.c_[np.zeros((3,2)),np.eye(3)-np.outer(c,c)]
        else: v,c,dv,dc=rep(z,i,j)
        yh,J,G=pred(X,v,c,dv,dc); R=yh-Y
        L=np.sum(R*R)/len(X)
        g=2*np.einsum('ni,nip->p',R,J)/len(X)
        d=np.linalg.solve(G,g) if method=='metric-atlas' else g
        s=g@d
        if not np.isfinite(s) or s<1e-14: break
        h=eta
        while h>2**-24 and used<3*lim:
            if sphere:
                vp=v-h*d[:2];cp=c-h*d[2:];vp/=np.linalg.norm(vp);cp/=np.linalg.norm(cp)
            else: zp=z-h*d;vp,cp,*_=rep(zp,i,j)
            e=pred(X,vp,cp)-Y;L2=np.sum(e*e)/len(X);used+=1
            if L2<=L-1e-4*h*s+1e-14:break
            h*=.5
        if h<=2**-24 or used>=3*lim:break
        if sphere:v,c=vp,cp
        else:
            z=zp
            if method in ('atlas','metric-atlas'):
                ii,jj=best(vp,cp)
                p=pred(X,vp,cp)
                z1=change(vp,cp,ii,jj)
                before=np.max(abs(z));after=np.max(abs(z1))
                if (i,j)!=(ii,jj) and (before>1.6 or after<before*.5):
                    i,j,z=ii,jj,z1;nsw+=1
                    va,ca,*_=rep(z,i,j)
                    diff=max(diff,np.max(np.abs(p-pred(X,va,ca))))
    if not sphere: v,c,*_=rep(z,i,j)
    return v,c,nsw,diff

def case(seed,group):
    rng=np.random.default_rng(seed)
    # Nonzero arrow; target family chosen before samples are drawn.
    if group=='boundary':
        v=np.array([rng.uniform(.025,.10),1.])
        c=np.array([rng.uniform(.55,.95),1.,rng.uniform(-.22,.22)])
    else:
        th=rng.uniform(-np.pi,np.pi);v=np.array([np.cos(th),np.sin(th)])
        c=rng.normal(size=3);c[0]=np.copysign(max(.40,abs(c[0])),c[0]);c/=np.linalg.norm(c)
    u=np.array([1.,rng.uniform(.45,.85)])
    b=np.array([1.,rng.uniform(.50,.85),rng.uniform(-.3,.3)])
    X=rng.normal(size=(256,4)); X[:,2:]*=.75
    Xt=rng.normal(size=(512,4));Xt[:,2:]*=.75
    Y=pred(X,v,c)+.02*rng.normal(size=(256,4));Yt=pred(Xt,v,c)
    return X,Y,Xt,Yt,u,b

def run(seed,group,m,eta,lim):
    X,Y,T,Yt,u,b=case(seed,group)
    v,c,n,d=fit(X,Y,u,b,m,eta,lim)
    return np.sqrt(np.mean((pred(T,v,c)-Yt)**2)),n,d

if __name__=='__main__':
    steps=[.15,.5,1.5,4.]
    chosen={}
    for m in ms:
        q=[(np.median([run(k,g,m,eta,160)[0] for k in range(618,622) for g in ('boundary','random')]),eta) for eta in steps]
        chosen[m]=min(q)[1]
        print('dev',m,chosen[m],q,flush=True)
    for g in ('boundary','random'):
        for m in ms:
            q=np.array([run(k,g,m,chosen[m],160) for k in range(624,636)])
            print(g,m,'med',np.median(q,0),'rmse<.005',sum(q[:,0]<.005),'switch runs',sum(q[:,1]>0),'maxdrift',max(q[:,2]), 'rmse',np.round(q[:,0],5),flush=True)
    # Verify all six chart descriptions of a common parameter and the loss-Jacobian.
    rng=np.random.default_rng(9331)
    X=rng.normal(size=(40,4)); v=np.array([.6,1]);c=np.array([.7,.8,-.9])
    P=pred(X,v,c)
    for i,j in product(range(2),range(3)):
        z=change(v,c,i,j);a,b,dv,dc=rep(z,i,j)
        f,J,G=pred(X,a,b,dv,dc)
        assert np.max(abs(f-P))<1e-14
        for k in range(3):
            dz=np.eye(3)[k]*1e-6
            fd=(pred(X,*rep(z+dz,i,j)[:2])-pred(X,*rep(z-dz,i,j)[:2]))/(2e-6)
            assert np.max(abs(fd-J[:,:,k]))<1e-8
        assert np.linalg.eigvalsh(G)[0]>0
