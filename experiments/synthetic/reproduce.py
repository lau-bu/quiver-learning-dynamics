"""Reproduce the 1,000-sample projection-autoencoder experiment."""
import argparse
import itertools
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

I=np.eye(2)
PAIRS=list(itertools.combinations(range(4),2))
P0=(0,1)
TARGET=(2,3)
U0=np.array([[.55,.19],[-.19,.55]])

def lift(Z,p):
    rest=[j for j in range(4) if j not in p]
    Y=np.empty((4,2))
    Y[list(p)]=I
    Y[rest]=Z
    return Y,rest

def evaluate(C,Z,p):
    Y,rest=lift(Z,p)
    B=np.linalg.inv(Y.T@Y)
    P=Y@B@Y.T
    L=np.trace(C)-np.sum(C*P)
    G=-2*((C@Y-P@(C@Y))@B)[rest]
    return L,G,Y,P

def fit(C,Ctest,Z,p,intrinsic,atlas,steps=300):
    rows=[]
    switched=0
    for k in range(steps+1):
        L,G,Y,P=evaluate(C,Z,p)
        rows.append([L,np.trace(Ctest)-np.sum(Ctest*P),np.max(np.abs(Z)),P[0,0]+P[1,1]])
        if k==steps:
            break
        D=(I+Z@Z.T)@G@(I+Z.T@Z) if intrinsic else G
        slope=np.sum(G*D)
        h=.75
        while h>2**-35:
            W=Z-h*D
            L1,_,Y1,_=evaluate(C,W,p)
            if L1<=L-1e-4*h*slope+1e-14: break
            h*=.5
        if h<=2**-35: continue
        Z=W
        if atlas:
            j=max(PAIRS,key=lambda q: abs(np.linalg.det(Y1[list(q)])))
            if j!=p and abs(np.linalg.det(Y1[list(j)]))>2:
                Q=np.linalg.solve(Y1[list(j)].T,Y1.T).T
                pp=Q@np.linalg.solve(Q.T@Q,Q.T)
                pref=Y1@np.linalg.solve(Y1.T@Y1,Y1.T)
                assert np.max(np.abs(pp-pref))<1e-12
                p=j
                Z=Q[[q for q in range(4) if q not in p]]
                switched+=1
    return np.asarray(rows),switched

def samples(rng,n):
    X=rng.normal(size=(n,4))*.10
    X[:,2:]+=rng.normal(size=(n,2))*np.sqrt([1,.5])
    return X

def main(folder):
    folder.mkdir(parents=True,exist_ok=True)
    names=['Flat, fixed chart','Flat, chart switches','Grassmann, chart switches']
    modes=[(False,False),(False,True),(True,True)]
    runs=[[] for _ in names]; switch=[[] for _ in names]; refs=[]; distances=[]
    for seed in range(32):
        rng=np.random.default_rng(64101+seed)
        X=samples(rng,1000)
        test=samples(rng,1000)
        if seed==0:
            np.savetxt(folder/'projection_train.csv',X,delimiter=',',header='x1,x2,x3,x4',comments='')
            np.savetxt(folder/'projection_test.csv',test,delimiter=',',header='x1,x2,x3,x4',comments='')
        C=X.T@X/len(X); Ct=test.T@test/len(test)
        lam,V=np.linalg.eigh(C)
        Pr=V[:,-2:]@V[:,-2:].T
        refs.append([sum(lam[:2]),np.trace(Ct)-np.sum(Ct*Pr),Pr[0,0]+Pr[1,1]])
        distances.append(np.linalg.svd(V[:2,-2:],compute_uv=False)[-1])
        for j,(g,a) in enumerate(modes):
            H,s=fit(C,Ct,np.linalg.inv(U0),P0,g,a)
            runs[j].append(H); switch[j].append(s)
    refs=np.array(refs)
    for name,A,s in zip(names,runs,switch):
        A=np.array(A); gap=A[:,-1,0]-refs[:,0]
        print(name,'initial',np.median(A[:,0,:],axis=0),'end',np.median(A[:,-1,:],axis=0),
              'gap',np.median(gap),'maxgap',np.max(gap),'switched',np.count_nonzero(s),
              'below_gap_1e-6',np.sum(gap<1e-6),
              'gaps_iqr',np.quantile(gap,[.25,.75]))
    print('PCA',np.median(refs,axis=0),'pivot_smin median',np.median(distances))
    fig,axs=plt.subplots(1,2,figsize=(8.1,2.85))
    colors=['#A54329','#3973AC','#257055']
    for name,A,c in zip(names,runs,colors):
        A=np.array(A)
        axs[0].semilogy(np.arange(len(A[0])),np.median(np.maximum(A[:,:,0]-refs[:,0,None],1e-15),axis=0),label=name,color=c,lw=1.65)
        axs[1].semilogy(np.arange(len(A[0])),np.median(np.maximum(A[:,:,2],1e-15),axis=0),label=name,color=c,lw=1.65)
    for ax in axs: ax.set_xlabel('Gradient updates'); ax.grid(alpha=.18)
    axs[0].set_ylabel('Training loss above PCA optimum')
    axs[1].set_ylabel('Maximum absolute entry in active chart')
    axs[0].legend(frameon=False,fontsize=8)
    fig.tight_layout(w_pad=2)
    fig.savefig(folder/'projection_comparison.pdf',bbox_inches='tight')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output',type=Path,default=Path('.'))
    main(p.parse_args().output)

    k=np.arange(7)
    vals=[4*(-2.)**k, .25*(-.5)**k]
    fig,ax=plt.subplots(1,2,figsize=(7.8,2.65))
    for axes, v, label, col in zip(ax,vals,['Original coordinate $z_k$','Reciprocal coordinate $u_k$'],['#A54329','#257055']):
        axes.plot(k,v,'o-',color=col,lw=1.5,ms=4)
        axes.axhline(0,color='#888888',lw=.7)
        axes.set(xlabel='Gradient update $k$',ylabel=label)
        axes.grid(alpha=.18)
    fig.tight_layout(w_pad=2)
    fig.savefig(p.parse_args().output/'alternating_coordinates.pdf',bbox_inches='tight')
