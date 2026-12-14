import inspect,numpy as np,two_vertex as n
# Shared step cap to distinguish scaling choices from the geometry.
for group in ('boundary','random'):
 q=[]
 for method in ['fixed','atlas','metric-atlas','sphere']:
  a=np.asarray([n.run(k,group,method,1.5,160)[0] for k in range(624,636)])
  q.append((method,round(float(np.median(a)),7),int(sum(a<.005))))
 print('common cap',group,q,flush=True)
# No initial alignment or favored chart: independent starts, secure best pivot.
for method in ['best-fixed','atlas','metric-atlas','sphere']:
 out=[];sw=[]
 for k in range(712,736):
  X,Y,T,Yt,_,_=n.case(k,'random')
  rng=np.random.default_rng(k+1800);u=rng.normal(size=2);u/=np.linalg.norm(u);b=rng.normal(size=3)
  old=n.best
  i,j=n.best(u,b)
  # Run the two atlas arms from the same maximum-pivot chart as the fixed control.
  if method in ('atlas','metric-atlas'):
   s=inspect.getsource(n.fit).replace("(best(v,c) if method=='best-fixed'", "(best(v,c) if method in ('best-fixed','atlas','metric-atlas')")
   names=dict(n.__dict__); exec(s,names); fit=names['fit']
  else:fit=n.fit
  v,c,nsw,_=fit(X,Y,u,b,method,1.5,160)
  sw.append(nsw);out.append(np.sqrt(np.mean((n.pred(T,v,c)-Yt)**2)))
 print('random starts',method,'median',np.median(out),'success',sum(z<.005 for z in out),'switched',sum(z>0 for z in sw),'quartiles',np.quantile(out,[.25,.75]),flush=True)
