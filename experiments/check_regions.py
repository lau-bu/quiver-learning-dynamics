"""Check the probability statements in Appendix E using only the standard library.

Exact rational enclosures certify the measured probability summaries and angular
comparisons. The cross-check of the archived graph norms uses floating point.
"""
from fractions import Fraction as Q
from math import fsum, pi, sqrt, tan
from pathlib import Path
import json
from check_initialization import S, PI_LO as lo, PI_HI as hi, normal_tail, sqrt_lower

data = json.loads((Path(__file__).parent/'evidence/regions.json').read_text(encoding='utf-8'))


def bounds(v):
    a,b,c = (Q.from_float(v[k]) for k in ('a','b','c'))
    assert c>a>0 and b>0 and 9*a*c<=100*b*b<=100*a*c
    d = c-a
    root = sqrt_lower(d*d+4*b*b)
    left = 2*b/(d+Q(root+1,S))
    right = 2*b/(d+Q(root,S))
    # Enclose the arguments on a common grid before evaluating the polynomial.
    xlo = Q((S*left)//1,S)
    xhi = Q(-((-S*right)//1),S)
    assert 0<xlo<=xhi<1
    return normal_tail(xlo,xhi)


def check_pairs():
    expected = {'wine':(24,18,2734), 'breast_cancer':(257,228,2355),
                'diabetes':(16,12,1887), 'air_quality':(6,0,2896)}
    intervals = []
    assert data['features'].keys()==expected.keys()
    for ds,(n,k,rounded) in expected.items():
        rows = data['features'][ds]
        limits = [bounds(v) for v in rows]
        assert n==len(limits) and sum(L>Q(3,10) for L,H in limits)==k
        assert sum(H<Q(3,10) for L,H in limits)==n-k
        (a,b), = [ab for ab,v in zip(limits,rows) if v['selected']]
        assert 2*rounded-1 < 20000*a <= 20000*b < 2*rounded+1
        intervals += [(L,H,ds,row['features']) for (L,H),row in zip(limits,rows)]
        print(ds, k, 'of', n, f'above 30%, selected pair {rounded/100:.2f}%')
    (a,b,ds,names),runner_up = sorted(intervals)[:2]
    assert ds=='breast_cancer' and names==['worst symmetry','worst concave points']
    assert Q('.16326')<a<=b<Q('.16328') and b<runner_up[0]
    print('Verified 303 probability intervals, minimum 16.33% rounded.')


def side(x,n):
    """Return the sign of angle x minus n*pi/8, using exact rationals."""
    x = Q.from_float(x)
    a,b = sorted([lo*n/8,hi*n/8])
    assert x<a or x>b
    return 1 if x>b else -1


def check_angles():
    paired={}
    for seed,s in data['initial'].items():
        T = [float.fromhex(x) for x in s['angles']]
        assert len(T)==64 and all(side(x,-4)>0 and side(x,4)<0 for x in T)
        result = []
        for i in (0,1):
            # The first axis wins precisely on (t-pi/4,t+pi/4).
            q = [int(side(x,i-2)<0 or side(x,i+2)>0) for x in T]
            classified = q if i==0 else [int(side(x,3)>0) for x in T]
            assert all(v<=s for v,s in zip(classified,q))
            xx = [tan(x-i*pi/8) for x in T]
            X = [1/v if second else v for v,second in zip(xx,q)]
            assert max(map(abs,X))<1
            # The archived convention uses the positive first axis as the
            # free axis if the second wins. Then X = -tan(psi).
            alt = [int(bool(second) and (v!=0 if i==0 else v>sqrt(2)-1))
                   for v,second in zip(X,q)]
            assert classified==alt
            expected = [2*j+v for j,v in enumerate(q)]
            runs = [r for r in s['runs'] if r['orientation']==i]
            assert len(runs)==len(set((r['base'],r['corpus']) for r in runs))==6
            for rec in runs:
                assert rec['pivot']==expected
                assert abs(rec['norm']-sqrt(fsum(v*v for v in X)))<1e-12
            result.append(dict(orientation=i, count=sum(classified),
                               pairs=[j+1 for j,v in enumerate(classified) if v],
                               matched=len(runs)))
        paired[seed]=result
    assert sorted(paired)==[str(i) for i in range(31201,31205)]
    for i,expected in enumerate(([36,31,40,35],[10,12,7,7])):
        assert [paired[k][i]['count'] for k in sorted(paired)]==expected
    assert Q('.9998055') < 1-Q(7,8)**64 < Q('.9998065')
    assert 1-Q(1,64)==Q('.984375')
    print('Verified both orientations, 4 angle draws and 48 initial records.')


if __name__=='__main__':
    check_pairs()
    check_angles()
    a,b=normal_tail(Q('.52'),Q('.52'))
    assert Q('.94335') < 1-(1-a)**8 <= 1-(1-b)**8 < Q('.94345')
    a,b=normal_tail(Q(1),Q(1))
    assert Q('.15865') < a <= b < Q('.15875')
    print('Verified the lower bounds of 94.34% and 15.87% rounded.')
