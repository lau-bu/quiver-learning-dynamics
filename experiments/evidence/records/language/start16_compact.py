"""Verify the compact path-metric flow inequalities for BoolQ start 16.

Run from the project root with python language/start16_compact.py.
The interval operations are those used to check the Euclidean region.
Input data, checkpoints and archived stochastic replays are read only.
"""
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import json
import numpy as np
from start16_certificate import A, BASE, OUT, I, Interval, rat, bounds, tanh, covariance, source, digest, load

ROOT = Path(__file__).resolve().parents[1]
CK = BASE / 'n4/main/seed87616/fixed/checkpoint.json'
RESULT = ROOT / 'output/pdf/start16_compact.json'


def chart(t, swap, derivative=False):
    """m in q proportional to (t,1) or (1,t), and optionally m_theta/2."""
    x, y = I(A[:, 0]), I(A[:, 1])
    if swap:
        x, y = y, x
    t = t.reshape(-1, 1)
    R = 1+t*t
    Y = t*x+y
    v = Y/R
    f, g = tanh(t*v), tanh(v)
    E = Y-t*f-g
    M = (Y*Y-E*E).sum(axis=1)/len(A)
    m = M/R[:, 0]
    if not derivative:
        return m
    vp = (x-2*t*v)/R
    Ep = x-f-t*(1-f*f)*(v+t*vp)-(1-g*g)*vp
    P = (Y*x-E*Ep).sum(axis=1)/len(A)
    # dt/dtheta is R for t = tan(theta), and -R for t = cot(theta).
    return m, (P-t[:, 0]*m)*(-1 if swap else 1)


def verify_arc(swap):
    """Bisect a box if its lower bound does not yet certify m > 0.55."""
    left = -1000 if swap else 90
    start_m, deriv = chart(rat(left), swap, True)
    if swap:
        assert deriv.hi[0] < -rat(270).hi
    else:
        assert deriv.lo[0] > rat(80).hi
    boxes = np.arange(32)
    n, good, lower = 32, 0, np.inf
    covered = Q(0)
    while boxes.size:
        assert n <= 4096, (swap, n, boxes)
        retry = []
        for group in np.array_split(boxes, (len(boxes)+7)//8):
            ends = rat(left) + rat(1000-left)*I(np.stack([group, group+1]))/n
            m = chart(Interval(ends.lo[0], ends.hi[1]), swap)
            ok = m.lo > rat(550).hi
            if np.any(ok):
                lower = min(lower, float(np.min(m.lo[ok])))
            good += int(np.sum(ok))
            covered += Q(int(np.sum(ok)), n)
            retry.extend(group[~ok])
        if not retry:
            break
        boxes = (2*np.array(retry)[:, None] + [0, 1]).ravel()
        n *= 2
    assert covered == 1
    return dict(chart='(1,t)' if swap else '(t,1)', domain=[left/1000, 1],
                accepted_subintervals=good, finest_divisions=n, lower_m=lower,
                left_endpoint_m=bounds(start_m[0]), left_endpoint_half_angular_derivative=bounds(deriv[0]))


def exact_bounds():
    """Check the polynomial lower bounds using exact rational numbers."""
    w0, a, b = Q('.715'), Q('.46'), Q('1.01')
    def barrier(w):
        s = b-a*w
        return (-Q('.358')*s+Q('.268')*a*w+Q('.10')*(w+a*s)
                + Q('.215')*(b*s-1) + Q('.47')*(b*w-a))
    assert b*(b-a*w0) < 1 and b*w0 > a
    assert w0 > Q('.4') and b/a > Q('2.15')
    assert barrier(w0) > Q('.003') and barrier(b/a) > Q('.003')
    wbound = Q('.268')*w0 + Q('.10')*(b-a) + Q('.471')*(w0*w0-1)
    assert wbound > Q('.016')
    assert Q('.615')**2 < 4*Q('.33')*Q('.38')
    return dict(min_twice_barrier_speed_lower=float(min(barrier(w0),barrier(b/a))),
                twice_w_speed_lower_until_one=float(wbound))


def check_inputs():
    C, (p1,p2,u1,u2,H,h,J) = covariance()
    assert (H-J).lo > rat(268).hi and J.hi < rat(908).lo
    assert h.lo > rat(470).hi and h.hi < rat(471).lo
    assert (H-h).lo > rat(705).hi and min(u1.lo, u2.lo) > rat(190).hi
    assert min(p1.lo, p2.lo) > 0 and (u1-u2).lo > 0
    assert (u1-rat(400)*p1).hi < 0
    assert 0 < (u2-rat(400)*p2).lo and (u2-rat(400)*p2).hi < rat(175).lo
    w0, z0 = rat(715), rat(90)
    assert ((p1*z0+p2)/(1+z0*z0).sqrt()).lo > rat(100).hi
    assert ((p1-p2)/I(2).sqrt()).lo > rat(100).hi
    assert (p1-z0*p2).lo > 0 and ((p1-z0*p2)*w0-u1+z0*u2).lo > 0
    assert ((p1+p2)*w0-u1-u2).lo > 0
    prev = load(OUT/'corridor.json')
    replay = load(OUT/'replay.json')
    ck = load(CK)
    assert prev['data_sha256'] == replay['data_sha256'] == digest
    assert ck['update'] == 20000
    state = ck['state']
    assert state['v'][1] == state['c'][2] == 1
    models = {'0':prev['possible_exit']['initial'],
              '20000':[state['v'][0],state['c'][0],-state['c'][1]]}
    info = {}
    for step, model in models.items():
        assert model == replay['states'][step]
        z, arrow, w = map(I, model)
        s = arrow*(1+z*z).sqrt()
        margins = [z-z0, s, w-w0, s+rat(460)*w-rat(1010)]
        assert min(m.lo for m in margins) > 0
        if step == '20000':
            assert (z-rat(700)).lo > 0 and arrow.lo > 0 and w.lo > 1
        info[step] = dict(chart=model, s=bounds(s), lower_margins=[float(m.lo) for m in margins])
    return info


def main():
    assert __debug__, "Run without -O to enable verification."
    record = dict(rows=len(A), starts=check_inputs(), bounds=exact_bounds(),
                  arc=[verify_arc(False), verify_arc(True)])
    files = [source, CK, OUT/'corridor.json', OUT/'replay.json', Path(__file__).resolve(),
             ROOT/'language/start16_certificate.py', ROOT/'language/verified_intervals.py']
    record['sha256'] = {f.relative_to(ROOT).as_posix():hashlib.sha256(f.read_bytes()).hexdigest() for f in files}
    RESULT.parent.mkdir(exist_ok=True, parents=True)
    RESULT.write_text(json.dumps(record,indent=2)+'\n', encoding='utf-8')
    print(json.dumps(record,indent=2))


if __name__ == '__main__':
    main()
