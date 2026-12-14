"""Enclose the initialization probabilities in Sections 3, 4 and 10.

Run with Python 3. No data or third-party packages are required. This checks
the probability calculations conditional on the regions proved in the paper.
It does not estimate the size of the entire set of divergent initial weights.
"""
from fractions import Fraction as Q
from math import isqrt

S = 10**12


def sqrt_lower(x):
    """Floor of S * sqrt(x) for a nonnegative rational x."""
    return isqrt((x.numerator * S**2) // x.denominator)


def angle(x2):
    """Integer bounds on S * arctan(sqrt(x2)), for 0 <= x2 <= 4/9."""
    assert 0 <= x2 <= Q(4, 9)
    x = sqrt_lower(x2)
    # At x/S the first 24 terms end in a negative term. Round each
    # signed term down, including the negative terms (Python floor division).
    n = 24
    num, den, lo = x, 1, 0
    for k in range(n):
        lo += num // ((2*k + 1) * den)
        num *= -x*x
        den *= S*S
    # One unit per term, one for the 1-Lipschitz argument error,
    # and the next positive term rounded up for the alternating remainder.
    return lo, lo + n + 1 + num // ((2*n + 1) * den) + 1


# arctan(1/2) + arctan(1/3) = pi/4.
PI_LO, PI_HI = (Q(4*(a+b), S) for a, b in zip(angle(Q(1, 4)), angle(Q(1, 9))))


def normal_tail(xlo, xhi):
    """Enclose Phi(-x) on [xlo,xhi] by integrating the exponential series."""
    assert 0 <= xlo <= xhi <= 2

    def integral(x, terms):
        # Absolute terms decrease for 0 <= x <= 2.
        t, total = x, Q(0)
        for j in range(terms):
            total += t / (2*j + 1)
            t *= -x*x / (2*j + 2)
        return total

    dlo = Q(sqrt_lower(2*PI_LO), S)
    dhi = Q(sqrt_lower(2*PI_HI)+1, S)
    return Q(1, 2) - integral(xhi, 25)/dlo, Q(1, 2) - integral(xlo, 24)/dhi


def rectangle(z, al, ah, wl, wh):
    """Enclose the a,w integral of the unconditioned density at fixed z."""
    if al >= ah or wl >= wh:
        return Q(0), Q(0)
    r = 1 + z*z

    def corner(a, w):
        return angle(r*a*a*w*w / (1 + r*a*a + w*w))

    p, q, u, v = corner(ah, wh), corner(al, wl), corner(al, wh), corner(ah, wl)
    lower = max(0, p[0]+q[0]-u[1]-v[1])
    upper = p[1]+q[1]-u[0]-v[0]
    return lower / (2*S*PI_HI**2*r), upper / (2*S*PI_LO**2*r)


def boolq_mass(n=4096):
    """Bound the probability of choosing the run 16 chart and entering B at time 0."""
    def edges(z):
        # The pivot selection restricts both coordinates to [-1,1].
        return ((740-700*z)/1000, min(1, (640+750*z)/1000),
                (665+480*z)/1000, min(1, (610+2200*z)/1000))

    dz = Q(61, 100*n)
    lo = hi = 0
    x = Q(9, 100)
    for _ in range(n):
        y = x + dz
        ax, bx, cx, dx = edges(x)
        ay, by, cy, dy = edges(y)
        # The a interval expands as z increases. The w bounds increase.
        # The density decreases with z at fixed a,w. Use inner and outer
        # rectangles and round each bound outwards before adding.
        low = rectangle(y, ax, bx, cy, dx)[0]
        high = rectangle(x, ay, by, cx, dy)[1]
        lo += (low*S) // 1
        hi -= (-high*S) // 1
        x = y
    assert x == Q(70, 100)
    return lo*dz/S, hi*dz/S


def check(label, bounds, lower, upper):
    lo, hi = bounds
    assert Q(lower) < lo <= hi < Q(upper), label
    print(f"{label}: strictly between {lower} and {upper}")


if __name__ == "__main__":
    tails = normal_tail(Q(2), Q(2))
    check("Width four, probability that all signed outputs exceed one", tuple(t**4 for t in tails),
          "0.00000026787", "0.00000026789")
    x = Q(sqrt_lower(Q(221)), S)
    check("Line, Euclidean flow", normal_tail((x-11)/10, (x+Q(1, S)-11)/10),
          "0.34952", "0.34953")
    check("Line, guarantee for all SGD schedules", normal_tail(Q(1, 2), Q(1, 2)),
          "0.30853", "0.30854")
    check("BoolQ, run 16 chart and B", boolq_mass(), "0.00034887", "0.00034941")
