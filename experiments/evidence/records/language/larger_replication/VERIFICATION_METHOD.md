# Verification of Theorem 1 for the coupled language objective

This document specifies the computer-assisted check used in the larger replication. A **certificate** means saved interval inequalities which, together with the argument below, establish the stated mathematical conclusion. A numerical estimate without those inequalities is reported separately. The object being checked is the finite training loss with the saved binary64 coefficient arrays interpreted as exact real constants. It is not an assertion about rounding-free preprocessing or an asymptotic statement about a finite stochastic run.

The general statement of Theorem 1 is in `paper_sections/theory.tex`, label `thm:divergence`. It applies to Euclidean gradient flow on a nonempty closed forward-invariant set, where the loss is bounded below and has no critical point. Forward invariant means that a solution starting in the set remains there. A critical point is a zero of the differential of the loss. The argument here constructs such a set. The related boundary-minimum proposition is proved in `language/overnight/BOUNDARY_MINIMUM_CRITERION.md`.

## Objective and derivatives

Let B=128. Each factor of the model space RP^1 is a line in a prescribed two-dimensional plane, represented by a unit vector (cos theta_b, sin theta_b), with theta_b taken modulo pi. The learned space is their product. For training example i and output byte k, the logit is

    a_ik(theta) = A_ik + sum_b h_ib(theta_b) o_bk(theta_b),
    h_ib = H0_ib cos(theta_b) + H1_ib sin(theta_b),
    o_bk = O0_bk cos(theta_b) + O1_bk sin(theta_b).

A logit is the real score before softmax. The softmax probability is P_ik = exp(a_ik)/sum_l exp(a_il), and F is the mean negative log probability of the correct byte. All classes and all 32,768 training examples enter each verification. All 128 factors remain coupled through the same softmax.

With primes denoting derivatives in theta_b, define

    D_ikb = h'_ib o_bk + h_ib o'_bk,
    E_ikb = 2(h'_ib o'_bk - h_ib o_bk),
    mu_ib = sum_k P_ik D_ikb.

Then

    g_b = mean_i[mu_ib - D_i,target_i,b],
    H_bc = mean_i[sum_k P_ik D_ikb D_ikc - mu_ib mu_ic]
           + 1_(b=c) mean_i[sum_k P_ik E_ikb - E_i,target_i,b].

Here g and H are the angular gradient and Hessian. The implementation encloses these complete expressions. It does not discard off-diagonal terms or replace the problem with independent scalar losses.

## Arithmetic and exact inputs

Each finite binary64 input denotes its exact dyadic rational value. Addition, subtraction, multiplication, division, and square root use IEEE 754 binary64 arithmetic with outward enlargement by `numpy.nextafter`. This assumes round-to-nearest elementary operations, including correctly rounded square root and fused multiply-add where used, and rejects nonfinite enclosures. Reductions and matrix products have additional error bounds; merely enlarging their final results by one unit would be insufficient.

For a dot product of length k, use e_k = 8(k+1) eps, where eps=2^-52, and require e_k<.01. This deliberately exceeds the usual gamma_(2k) bound, gamma_n=nu/(1-nu), u=2^-53, and leaves room to bound a nonnegative absolute-product sum by its computed result. For nonnegative operands, the outward upper bound is the computed dot product multiplied by an outward 1+e_k, plus an outward 8(k+1) times the least positive normal binary64 value. The additive allowance also covers underflow or flushing of subnormal results. The same construction applies to sums. For general operands, bound the absolute rounding error by e_k times an upper bound on the sum of absolute products, plus the underflow allowance.

An interval matrix is represented internally by a binary64 center C and an outward radius R that contains both endpoints. For products, the radius includes

    |C_A| R_B + R_A |C_B| + R_A R_B

and the rounding error of C_A C_B. Each nonnegative product and addition is itself bounded outward. The assumed operations are finite sums of ordinary binary64 products/additions or fused equivalents; no reduced-precision matrix multiplication is used. The CPU and NumPy configuration are saved with the study. Intersecting an enclosed Hessian with its transpose is valid because the exact Hessian is symmetric.

Sines, cosines, logarithm of 2, and cotangents use Arb ball arithmetic through python-flint 0.9.0 at 160-bit precision. A ball is a center and radius guaranteed to contain the exact value. Exact rational conversion avoids decimal-input ambiguity; converting an Arb endpoint back to binary64 uses its exact integer mantissa/exponent and an outward step. See the [python-flint Arb documentation](https://python-flint.readthedocs.io/en/stable/arb.html) and the [Arb reference](https://flintlib.org/doc/arb/index.html).

For the selected missing face, the saved chart center p_b is exact and the missing unit line is represented by (-sin p_b, cos p_b). Thus the calculation does not approximate the boundary by first rounding p_b+pi/2.

Softmax uses an exact binary64 shift greater than or equal to all enclosed logits in a row. Its exponentials have form exp(-x), 0<=x<=600. Choose an integer n numerically and enclose r=x-n log(2). The choice of n affects efficiency only: the code verifies |r|<=1/2. It then encloses exp(-r) using a degree-18 Taylor polynomial and the absolute remainder bound

    exp(1/2) (1/2)^19 / 19! < 2^-72,

and multiplies by the exact power 2^-n. Wider input intervals use positive Taylor sums for exp(x/2^k), with a checked reduced interval [0,1/2], followed by interval squaring and reciprocal. Inputs outside the specified finite range give an inconclusive check, never a certificate. No NumPy transcendental approximation with an unspecified error enters the certificate.

The independent check program uses 192-bit Arb calculations, checks random matrix products and complete coupled gradients/Hessians, accepts a constructed positive case, and rejects negative curvature, a nonstationary center, and a zero normal derivative. These checks help detect implementation mistakes; the interval bounds and argument supply the mathematical justification.

## Existence of an exact transverse minimum

Fix candidate factor b at its missing line c=p_b+pi/2, and write y for the remaining 127 angles. The restricted loss is V(y)=F(c,y). Numerical L-BFGS followed by at most ten damped Newton steps produces a candidate center y0. Neither a small computed gradient nor positive computed eigenvalues are treated as a proof.

Compute a numerical inverse Cholesky factor W of the midpoint transverse Hessian and treat W as an exact saved binary64 matrix. Put T=W^T and y=y0+Ts. The proof does not assume that the numerical Cholesky inverse is exact. Interval bounds on W Hess(V) T, followed by Gershgorin's inequality (each eigenvalue lies between a diagonal entry minus/plus the sum of absolute off-diagonal entries in its row), prove

    Hess_s V(y0+Ts) >= m I,     m>0,

throughout an angular box enclosing ||s||<=r. This positive-definite matrix also proves that W, hence T, is invertible. The box radius in angular coordinate j is an outward upper bound for r times the Euclidean norm of row j of T. The Euclidean norm is the square root of the sum of squares.

Let kappa be an upper bound on ||T^T grad_y V(y0)||. Require kappa<m r/4. For ||s||=r, strong convexity gives

    V(y0+Ts)-V(y0) >= -kappa r + m r^2/2 > m r^2/4.

The minimum over the closed s-ball is therefore attained in its interior, is stationary, and is unique by strict convexity. This proves existence of an exact transverse minimum without declaring the numerical center stationary.

Choose a positive outward-lower value epsilon <= m r^2/8 and define

    K={ y0+Ts : ||s||<=r, V(y0+Ts)<=V(y0)+epsilon }.

It is a compact neighborhood, lies strictly inside the ball, and has a smooth level boundary. On its boundary, strong convexity yields ||grad_s V|| >= sqrt(2m epsilon), since the minimum value is at most V(y0). Consequently

    ||grad_y V|| >= a := sqrt(2m epsilon)/||T||_F,

where ||T||_F is the Frobenius norm, the square root of the sum of squared entries. Every constant used on the right has an outward bound in the required direction.

## A closed region invariant under Euclidean gradient flow

The original charts are z_j=tan(theta_j-p_j). Angles can be shifted by integer multiples of pi to lie in their original chart intervals. An interval lower bound d>0 on cos^4(y_j-p_j) throughout the box ensures that K meets no transverse missing face. These periodic shifts preserve all losses, derivatives, and coordinates.

Require that the full normal derivative partial_b F(c,y) has one strict sign throughout the box. Choose sigma=-sign(partial_b F); let nu>0 be a lower bound on its absolute value. Define global absolute Hessian bounds as follows:

    M_ib = (1/2) sqrt(H0_ib^2+H1_ib^2) max_k sqrt(O0_bk^2+O1_bk^2),
    |H_bc| <= 4 mean_i(M_ib M_ic) + 1_(b=c) 8 mean_i M_ib =: Q_bc.

Indeed, |D_ikb|<=2M_ib and |E_ikb|<=4M_ib. Cauchy-Schwarz bounds softmax covariances by 4M_ib M_ic, and the residual probabilities have sum of absolute values at most 2. This gives Q globally, with all coupling retained. Put q=||(Q_jb)_(j!=b)||. Choose a positive outward-lower delta satisfying

    delta <= min(1/4, nu/(2 Q_bb), d a/(2q)).

Then, for 0<=t<=delta and y in K,

    -sigma partial_b F(c-sigma t,y) >= nu/2,
    ||partial_y F(c-sigma t,y)-grad V(y)|| <= q delta <= d a/2.

In angular variables ordinary Euclidean chart flow has transverse equation

    y_dot = -D(y) partial_y F,  D(y)=diag(cos^4(y_j-p_j)).

On the boundary of K, with g=grad V, one has

    g^T D partial_y F >= d||g||^2-||g|| q delta >= (d/2)||g||^2>0.

Thus V decreases at that boundary. At sigma z_b=cot(delta), the normal flow points strictly toward larger sigma z_b. The set

    S={z : sigma z_b>=cot(delta), transverse angles in K}

is nonempty, closed, unbounded, and forward invariant. It contains the explicit point with transverse angles y0 and theta_b=p_b+sigma(pi/2-delta/2). The loss f(z)=F(p+arctan z) is smooth and nonnegative, and its normal derivative is nonzero at every finite point of S. All hypotheses of Theorem 1 therefore hold on S. Every Euclidean gradient-flow trajectory initialized there exists globally and diverges in norm.

The fixed-chart angular speed is multiplied by cos^4(theta_b-p_b), whereas the compact product-metric flow has angular speed -partial_b F. The same bounds make K inward pointing for that compact flow, which crosses the missing face in finite time. This is the geometric mechanism being checked.

## Efficient bounds for the Hessian throughout a neighborhood

Before the first scientific verification, a synthetic timing check showed that independently recalculating the full interval Hessian at all seven neighborhood sizes would exceed the two-hour allowance. The earlier implementation and readiness record are archived with the suffix `before_timing_refinement`. The scientific protocol, candidate selection, data, and training are unchanged.

The first pass therefore computes a full interval gradient/Hessian once at each candidate center and bounds variation over each neighborhood analytically. All 18 first-pass analyses precede optional direct interval-box refinements. For this smooth softmax objective the third angular derivative consists of a third central moment of D, three covariance terms involving E and D when indices coincide, and the third logit derivative when all three indices coincide. The latter is bounded by 8 M_ib in absolute value; the probability residual has absolute sum at most 2. Since |D_ikb-mean_P D_ib|<=4 M_ib and covariance(E_b,D_c)<=8 M_ib M_ic, one obtains

    |partial_b partial_c partial_d F| <= mean_i[
        64 M_ib M_ic M_id
        +8 1_(b=c) M_ib M_id
        +8 1_(b=d) M_ib M_ic
        +8 1_(c=d) M_ic M_ib
        +16 1_(b=c=d) M_ib].

For an angular box with radii r_d, put t_i=sum_d M_id r_d. Integrating this derivative along a straight segment gives the following entrywise upper bound on the change of the Hessian from its center:

    R_bc = 64 mean_i(M_ib M_ic t_i)
           +8(r_b+r_c) mean_i(M_ib M_ic)
           +1_(b=c)[8 mean_i(M_ib t_i)+16 r_b mean_i M_ib].

All these nonnegative sums and products use the outward arithmetic above. Add [-R_bc,R_bc] to the point Hessian interval; the normal gradient varies by at most sum_j Q_bj r_j. These bounds contain the derivatives throughout the box and can be used in exactly the preceding existence and invariance proof. They may be conservative. If a first-pass candidate remains unverified, the optional refinement evaluates the full interval Hessian over the smallest of the seven tested neighborhoods whose radius leaves a factor-eight margin over the point gradient error, using the positive point-Hessian bound. Refine candidates in the original selection order, with three workers and the original cumulative budget. Every first-pass result is retained even if refinement time expires. An inconclusive bound is never reported as a false mathematical hypothesis.

## Relationship to observed training and resumption

The 18 faces are selected by the frozen rule before test scoring. Analysis optimizes all 127 transverse angles on each face; it is not another training arm and does not change any reported predictor. Every numerical candidate, failed interval attempt, and successful certificate is retained.

Whether an original observed trajectory enters S is a separate question. An all-update maximum |z| smaller than the rigorous lower bound on cot(delta) proves that none of its finite stored iterates enters this particular S. It does not exclude entry into a larger valid region and does not settle the asymptotic behavior. Otherwise, entry remains unverified unless all transverse and normal membership conditions are checked. No gradient-flow result is transferred automatically to stochastic gradient descent.

Checkpoints preserve the numerical center, gradients, L-BFGS displacement/gradient histories, iteration counters, and source hashes. Completed interval gradient/Hessian arrays are cached with exact inputs and source hashes, and their directory is bound to the coefficient hash. An interrupted interval evaluation restarts that evaluation; completed enclosures are reused. The separate two-hour verification budget is cumulative across resumptions.
