# Divergence of Learning Dynamics and Compactification on Quiver Moduli

The verification map links all 23 numbered results to the manuscript and Lean source. Its 25 entries list the three parts of Theorem 1 separately. The map distinguishes proofs checked by the Lean kernel, proofs using explicitly listed standard results and the two applications that also use compiled arithmetic.

The [geometry notes](Geometry.md) trace the arguments adapted from Jeffreys and Lau, *Kähler Geometry of Quiver Varieties and Machine Learning*. This project checks the real and complex versions directly. The earlier Lean project is cited for provenance and is not required to build this package.

## Main results

The **Divergence Theorem (Theorem 1)** has three parts. Part (i) proves divergence for every initial condition in the region. Part (ii) constructs the enlarged open region for every positive width. Any chosen group of all but one output weight may start arbitrarily close to zero. Part (iii) allows isolated critical points with a negative Hessian direction. Both the gradient flow and full-batch gradient descent results include the lower bound on the probability of divergence under a law with a density.

The **Convergence Theorem (Theorem 2)** has a Lean proof with the stated stochastic assumptions. Neither main theorem uses the smooth quotient theorem supplied separately for Proposition 6.

| Paper | Start in Lean | What to inspect |
| --- | --- | --- |
| Theorem 1(i) | [Flow.global_divergence](Divergence/Flow.lean) and [Saddle.gd_all](Divergence/SaddleDescent.lean) | Global existence, uniqueness and divergence for flow, and divergence for all admissible full-batch steps |
| Theorem 1(ii) | [EnlargedRegression.regression](Divergence/EnlargedRegression.lean) | Genericity of the two data conditions, forward invariance, arbitrarily small initial weights, the signed rates and strict improvement by finite parameters |
| Theorem 1(iii) | [Saddle.flow_ae and flow_probability](Divergence/SaddleFlow.lean) and [Saddle.gd_ae and gd_probability](Divergence/SaddleDescent.lean) | Divergence outside a set of measure zero and the lower bound for each initialization law with a density |
| Theorem 2 | [Intrinsic.theorem_two](Divergence/Intrinsic.lean) | Measurable frames, the critical set, almost sure limits and the finite-time expectation bound |

To see the enlarged region, expand [EnlargedRegression.conclusions](Divergence/EnlargedRegression.lean). The two constants defining the region can be chosen before the width. For the signed rates, expand `RegressionFlow.Behavior`. The sign in the physical model is 1, so the numerator in the ratio is the original output weight. The denominator includes the sign of Γ. Subtracting the labels from the affine fit gives the limiting residual. The lemma `TheoremOne.predictions` adds the labels back.

For part (iii), [Saddle.trapped](Divergence/SaddleCluster.lean) reduces failure of divergence to convergence to one isolated critical point. A negative eigenvalue of the Hessian gives a direction along which its quadratic form is negative. Lean uses this direction to construct a [quadratic form](Divergence/Saddle.lean) that separates nearby solutions. If both approach the point and remain near it, their difference avoids the open cone where the form is positive. By the Steinhaus theorem the difference set of any measurable set of positive volume contains a neighborhood of zero. Applying this to the closure shows the local set has [zero volume](Divergence/SaddleNull.lean). Estimates on the inverse evolution over finite intervals and a countable union give the conclusion. This argument works for varying step sizes.

For Theorem 2, expand `Training.Limits` and `Training.Estimate`. The distance in Lean induces the manifold topology and is bounded above by Riemannian path distance. On each connected component the Riemannian distance itself satisfies the comparison with equality. The measurable frame gives a common coordinate space for the conditional expectation of tangent vectors. It is constructed in the proof before the sampling assumptions are introduced.

## Propositions and corollaries

The table lists the numbered propositions and corollaries with Lean proofs. An **external** result in the map is supplied as a mathematical hypothesis. The audit will therefore show it in the declaration's type, without adding an axiom to Lean.

| Paper | Main declarations | Scope |
| --- | --- | --- |
| Proposition 2 and Corollary 4 | [Line.projection_flow and Line.minibatch_divergence](Divergence/Line.lean) | Deterministic flow and arbitrary nonempty minibatches for the planar examples |
| Proposition 6 | [Moduli.modelHomeomorph](Divergence/Moduli.lean) | Compactness and normalization. The smooth quotient theorem is external. |
| Proposition 7(i) | [RootVelocity.divergence](Divergence/RootVelocity.lean) | The root block of the Euclidean gradient, signed growth and strict decrease on the sphere |
| Proposition 7(ii) | [TreeFlow.divergence](Divergence/TreeFlow.lean) and [TreeInput.pivots](Divergence/TreeInput.lean) | Genericity, an invariant set with interior, and both flows. The proof uses the root squared-error formula in the given chart. |
| Corollary 8 | [Morse.sgd](Divergence/Morse.lean) | Invertible Hessians imply isolated critical points, hence almost sure point convergence. The density of Morse functions is external. |
| Corollary 9 | [QuiverSGD.sgd](Divergence/QuiverSGD.lean) | The polar update on frames and its projection to the moduli space under fresh sampling |
| Propositions 10 and 11 | [Drift.coordinate_sgd](Divergence/Drift.lean) and [Confidence.simultaneous](Divergence/Confidence.lean) | Divergence on the event of staying in the region, and simultaneous lower bounds under adaptive sampling |
| Corollary 12 | [BoolQRows.corollary_nine](BoolQExample.lean) and [NumEnd.corollary](Divergence/NumEnd.lean) | Two continuations for the saved fitting rows and checkpoints, including the interval calculation |
| Corollary 14 | [Paired.divergence](Divergence/Paired.lean) | Divergence for every paired principal-coordinate chart in the corollary, including Gr(64,128) |
| Corollary 18 | [ProjectionTree.gaussian](Divergence/ProjectionTree.lean) | Almost sure divergence regions for fresh random projections of a fixed matrix satisfying the joint rank test |
| Proposition 19 | [LanguageFlow.language](Divergence/LanguageFlow.lean) | A positive definite Hessian along the missing face and a nonzero normal derivative give divergence in the original chart and crossing in angular coordinates. |
| Proposition 20 | [OutputsAll.supervised](Divergence/OutputsAll.lean) | Generic targets, open sets of divergent starts, collapsing features and a better finite predictor |
| Proposition 21 | [ReferenceFlows.fixed_network](Divergence/ReferenceFlows.lean) | Generic reference, joint genericity of the data, projected predictions, strict finite improvement and the exact cube-root rate |

### Probability results in Appendix E

The proofs below cover all seven probability propositions. The manuscript’s numerical scripts provide independent comparisons.

| Paper | Main proofs | Scope |
| --- | --- | --- |
| Proposition 1 | [EnlargedGaussian.proposition](Divergence/EnlargedGaussian.lean) and [EnlargedProbability.estimates](Divergence/EnlargedProbability.lean) | Bounds for both variance choices on the region from Theorem 1(ii). The logarithmic remainder is bounded by a constant times the width. [ChanceFour.width_four](Divergence/ChanceFour.lean) checks the width-four comparison. [ChanceFinite.open_region](Divergence/ChanceFinite.lean) supplies a positive finite-width bound from an enclosed box for independent centered Gaussian coordinates. |
| Proposition 3 | [ChanceNormal](Divergence/ChanceNormal.lean), [ChanceBatch](Divergence/ChanceBatch.lean) and [ChanceExamples](Divergence/ChanceExamples.lean) | Sharp Gaussian lower bound, uniform initial angle and the exact condition for all minibatches and step schedules |
| Proposition 5 | [ChanceSchedules](Divergence/ChanceSchedules.lean) | Euclidean divergence, time and speed bounds for angular crossing, and the product probability bound for interacting lines |
| Proposition 13 | [BoxDraw.divergence](Divergence/BoxDraw.lean) and [BoxExample.run16](BoxExample.lean) | Probability of selecting the chart of run 16 and starting in the verified region for the recorded fitting data |
| Proposition 15 | [MatrixChanceRotation.divergence](Divergence/MatrixChanceRotation.lean) and [MatrixChanceCut.probability](Divergence/MatrixChanceCut.lean) | A density on the full graph matrix, the individual matrix test and its probability under cyclic symmetry |
| Proposition 16 | [MatrixChanceAxes.experiment](Divergence/MatrixChanceAxes.lean) | Full matrix dynamics from independent uniform angles, with the larger component as denominator, and exact probabilities for the two rotations |
| Proposition 17 | [ChanceMeasured.measured](Divergence/ChanceMeasured.lean) | Minimum probability, overall and per-dataset counts exceeding 30% and the four selected values, with kernel arithmetic on all [303 covariance triples](Divergence/ChanceRows.lean) |

The map builder compares all 909 covariance coefficients with the manuscript’s saved data. Lean starts from those exact numbers. The probability theorems concern the specified initialization laws. They do not infer a frequency from the training runs.

### Standard results used in the main text

Some comments in earlier modules retain the numbering used before the probability propositions were added. The HTML gives the current reference above each affected file. In those earlier comments, Propositions 3, 4, 7, 8 and 12 correspond to Propositions 6, 7, 10, 11 and 19. Corollaries 5, 6, 9 and 10 correspond to Corollaries 8, 9, 12 and 14.

* Proposition 6 uses the smooth quotient theorem. [CollarGeometry.LocalChart](Divergence/CollarGeometry.lean) records the local coordinates from the inverse function and local flow theorems used in Proposition 7. Height is measured by the change in loss. [CollarCrossing.Clock](Divergence/CollarCrossing.lean) converts height back to physical time. Lean proves trapping, divergence and crossing from those inputs. Corollary 18 uses the same geometric inputs.
* Corollary 8 uses genericity of Morse functions in the space of smooth functions. Lean proves the convergence conclusion for a loss function that is Morse.
* For Corollary 9, [QuiverSGDMatrix.Product](Divergence/QuiverSGDMatrix.lean) describes the product of frames with orthonormal rows and its smooth polar retraction. [QuiverSGDProjection.Submersion](Divergence/QuiverSGDProjection.lean) states the metric relation between tangent spaces for the orbit projection. The proof derives the conditional expectations and the almost sure limits.

### Numerical proof of Corollary 12

The declaration `BoolQRows.corollary_nine` retains its original Lean name. It corresponds to Corollary 12 in the current manuscript. Proposition 13 concerns the probability of a fresh initialization, a separate calculation.

1. [BoolQRows.lean](BoolQRows.lean) reads the 7,544 lines in [rows.txt](verification/boolq/rows.txt) at elaboration time. Each line gives the four coordinates as integers in units of 2⁻¹⁰⁰. [BoolQ.recorded](Divergence/BoolQ.lean) checks both recorded starts as exact ratios of integers. Each is a separate initial condition for continuous gradient flow.
2. [Num.check](Divergence/Num.lean) computes outward bounds with unbounded integers. For the exponential of twice the argument it applies 1 + u ≤ exp(u) at u = 2x/2⁴⁸, truncates the lower bound at zero and squares 48 times, rounding down. The hyperbolic tangent is odd, so a lower bound at −x gives an upper bound at x. [NumExp](Divergence/NumExp.lean) proves these enclosures. This gives an independent proof of the bounds in Appendix A without modeling a floating-point library.
3. [NumGrid.cover](Divergence/NumGrid.lean) covers each closed interval, including its right endpoint. [NumRegion](Divergence/NumRegion.lean) treats all 128 × 128 cells for the four sloping faces and the lower bound on the scaled velocity. Two angular charts use 128 and 32 closed intervals. [NumUpper.upper](Divergence/NumUpper.lean) proves the uniform upper bound by the second moments. [NumCertificate.verify](Divergence/NumCertificate.lean) collects the bounds.
4. [NumEnd.corollary](Divergence/NumEnd.lean) proves that a passing check gives [the full flow statements](Divergence/NumExact.lean) for the empirical objective in both representations. The proof constructs global flows and identifies the derivative at every limiting model. The kernel checks this implication without any numerical assumption besides the Boolean test.
5. [BoolQExample.lean](BoolQExample.lean) applies the implication to the literal rows. A single use of `native_decide` in `BoolQRows.passed` evaluates the Boolean with Lean’s compiler. This step trusts compiled evaluation. [The separate report](verification/boolq/lean.txt) displays the extra dependency in both proofs. It is absent from the kernel library.

To verify the signed coordinates and fingerprints of the original experiment reports, run `python check_boolq.py`. To compare the 30,176 integers with the source feature file, run `python check_boolq.py --features PATH` with NumPy installed and the original `lowdim_features.npz`. This comparison was performed for the release. The original feature extraction and data provenance are outside Lean. The included integer rows suffice for all Lean checks. The Python reports play no part in the proof.

### Numerical proof of Proposition 13

The main proof follows the 4,096 equal cells of [0.09, 0.70] in Appendix E.3. The event concerns a fresh draw, and its probability is a lower bound for divergence.

1. [ChanceGaussian.ratios](Divergence/ChanceGaussian.lean) derives the signed ratio laws. [BoxDraw.selected_iff](Divergence/BoxDraw.lean) identifies the chart and region. [BoxBoundary.selected_eq_strict](Divergence/BoxBoundary.lean) removes ties of probability zero, and [BoxFubini.paper_mass](Divergence/BoxFubini.lean) conditions on the first ratio.
2. [BoxSection.rectangles and paper_cell](Divergence/BoxSection.lean) bound the section and its density using the four endpoints separately. In cell 4082, indexed from zero, the right section and the inner rectangle are empty. The lemma `straddling_cell` verifies an interior point missed by the two endpoint sections. [BoxIntegral.four_corners](Divergence/BoxIntegral.lean) integrates on the rectangle and assigns zero to a reversed vertical interval.
3. [BoxPaperGrid](Divergence/BoxPaperGrid.lean) proves the integer bounds for each cell. [BoxSummation.fit](Divergence/BoxSummation.lean) integrates and sums the inequalities, and [BoxPaper.gaussian](Divergence/BoxPaper.lean) gives the probability bounds conditional on this finite test. [PaperCheck.bounds](PaperCheck.lean) runs it with Lean’s compiler. [BoxExample.run16](BoxExample.lean) combines the result with the 7,544 fitting rows.

As a separate check, [BoxProbability.enclosure](Divergence/BoxProbability.lean) uses 8,192 strips over [0.09, 67/96] in the signed ratio coordinates. [BoxCheck.bounds](BoxCheck.lean) evaluates this second test. The [dependency report](verification/box/lean.txt) shows that only the original 4,096-cell calculation and the fitting rows are used by `BoxExample.run16`. The alternative calculation gives the same strict inequalities in `BoxExample.alternate`. Both calculations use Lean integer intervals independently of the paper’s Python implementation.

### Supporting proofs in the appendices

* Appendix B works in the eigenbasis. [PairedCertificate](Divergence/PairedCertificate.lean) proves eigenvalue enclosure from a residual, ordering by separated intervals and the loss upper bound with arbitrary approximate least-squares coefficients. [PairedNeuron](Divergence/PairedNeuron.lean) bounds the discarded eigencoordinates and proves the invertibility test in the Frobenius norm. The numerical estimates for the original 128-dimensional features are separate.
* For the fresh random projection, [ProjectionTree.normal](Divergence/ProjectionTree.lean) proves the nonzero normal derivative on the sphere product under the rank condition. The draw has independent standard Gaussian entries. [ProjectionRandom](Divergence/ProjectionRandom.lean) treats all specified column permutations at once. [ProjectionWitness.certified](Divergence/ProjectionWitness.lean) derives the rank test from a nonzero determinant modulo an integer. Evaluation of the particular 64 × 64 determinant on the original feature data is separate. The calculation includes the positive-diagonal QR factorization, differential, density transfer by a map with surjective differential, rescaling, and squared-error expansion. [ProjectionTree.gaussian](Divergence/ProjectionTree.lean) gives the two flows with the quotient and smooth geometry used in Proposition 7.
* For Proposition 19, [LanguageFlow.language](Divergence/LanguageFlow.lean) proves existence, uniqueness and the two outcomes for either choice of sign. [LanguageCertified](Divergence/LanguageCertified.lean) locates a critical point from gradient and Hessian bounds on a ball. [LanguageStrip](Divergence/LanguageStrip.lean) treats the quantitative neighborhood and width tests. [LanguageObjective](Divergence/LanguageObjective.lean) proves smoothness and periodicity of the finite cross-entropy objective. Each stored score offset Aᵢₖ may depend on both the observation and the byte class. The proof includes the special case of a shared bias and verifies the score at both endpoints of the chart. [LanguageVerified.language](Divergence/LanguageVerified.lean) converts the explicit bounds into the two flow conclusions. [LanguageNextByte.trajectories](Divergence/LanguageNextByte.lean) specializes the result to the finite objective. The bound via the covariance of softmax score gradients and numerical estimates on individual text objectives remain separate.
* For Proposition 21, [ReferenceZero](Divergence/ReferenceZero.lean) proves the zero-set theorem for real analytic functions. [ReferenceFlat](Divergence/ReferenceFlat.lean) proves the local flatness criterion and [ReferenceCoordinates](Divergence/ReferenceCoordinates.lean) constructs graph coordinates. [ReferenceDivision](Divergence/ReferenceDivision.lean) extends the normal part at zero reciprocal weight. [ReferenceFlows](Divergence/ReferenceFlows.lean) gives the original predictions, loss, exact rate and open dense sets of full measure. The fully connected tanh example includes the proof of infinite-dimensional span.

## Rebuild

Use Lean 4.33.0 through elan. Run these commands from the directory containing this file. The first two commands obtain the pinned dependencies and compiled Mathlib cache.

```sh
lake update
lake exe cache get
lake build
python audit.py
python check_case.py
python check_box.py
```

Use Python 3.10 or later. The first script rebuilds the library, prints the transitive axiom dependencies and recreates the kernel audit. After changes to the declarations, first run `python audit.py --prepare` to regenerate `Audit.lean`. The next two scripts compile the numerical tests and verify their applications. These calculations can take several minutes. For a quick comparison of the saved files and dependencies, use `python check_box.py --validate`. To run only the integer computation as a Lean program, use `lake env lean --run CheckRows.lean`.

The release was checked with the Lean compiler against an existing build of the pinned Mathlib revision. No Mathlib binaries are bundled. File hashes refer to the exact source bytes in the release, with LF line endings.

## Modules

| File | Subject |
| --- | --- |
| Flow.lean | Global existence and divergence of gradient flow and the criterion based on critical values |
| Regression.lean | Affine regression, inequalities for individual units and the three-point example |
| Line.lean | Planar projection, changes of coordinates and stochastic gradient descent for every minibatch sequence |
| Geometry.lean | Sphere products, root motion, normalized updates, selected BoolQ inequalities and the spectral gap |
| Paths.lean | Evaluation of directed paths, the path Gram matrix and its recursion |
| Normalizer.lean | Smoothness of the inverse square root of a positive definite matrix |
| Orbits.lean | Simultaneous normalization, changes of internal basis and freeness |
| Smooth.lean | Smooth normalization of families of generated representations |
| Moduli.lean | Homeomorphism of orbit spaces, compactness and the dimension test for existence |
| Cover.lean | The covering by a product of spheres in real rank one and the number of representatives |
| Charts.lean | Open cover by invertible path columns and compatibility of changes of coordinates |
| Predictor.lean | The nonlinear two-vertex predictor, invariance under changes of basis and loss at the root |
| Stiefel.lean | Matrices with orthonormal rows, tangent projection and the derivative of polar normalization |
| Update.lean | A normalized step that induces a map on the quotient under a hypothesis on the sampled derivative |
| SGD.lean | Conditional descent, stochastic convergence on compact spaces and finite critical sets |
| Drift.lean | Divergence on paths that remain in the specified region and statistical bounds on observed drift |

### Additional modules for Theorem 1(ii)

| Files | Role |
| --- | --- |
| Generic, DataBridge | Full rank, least squares, the residual test, a witness for every allowed dimension, and the null exceptional set |
| Jet, JetBounds, Bounds, Static | Exact second-order expansions of the activation, uniform remainder bounds and the two quantitative estimates in the region |
| Partials, Coordinates | Directional derivatives for all trainable coordinates and conservation of the difference of squared norms |
| Barrier, Recovery, Tube | Forward invariance, strictness of auxiliary constraints and recovery of the affine parameters |
| Improvement, Starts | A shared reciprocal parameter gives both strictly interior starts and a finite improvement on the other side of zero |
| Prediction, Rates, Tails, Asymptotics | Loss convergence, common growth, synchronization of the products and each signed cube-root rate |
| RegressionFlow, RegressionCase, Transfer, TheoremOne | Application to Euclidean gradient flow, reversal of the sign change and the statement for the actual data |

The earlier construction in TheoremOne supplies shared definitions and a smaller region. The current proof uses EnlargedGeometry, EnlargedStatic, EnlargedWidth and EnlargedRegion to set the constants and inequalities. EnlargedStarts and EnlargedInvariant construct the initial conditions and prove invariance. EnlargedFlow, EnlargedRates, EnlargedAssembly and EnlargedRegression give the conclusions of part (ii).

### Additional modules for Theorem 2

| Files | Role |
| --- | --- |
| Disk, Riemannian, Retraction | Compactness of the unit tangent disk and uniform estimates along smooth retraction curves |
| MeasurableFrame, GradientNorm | Measurable orthonormal coordinates and continuity of the gradient norm across charts |
| Training, CompactSGD | Conditional descent, expectations and almost sure limits derived from the sampled steps |
| TheoremTwo, Intrinsic | Construction of the gradient from the differential and the conclusion for the Riemannian manifold |

## Reading the checks

A proof of a conditional statement verifies the implication. It does not establish that a particular experiment meets its hypotheses. For Corollary 12 the separate compiled check establishes the data hypothesis. That proof concerns exact gradient flow. The additional argument about SGD in Appendix A and the unnumbered criterion involving J in Appendix E.4 are outside the numbered proofs.

The kernel library audit accepts only Lean's standard principles of propositional extensionality, classical choice and quotient soundness. It rejects unresolved proofs and additional axioms. The public declarations can use private helper lemmas, which are checked by the compiler along with the rest of the source.
