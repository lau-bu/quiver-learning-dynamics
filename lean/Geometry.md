# Geometry of the normalized model

The geometric comparison in Section 5 uses George Jeffreys and Siu-Cheong Lau, [Kähler Geometry of Quiver Varieties and Machine Learning](https://arxiv.org/abs/2101.11487v3), and the accompanying [Lean verification map](https://math.bu.edu/people/lau/Lau/Kahler_Quiver_Lean_Verification_Map.html). The earlier package uses Lean 4.24.0 and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The present proofs compile independently in Lean 4.33.0. No declaration or compiled object from the older project is a build dependency.

## From paths to the quotient

At vertex i, a column of ρᵢ records one external basis vector carried along a directed path to i. Generation means that these columns span the internal space. The Gram matrix Gᵢ = ρᵢρᵢ* is then positive definite. The star denotes conjugate transpose.

1. `Paths.gram_recursion` splits the paths by their final arrow. This is the step that turns the positive inverse square root of Gᵢ into a simultaneous normalization of all the incoming rows. The proof uses finite incoming degree and a well-founded ordering of the vertices.
2. `Orbits.change_normalized_iff` shows that two normalized representatives can differ only by orthogonal or unitary matrices. `Orbits.free` shows that no nonidentity change fixes a generated representation.
3. `Moduli.modelHomeomorph` constructs the homeomorphism between the normalized orbit space and the generated orbit space. `Moduli.models_compact` and `Moduli.models_nonempty` give compactness and the precise dimension test. In real rank one, `Cover.finite_model_cover` proves that the normalized representatives form a covering with one independent sign per vertex.
4. `Smooth.smooth_simultaneous_normalization` proves smoothness on smooth coordinate families of generated representations. Proposition 6 uses the standard smooth quotient theorem as an external result. A free smooth action of a compact Lie group on the manifold of normalized frames gives the orbit space a smooth manifold structure. Neither Theorem 1 nor Theorem 2 invokes this result in Lean.

## Correspondence with the earlier Lean proofs

| Earlier result and file | Use in this project |
| --- | --- |
| [Lemmas 3.1–3.2](https://math.bu.edu/people/lau/Lau/Kahler_Quiver_Lean_Verification_Map.html#entry-3-1-3-2), `GrassmannMetric.lean` | `Normalizer` generalizes the positive representative calculation to real or complex positive definite matrices and proves smooth dependence. |
| [Theorem 3.7](https://math.bu.edu/people/lau/Lau/Kahler_Quiver_Lean_Verification_Map.html#entry-3-7), `SmoothPathGram.lean`, `ExactAcyclicGram.lean`, `PathGramMetric.lean` | `Paths`, `Orbits` and `Smooth` adapt evaluation, last-arrow indexing, changes of basis and smoothness to incoming row matrices. |
| `StableQuiverModuliAtlas.lean`, `stable_gauge_free` | `Orbits.free` uses a right inverse of the full path matrix. |
| [Lemma 4.13](https://math.bu.edu/people/lau/Lau/Kahler_Quiver_Lean_Verification_Map.html#entry-4-13) and [Proposition 4.20](https://math.bu.edu/people/lau/Lau/Kahler_Quiver_Lean_Verification_Map.html#entry-4-20), `FramedActivationDescent.lean`, `QuiverNetworkInvariance.lean` | The prior work explains why nonlinear evaluation needs a change-of-basis proof. `Predictor` checks this paper’s two orthogonal projectors and its activation in fixed external coordinates directly. |
| [Lemmas 4.14–4.15](https://math.bu.edu/people/lau/Lau/Kahler_Quiver_Lean_Verification_Map.html#entry-4-14-4-15), `FlatNetworkChart.lean`, `GITPathCharts.lean` | `Charts` uses the corrected transformation at both ends of an arrow. It proves that invertible choices of path columns cover the generated locus, and that switching preserves the model and composes on triple overlaps. |

## Training on normalized frames

`Stiefel.polar_first_order` checks the derivative along every tangent line. `Update.quotient_step_mk` checks a full step on orbit classes when the derivative field transforms by the same basis changes as the frames. Equivariance here means precisely that transformation rule. These statements address the geometry of a step. Theorem 2 proves the uniform estimates for any smooth retraction satisfying its hypotheses. For Corollary 9, `QuiverSGD.sgd` now derives the stochastic estimates from the sampled update. The standard facts about the smooth product of frames, its polar retraction and the quotient metric are explicit hypotheses.
