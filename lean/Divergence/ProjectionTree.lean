import Divergence.ProjectionRandom
import Divergence.ProjectionSquared

/-! Appendix corollary on a fixed data set with fresh Gaussian QR.
The first result is entirely on the sphere product. The second
applies the invariant-region theorem on a smooth quotient. -/
open Set Matrix Filter MeasureTheory
noncomputable section
namespace Divergence.ProjectionTree
open Divergence.ProjectionQR Divergence.ProjectionDraw Divergence.ProjectionOrder
open Divergence.ProjectionPermute Divergence.ProjectionChildren Divergence.ProjectionSquared
open Divergence.CollarGeometry Divergence.CollarInvariant Divergence.CollarCrossing

variable {V N I J P W C : Type} [Fintype V] [Fintype N] [Fintype I] [DecidableEq I]
  [Fintype J] [LinearOrder J] [Blocks I J] [Countable P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]
  [TopologicalSpace C] [CompactSpace C] [Nonempty C]

/-- Simultaneous nonzero normal derivative at every face minimum for
the actual squared error. The descendant frames are held fixed only
during the one-variable derivative. The minima range over every
descendant frame and every root vector on the face. -/
theorem normal {T : Matrix N V ℝ} {a : ℝ} (ha : 0 < a) (E : Frame V I J)
    (hw : (Projection.joint (covariance T a) E).rank = 2 * Fintype.card (Columns I J))
    (j : J) (σ : P → Equiv.Perm (Columns I J)) (R : P → Tree V N I W C) :
    ∀ᵐ x ∂(ProjectionGaussian.draw (V × Columns I J)), ∀ p,
      let A := reorder (σ p) (frame x)
      let L := loss T (R p) a A
      ∀ s, (∀ r, L (slice s 0) ≤ L (slice r 0)) → deriv (L ∘ slice s) 0 ≠ 0 := by
  have : CompactSpace (ProjectionSphere.Face W J C) := ProjectionSphere.compact
  have : Nonempty (ProjectionSphere.Face W J C) := ProjectionSphere.nonempty j
  filter_upwards [ProjectionRandom.generic ha E hw _ (ProjectionGaussian.density _) σ
    (fun p => family T (R p) a j)] with x hx p
  let A := reorder (σ p) (frame x)
  let B := model T (R p) a A ha j id (loss T (R p) a A) (fun _ => rfl)
  exact ProjectionLoss.regular (ProjectionRoot.reduce B) (hx p).2.2

variable {M H : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [ProperSpace H]

/-- Every pivot admits a nonempty open set of divergent starts, and
the corresponding compact gradient trajectories cross the root face.
The map π presents the model on the quotient. The two geometric
assumptions are smoothness in the chart and local coordinates from
the normalized flow at transverse minimizing pairs. -/
theorem gaussian {T : Matrix N V ℝ} {a : ℝ} (ha : 0 < a) (E : Frame V I J)
    (hw : (Projection.joint (covariance T a) E).rank = 2 * Fintype.card (Columns I J))
    (j : J) (σ : P → Equiv.Perm (Columns I J)) (R : P → Tree V N I W C)
    (π : P → ProjectionSphere.Face W (Option J) C → M)
    (F : P → Frame V I J → M → ℝ) (χ : P → H → M)
    (φ : P → Frame V I J → M → ℝ → M)
    (values : ∀ p (A : Frame V I J), Aᵀ * A = 1 → 0 < variance (covariance T a) A → ∀ s, F p A (π p s) = loss T (R p) a A s)
    (smooth : ∀ p (A : Frame V I J), Aᵀ * A = 1 → 0 < variance (covariance T a) A → ContDiff ℝ 2 (F p A ∘ χ p))
    (geometry : ∀ p (A : Frame V I J), Aᵀ * A = 1 → 0 < variance (covariance T a) A →
       (∀ s, (∀ r, F p A (face (π p) s) ≤ F p A (face (π p) r)) →
        deriv (fun t => F p A (π p (slice s t))) 0 ≠ 0) →
      ∃ B : LocalChart (F p A) (face (π p)), Coordinates B (χ p) ∧ Nonempty (Clock B (φ p A))) :
    ∀ᵐ x ∂(ProjectionGaussian.draw (V × Columns I J)), ∀ p,
      let A := reorder (σ p) (frame x)
      ProjectionLoss.Conclusion (F p A) (face (π p)) (χ p) (φ p A) := by
  have : CompactSpace (ProjectionSphere.Face W J C) := ProjectionSphere.compact
  have : Nonempty (ProjectionSphere.Face W J C) := ProjectionSphere.nonempty j
  refine ProjectionRandom.gaussian ha E hw σ (fun p => family T (R p) a j)
    F (fun p => face (π p)) χ φ ?_
  intro p A ho hv
  exact ⟨model T (R p) a A ha j (π p) (F p A) (values p A ho hv),
    smooth p A ho hv,geometry p A ho hv⟩

end Divergence.ProjectionTree
