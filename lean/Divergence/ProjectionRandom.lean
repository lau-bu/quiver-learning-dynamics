import Divergence.ProjectionDensity
import Divergence.ProjectionPermute
import Divergence.ProjectionSphere
import Divergence.ProjectionGaussian

/-! Random orthonormal projection of a fixed data matrix.
A single matrix of entries is orthonormalized by Gram-Schmidt. Any
permutation of the output columns may then designate the nonroot
coordinates and the root pivot. Countably many choices may share
the draw. The input law can be any law with a density. -/
open Set Filter Matrix MeasureTheory
noncomputable section
namespace Divergence.ProjectionRandom
open Divergence.ProjectionQR Divergence.ProjectionDraw Divergence.ProjectionOrder
open Divergence.ProjectionFamily Divergence.ProjectionPermute Divergence.ProjectionLoss

local instance {V I : Type} : MeasurableSpace (Base V I) := borel _
local instance {V I : Type} : BorelSpace (Base V I) := ⟨rfl⟩

variable {V N I J D P : Type} [Fintype V] [Fintype N] [Fintype I] [DecidableEq I]
  [Fintype J] [LinearOrder J] [Blocks I J]
  [TopologicalSpace D] [CompactSpace D] [Nonempty D] [Countable P]

/-- Simultaneous nonvanishing of the normal term at every face
maximizer, for any countable list of column assignments. No external
QR existence, distribution or density assumptions enter this result. -/
theorem generic {T : Matrix N V ℝ} {a : ℝ} (ha : 0 < a) (W : Frame V I J)
    (hw : (Projection.joint (covariance T a) W).rank = 2 * Fintype.card (Columns I J))
    (μ : Measure (Entries V I J)) (hμ : μ ≪ volume)
    (σ : P → Equiv.Perm (Columns I J)) (B : P → Family (Base V I) D I J) :
    ∀ᵐ x ∂μ, ∀ p, let A := reorder (σ p) (frame x);
      Aᵀ * A = 1 ∧ 0 < variance (covariance T a) A ∧
        features (covariance T a) A ∈ Good (B p) := by
  let S := covariance T a
  have hs : Sᵀ = S := by simp [S,covariance,Matrix.transpose_mul]
  have hd := ProjectionDensity.verified hs (μ := volume) Measure.AbsolutelyContinuous.rfl W hw
  have hr := regular_ae ha W hw volume Measure.AbsolutelyContinuous.rfl frame hd.factor
  obtain ⟨hm,ν,hh⟩ := hd.submersion hr
  apply ae_all_iff.mpr
  intro p
  have hg := ae_of_ae_map hm (ProjectionFamily.generic (B p) ν _ hh)
  have hgood : ∀ᵐ x : Entries V I J ∂volume,
      0 < variance S (frame x) ∧ features S (frame x) ∈ Good (B p) := by
    filter_upwards [hr,hg] with x hx hx'
    exact ⟨hx.1,hx'⟩
  have hp := ProjectionPermute.pull (σ p) hgood
  filter_upwards [Projection.rank_ae S W hw μ hμ,hp.filter_mono hμ.ae_le] with x hx hx'
  have hf := of_rank _ hx
  have h := hx' hf
  rw [left_eq _ hf] at h
  refine ⟨?_,h⟩
  convert! orth (σ p) (orthogonal hf) using 4

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]

/-- The random-projection corollary. The remaining deterministic
model inputs are the covariance formula for root reconstruction
and the standard smooth chart and gradient-flow data. -/
theorem divergence {T : Matrix N V ℝ} {a : ℝ} (ha : 0 < a) (W : Frame V I J)
    (hw : (Projection.joint (covariance T a) W).rank = 2 * Fintype.card (Columns I J))
    (μ : Measure (Entries V I J)) (hμ : μ ≪ volume)
    (σ : P → Equiv.Perm (Columns I J)) (B : P → Family (Base V I) D I J)
    (F : P → Frame V I J → M → ℝ) (η : P → D → M)
    (χ : P → E → M) (φ : P → Frame V I J → M → ℝ → M)
    (model : ∀ p (A : Frame V I J), Aᵀ * A = 1 → 0 < variance (covariance T a) A →
      ∃ R : ProjectionRoot.Model (covariance T a) A (B p) (F p A) (η p),
        Smooth (ProjectionRoot.reduce R) (χ p) (φ p A)) :
    ∀ᵐ x ∂μ, ∀ p, let A := reorder (σ p) (frame x);
      Conclusion (F p A) (η p) (χ p) (φ p A) := by
  filter_upwards [generic ha W hw μ hμ σ B] with x hx p
  obtain ⟨ho,hv,hg⟩ := hx p
  obtain ⟨R,hs⟩ := model p (reorder (σ p) (frame x)) ho hv
  exact ProjectionLoss.divergence (ProjectionRoot.reduce R) hg hs

/-- In particular, independent standard normal entries yield the
conclusion without any hypothesis about a probability distribution. -/
theorem gaussian {T : Matrix N V ℝ} {a : ℝ} (ha : 0 < a) (W : Frame V I J)
    (hw : (Projection.joint (covariance T a) W).rank = 2 * Fintype.card (Columns I J))
    (σ : P → Equiv.Perm (Columns I J)) (B : P → Family (Base V I) D I J)
    (F : P → Frame V I J → M → ℝ) (η : P → D → M)
    (χ : P → E → M) (φ : P → Frame V I J → M → ℝ → M)
    (model : ∀ p (A : Frame V I J), Aᵀ * A = 1 → 0 < variance (covariance T a) A →
      ∃ R : ProjectionRoot.Model (covariance T a) A (B p) (F p A) (η p),
        Smooth (ProjectionRoot.reduce R) (χ p) (φ p A)) :
    ∀ᵐ x ∂(ProjectionGaussian.draw (V × Columns I J)), ∀ p, let A := reorder (σ p) (frame x);
      Conclusion (F p A) (η p) (χ p) (φ p A) :=
  divergence ha W hw _ (ProjectionGaussian.density _) σ B F η χ φ model

end Divergence.ProjectionRandom
