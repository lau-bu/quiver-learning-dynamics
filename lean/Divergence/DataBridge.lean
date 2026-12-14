import Divergence.Generic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The affine least squares equations as data for the open divergence
region of Theorem 1(ii). This includes the factor 1/b in β and shows
exactly where the factor 1/b² in the residual test originates. -/

open Matrix
noncomputable section
namespace Divergence.DataBridge
open Divergence.Generic

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- The augmented design acting on Euclidean coefficient vectors. -/
def X (d : Data I J) : EuclideanSpace ℝ (Option J) →L[ℝ] EuclideanSpace ℝ I :=
  (Matrix.toLpLin 2 2 (design d)).toContinuousLinearMap

/-- The least squares coefficients divided by the activation slope. -/
def beta (d : Data I J) (b : ℝ) : EuclideanSpace ℝ (Option J) :=
  WithLp.toLp 2 (b⁻¹ • ((normal d)⁻¹ *ᵥ ((design d)ᵀ *ᵥ labels d)))

def r (d : Data I J) : I → ℝ := fit d - labels d

theorem fitted (d : Data I J) {b : ℝ} (hb : b ≠ 0) (i : I) :
    b * X d (beta d b) i = fit d i := by
  change b * (design d *ᵥ (b⁻¹ • ((normal d)⁻¹ *ᵥ ((design d)ᵀ *ᵥ labels d)))) i = _
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hb]
  rfl

/-- The two tests imply all hypotheses on the design, affine predictor
and signed curvature used in the regression argument. -/
theorem tests (d : Data I J) {b c : ℝ} (hb : b ≠ 0)
    (hX : Function.Injective (design d).mulVec) (hn : gamma b c d ≠ 0) :
    Function.Injective (X d) ∧ beta d b ≠ 0 ∧
    (∀ i, r d i = b * X d (beta d b) i - labels d i) ∧
    (∀ v, ∑ i, r d i * X d v i = 0) ∧
    gamma b c d = c * ∑ i, r d i * X d (beta d b) i ^ 2 := by
  have hg : gamma b c d = c * ∑ i, r d i * X d (beta d b) i ^ 2 := by
    rw [gamma, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change c / b ^ 2 * (r d i * fit d i ^ 2) = _
    rw [← fitted d hb i]
    field_simp
  refine ⟨?_, ?_, ?_, ?_, hg⟩
  · intro u v hev
    have h : design d *ᵥ u.ofLp = design d *ᵥ v.ofLp := congrArg WithLp.ofLp hev
    exact congrArg (WithLp.toLp 2) (hX h)
  · intro h
    exact hn (by rw [hg]; simp [h])
  · intro i
    rw [fitted d hb i]
    rfl
  · intro v
    exact fit_orthogonal d hX v.ofLp

end Divergence.DataBridge
