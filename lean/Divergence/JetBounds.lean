import Divergence.Jet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Positivity

/-! Uniform second-order Taylor bounds for one unit on the finite data.
Only the image of the input under the design map has to range over a
finite-dimensional space. -/

open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.JetBounds

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {ι : Type*} [Fintype ι] {σ : ℝ → ℝ}

local notation "V" => EuclideanSpace ℝ ι

/-- The vector of responses of one unit in the signed coordinates. -/
def F (σ : ℝ → ℝ) (ε : ℝ) (x : U →L[ℝ] V) (u : U) (z : ℝ) : V :=
  WithLp.toLp 2 fun i => ε * σ (ε * z * x u i)

/-- Pair the current residual with the directional derivative in the
input coefficient vector. The sign cancels because ε² = 1. -/
def D (σ : ℝ → ℝ) (ε : ℝ) (x : U →L[ℝ] V) (u : U) (z : ℝ) (R : V) (v : U) :=
  ∑ i, R i * (z * deriv σ (ε * z * x u i) * x v i)

private def responseCoeff (σ : ℝ → ℝ) (ε : ℝ) (p : V × V × ℝ) : V :=
  WithLp.toLp 2 fun i => ε * Jet.Q σ (ε * p.2.2 * p.1 i) * p.1 i ^ 2

private def derivativeCoeff (σ : ℝ → ℝ) (ε : ℝ) (p : V × V × ℝ) : V :=
  WithLp.toLp 2 fun i => p.2.1 i * ε * Jet.K σ (ε * p.2.2 * p.1 i) * p.1 i

private theorem response_eq (h0 : σ 0 = 0) {ε : ℝ} (he : ε ^ 2 = 1) (x : U →L[ℝ] V)
    (u : U) (R : V) (z : ℝ) :
    F σ ε x u z - z • ((deriv σ 0 • x) u) =
      z ^ 2 • responseCoeff σ ε (x u, R, z) := by
  ext i
  change ε * σ (ε * z * x u i) - z * (deriv σ 0 * x u i) =
    z ^ 2 * (ε * Jet.Q σ (ε * z * x u i) * x u i ^ 2)
  rw [(Jet.expansion h0 (ε * z * x u i)).1]
  ring_nf
  rw [show ε ^ 3 = ε by rw [pow_succ, he, one_mul], he]
  ring

private theorem derivative_eq (h0 : σ 0 = 0) (ε : ℝ) (x : U →L[ℝ] V)
    (u : U) (R : V) (z : ℝ) (v : U) :
    D σ ε x u z R v - z * ⟪R, (deriv σ 0 • x) v⟫ =
      z ^ 2 * ⟪derivativeCoeff σ ε (x u, R, z), x v⟫ := by
  simp only [D, PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change R i * (z * deriv σ (ε * z * x u i) * x v i) -
      z * (deriv σ 0 * x v i * R i) =
    z ^ 2 * (x v i * (R i * ε * Jet.K σ (ε * z * x u i) * x u i))
  rw [(Jet.expansion h0 (ε * z * x u i)).2]
  ring

/-- Both unit errors are bounded by a common constant times z².
The derivative estimate is uniform over all directions v. -/
theorem estimates (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) {ε : ℝ} (he : ε ^ 2 = 1)
    (x : U →L[ℝ] V) (M : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : U) (R : V) (z : ℝ),
      ‖u‖ ≤ M → ‖R‖ ≤ M → |z| ≤ M →
      ‖F σ ε x u z - z • ((deriv σ 0 • x) u)‖ ≤ B * z ^ 2 ∧
      ∀ v, |D σ ε x u z R v - z * ⟪R, (deriv σ 0 • x) v⟫| ≤ B * z ^ 2 * ‖v‖ := by
  obtain ⟨hq, hk, _, _⟩ := Jet.coefficients hσ h0
  have hf : Continuous (responseCoeff (ι := ι) σ ε) := by
    unfold responseCoeff
    fun_prop
  have hd : Continuous (derivativeCoeff (ι := ι) σ ε) := by
    unfold derivativeCoeff
    fun_prop
  have hs := (isCompact_closedBall (0 : V) (‖x‖ * M)).prod
    ((isCompact_closedBall (0 : V) M).prod (isCompact_closedBall (0 : ℝ) M))
  obtain ⟨a, ha⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨b, hb⟩ := hs.exists_bound_of_continuousOn hd.continuousOn
  let B := max (max 1 a) (b * ‖x‖)
  have hA : a ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB : b * ‖x‖ ≤ B := le_max_right _ _
  refine ⟨B, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro u R z hu hR hz
  have hx := (x.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg x))
  have mem : (x u, R, z) ∈ (Metric.closedBall (0 : V) (‖x‖ * M)) ×ˢ
      ((Metric.closedBall (0 : V) M) ×ˢ (Metric.closedBall (0 : ℝ) M)) := by
    simpa only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      using And.intro hx (And.intro hR hz)
  constructor
  · rw [response_eq h0 he x u R z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      mul_comm B]
    exact mul_le_mul_of_nonneg_left ((ha _ mem).trans hA) (sq_nonneg _)
  · intro v
    rw [derivative_eq h0, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hp := (norm_nonneg _).trans (hb _ mem)
    calc
      _ ≤ z ^ 2 * (b * (‖x‖ * ‖v‖)) := mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hb _ mem) (x.le_opNorm v) (norm_nonneg _) hp)) (sq_nonneg _)
      _ = b * ‖x‖ * z ^ 2 * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
        (norm_nonneg _)

end Divergence.JetBounds
