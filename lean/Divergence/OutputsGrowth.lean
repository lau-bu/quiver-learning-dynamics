import Divergence.Flow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The scalar growth argument for the difference of squared output
norms. The energy inequality rules out a bounded difference even
when the other network parameters are free to diverge. -/

open Filter Set Topology
noncomputable section
namespace Divergence.OutputsGrowth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L : E → ℝ} {θ : ℝ → E}

/-- A positive inverse-norm drift forces the output norm to infinity. -/
theorem diverges (hL : Differentiable ℝ L) (hθ : ∀ t, 0 ≤ t →
    HasDerivAt θ (-gradient L (θ t)) t)
    (hl : ∀ t, 0 ≤ t → 0 ≤ L (θ t))
    (ρ D d : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (hr : ∀ t, 0 ≤ t → 0 < ρ t ∧ ρ t ≤ ‖θ t‖)
    (hd : ∀ t, 0 ≤ t → HasDerivAt D (d t) t ∧ b ≤ d t * ρ t ∧ D t ≤ ρ t ^ 2) :
    Tendsto ρ atTop atTop := by
  let C := 2 * L (θ 0) + 2 * ‖θ 0‖ ^ 2
  have hc : 0 ≤ C := by unfold C; linarith [hl 0 le_rfl, sq_nonneg ‖θ 0‖]
  have hbound {s t : ℝ} (ht : 1 ≤ t) (hs : s ∈ Icc 0 t) : ρ s ^ 2 ≤ C * t := by
    have h := Flow.displacement_sq_le (fun x => (hL x).hasGradientAt) hs.1
      (fun r hr => hθ r hr.1)
    rw [sub_zero] at h
    have h' := (hr s hs.1).2.trans (norm_le_norm_sub_add (θ s) (θ 0))
    unfold C
    linarith only [pow_le_pow_left₀ (hr s hs.1).1.le h' 2,
      sq_nonneg (‖θ s - θ 0‖ - ‖θ 0‖),h,
      mul_nonneg hs.1 (hl s hs.1),mul_le_mul_of_nonneg_right hs.2 (hl 0 le_rfl),
      mul_le_mul_of_nonneg_left ht (sq_nonneg ‖θ 0‖)]
  refine tendsto_atTop.2 fun R => ?_
  let K := R ^ 2 - D 0
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (K ^ 2 * C / b^2)]
    with t ht ht'
  by_contra! hsmall
  have ht0 : 0 < t := by linarith
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope D d ht0
    (fun r hr => (hd r hr.1).1.continuousAt.continuousWithinAt)
    (fun r hr => (hd r hr.1.le).1)
  have he := (hd s hs.1.le).2.1
  rw [eq,sub_zero,div_mul_eq_mul_div] at he
  have hb' := (le_div_iff₀ ht0).mp he
  have hR := (hd t ht0.le).2.2.trans (pow_le_pow_left₀ (hr t ht0.le).1.le hsmall.le 2)
  have hk : b * t ≤ K * ρ s := hb'.trans
    (mul_le_mul_of_nonneg_right (show D t - D 0 ≤ K by unfold K; linarith) (hr s hs.1.le).1.le)
  have hc' := (pow_le_pow_left₀ (mul_pos hb ht0).le hk 2).trans_eq (mul_pow K (ρ s) 2)
  have hlt := mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos hb)).mp ht') ht0
  linarith only [hlt,hc',mul_le_mul_of_nonneg_left (hbound ht (Ioo_subset_Icc_self hs)) (sq_nonneg K)]

end Divergence.OutputsGrowth
