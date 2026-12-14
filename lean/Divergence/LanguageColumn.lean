import Divergence.LanguageBall

/-! Control of the directional derivatives at angular distance s
from their values on the face. Only one column of the Hessian
enters the estimates. -/
open Set Real
noncomputable section
namespace Divergence.LanguageColumn
open FaceSmoothField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ℝ × (ι → ℝ) → ℝ}
local notation "Y" => ι → ℝ
local notation "X" => ℝ × (ι → ℝ)

/-- The absolute Hessian entry in the normal direction and direction v. -/
def entry (F : ℝ × (ι → ℝ) → ℝ) (x v : X) := |fderiv ℝ (fderiv ℝ F) x (1,0) v|

omit [DecidableEq ι] in
theorem variation (h : ContDiff ℝ 2 F) (y : Y) (v : X) {Q s : ℝ}
    (hs : 0 ≤ s) (bound : ∀ u ∈ Icc 0 s, entry F (u,y) v ≤ Q) :
    |fderiv ℝ F (s,y) v - fderiv ℝ F (0,y) v| ≤ Q*s := by
  rcases hs.eq_or_lt with he|hpos
  · simp [← he]
  let f := fun t => fderiv ℝ F (t,y) v
  let g := fun t => fderiv ℝ (fderiv ℝ F) (t,y) (1,0) v
  have h' : ContDiff ℝ 1 (fderiv ℝ F) := h.fderiv_right (by decide)
  have d (t) : HasDerivAt f (g t) t := by
    have p := ((h'.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ y))).clm_apply (hasDerivAt_const _ v)
    simpa only [map_zero,add_zero] using! p
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope f g hpos
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
  have b : |g u| ≤ Q := bound u (Ioo_subset_Icc_self hu)
  rw [eq,sub_zero,abs_div,abs_of_pos hpos,div_le_iff₀ hpos] at b
  exact b

omit [DecidableEq ι] in
theorem speed (h : ContDiff ℝ 2 F) (y : Y) {Q s δ ν : ℝ}
    (ini : ν ≤ normal F (0,y)) (hs : s ∈ Icc 0 δ)
    (bound : ∀ u ∈ Icc 0 δ, entry F (u,y) (1,0) ≤ Q) (small : Q*δ ≤ ν/2) :
    ν/2 ≤ normal F (s,y) := by
  have v : |normal F (s,y) - normal F (0,y)| ≤ Q*s :=
    variation h y (1,0) hs.1 (fun u hu => bound u ⟨hu.1,hu.2.trans hs.2⟩)
  have p : 0 ≤ Q := le_trans (abs_nonneg _) (bound s hs)
  linarith only [ini,small,(abs_le.mp v).1,mul_le_mul_of_nonneg_left hs.2 p]

theorem squared (h : ContDiff ℝ 2 F) (y : Y) (Q : Y) {s δ : ℝ}
    (hs : s ∈ Icc 0 δ)
    (bound : ∀ u ∈ Icc 0 δ, ∀ i, entry F (u,y) (0,Pi.single i 1) ≤ Q i) :
    ∑ i, (part F (s,y) i - part F (0,y) i)^2 ≤ δ^2 * ∑ i, Q i ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have v : |part F (s,y) i - part F (0,y) i| ≤ Q i*s :=
    variation h y (0,Pi.single i 1) hs.1 (fun u hu => bound u ⟨hu.1,hu.2.trans hs.2⟩ i)
  have p : 0 ≤ Q i := le_trans (abs_nonneg _) (bound s hs i)
  rw [← sq_abs,← mul_pow,mul_comm δ]
  exact pow_le_pow_left₀ (abs_nonneg _) (v.trans (mul_le_mul_of_nonneg_left hs.2 p)) _

end Divergence.LanguageColumn
