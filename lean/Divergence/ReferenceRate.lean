import Divergence.Flow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Averages along the reference trajectory. The error in the cubic
derivative need not vanish pointwise. Its square is bounded by the
energy dissipation. -/

open Filter Topology Set
noncomputable section
namespace Divergence.ReferenceRate

private theorem upper (f d : ℝ → ℝ)
    (h : ∀ᶠ t in atTop, HasDerivAt f (d t) t ∧ d t ≤ 0) :
    ∃ K : ℝ, ∀ᶠ t in atTop, f t ≤ K := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  use f a
  have hh := antitoneOn_of_hasDerivWithinAt_nonpos (f := f) (f' := d)
    (convex_Ici a)
    (fun x hx => (ha x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (ha x (interior_subset hx)).1.hasDerivWithinAt)
    (fun x hx => (ha x (interior_subset hx)).2)
  exact eventually_atTop.2 ⟨a, fun t ht => hh (le_refl a) ht ht⟩

private theorem half (f d g L e : ℝ → ℝ) {C a b : ℝ} (hc : 0 < C)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (d t) t ∧ 0 ≤ L t ∧ HasDerivAt L (-e t) t ∧
      (d t - g t)^2 ≤ C * e t) (hg : Tendsto g atTop (𝓝 a)) (hab : a < b) :
    ∀ᶠ t in atTop, f t / t < b := by
  let δ := (b-a)/3
  have hp : 0 < δ := by unfold δ; linarith
  let F := fun t => f t + (C/δ)*L t - (a+2*δ)*t
  obtain ⟨K,hK⟩ := upper F (fun t => d t + (C/δ)*(-e t) - (a+2*δ)) (by
    filter_upwards [hd,hg.eventually_lt_const (show a < a + δ by linarith)] with t ht h
    refine ⟨?_,?_⟩
    · simpa only [F,mul_one] using
        (ht.1.fun_add (ht.2.2.1.const_mul (C/δ))).fun_sub
          ((hasDerivAt_id' t).const_mul (a+2*δ))
    · apply le_of_mul_le_mul_right _ hp
      field_simp
      nlinarith only [ht.2.2.2,sq_nonneg (d t-g t-δ/2),sq_nonneg δ,
        mul_lt_mul_of_pos_right h hp])
  have kl := (tendsto_id (x := atTop)).const_div_atTop K
  filter_upwards [hK,hd,kl.eventually_lt_const hp,eventually_gt_atTop 0] with t hk ht h h0
  rw [div_lt_iff₀ h0]
  unfold F at hk
  have le := mul_nonneg (div_pos hc hp).le ht.2.1
  have hs := (div_lt_iff₀ h0).mp (show K / t < δ from h)
  have eq : b = a+3*δ := by unfold δ; ring
  rw [eq]
  linarith only [hk,le,hs]

/-- The cubic rate follows without assuming convergence of the velocity. -/
theorem average (f d g L e : ℝ → ℝ) {C a : ℝ} (hc : 0 < C)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (d t) t ∧ 0 ≤ L t ∧ HasDerivAt L (-e t) t ∧
      (d t - g t)^2 ≤ C * e t) (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun t => f t / t) atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨?_,fun _ h => half f d g L e hc hd hg h⟩
  intro b hb
  have h := half (fun t => -f t) (fun t => -d t) (fun t => -g t) L e hc
    (by
      filter_upwards [hd] with t ht
      exact ⟨ht.1.neg,ht.2.1,ht.2.2.1,by linarith only [ht.2.2.2]⟩)
    hg.neg (neg_lt_neg hb)
  simpa only [neg_div,neg_lt_neg_iff] using h

/-- The sublevel gap goes to zero when controlled by reciprocal scale
and energy dissipation. -/
theorem energy (L e s : ℝ → ℝ) {C m : ℝ} (hc : 0 < C)
    (hd : ∀ᶠ t in atTop, 0 ≤ e t ∧ m ≤ L t ∧ HasDerivAt L (-e t) t ∧
      (L t - m)^2 ≤ C * (s t ^ 2 + e t)) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto L atTop (𝓝 m) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hd
  have mono := antitoneOn_of_hasDerivWithinAt_nonpos (f := L) (f' := fun t => -e t)
    (convex_Ici a)
    (fun x hx => (ha x hx).2.2.1.continuousAt.continuousWithinAt)
    (fun x hx => (ha x (interior_subset hx)).2.2.1.hasDerivWithinAt)
    (fun x hx => neg_nonpos.mpr (ha x (interior_subset hx)).1)
  refine tendsto_order.2 ⟨fun b hb => hd.mono fun _ h => hb.trans_le h.2.1,?_⟩
  intro b hb
  let δ := (b-m)^2/(2*C)
  have hp : 0 < δ := by unfold δ; exact div_pos (sq_pos_of_pos (sub_pos.mpr hb)) (by positivity)
  have eq : 2*C*δ = (b-m)^2 := mul_div_cancel₀ _ (by positivity)
  have small : ∃ t ≥ a, L t < b := by
    by_contra! ge
    have hl : Tendsto (fun t => s t ^ 2) atTop (𝓝 0) := by simpa using hs.pow 2
    obtain ⟨K,hK⟩ := upper (fun t => L t + δ*t) (fun t => -e t + δ) (by
      filter_upwards [hd,hl.eventually_lt_const hp,eventually_ge_atTop a] with t h ht ht'
      refine ⟨?_,?_⟩
      · simpa only [mul_one] using h.2.2.1.fun_add ((hasDerivAt_id' t).const_mul δ)
      · apply le_of_mul_le_mul_left _ hc
        nlinarith only [h.2.2.2,eq,mul_lt_mul_of_pos_left ht hc,
          pow_le_pow_left₀ (sub_pos.mpr hb).le (show b-m ≤ L t-m by linarith [ge t ht']) 2])
    obtain ⟨t,ht,hk,h⟩ := ((eventually_gt_atTop ((K-m)/δ)).and (hK.and hd)).exists
    linarith only [(div_lt_iff₀ hp).mp ht,hk,h.2.1]
  obtain ⟨t,ht,h⟩ := small
  exact (eventually_ge_atTop t).mono fun r hr => (mono ht (ht.trans hr) hr).trans_lt h

end Divergence.ReferenceRate
