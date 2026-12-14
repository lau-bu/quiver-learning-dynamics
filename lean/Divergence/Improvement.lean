import Divergence.Generic
import Divergence.Jet
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Positivity

/-! Reciprocal coordinates for Theorem 1(ii). Each of the m units has
output weight 1/s and input weight s T / m. The argument q is the vector
of values Xu. The scale T is arbitrary, including the value chosen when
constructing strictly interior initial data. -/

open Filter Topology Matrix
noncomputable section
namespace Divergence.Improvement

variable {σ : ℝ → ℝ} {m T s : ℝ} {I : Type} [Fintype I] {q y fit : I → ℝ}

/-- Extension across s = 0 of the contribution of all m identical units. -/
def value (σ : ℝ → ℝ) (m T x s : ℝ) : ℝ :=
  T * x * dslope σ 0 (s * T / m * x)

def loss (σ : ℝ → ℝ) (m T : ℝ) (q y : I → ℝ) (s : ℝ) : ℝ :=
  (∑ i, (value σ m T (q i) s - y i) ^ 2) / 2

/-- The residual test evaluated at any affine prediction vector. -/
def residualTest (σ : ℝ → ℝ) (fit y : I → ℝ) : ℝ :=
  deriv (deriv σ) 0 / deriv σ 0 ^ 2 * ∑ i, (fit i - y i) * fit i ^ 2

theorem value_eq (h0 : σ 0 = 0) (hm : m ≠ 0) (hs : s ≠ 0) (T x : ℝ) :
    value σ m T x s = m * (1 / s * σ (s * T / m * x)) := by
  have h := sub_smul_dslope σ 0 (s * T / m * x)
  rw [h0, sub_zero, sub_zero, smul_eq_mul] at h
  unfold value
  rw [← h]
  field_simp

theorem value_zero (σ : ℝ → ℝ) (m T x : ℝ) :
    value σ m T x 0 = deriv σ 0 * T * x := by
  simp only [value, zero_mul, zero_div, dslope_same]
  ring

theorem value_deriv (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (m T x : ℝ) :
    HasDerivAt (value σ m T x) (deriv (deriv σ) 0 * (T * x) ^ 2 / (2 * m)) 0 := by
  have hx := ((((hasDerivAt_id' (0 : ℝ)).mul_const T).div_const m).mul_const x)
  have hd := (Jet.slope_deriv hσ h0).comp_of_eq 0 hx (by simp)
  convert! hd.const_mul (T * x) using 1
  ring

theorem loss_zero (hfit : ∀ i, deriv σ 0 * T * q i = fit i) (m : ℝ) :
    loss σ m T q y 0 = (∑ i, (fit i - y i) ^ 2) / 2 := by
  simp_rw [loss, value_zero, hfit]

/-- The derivative varies s in every unit at once. The scale T disappears
after using b T q = fit. -/
theorem loss_deriv (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hm : m ≠ 0) (hfit : ∀ i, deriv σ 0 * T * q i = fit i) :
    HasDerivAt (loss σ m T q y) (residualTest σ fit y / (2 * m)) 0 := by
  have h (i : I) : HasDerivAt (fun s => (value σ m T (q i) s - y i) ^ 2)
      (deriv (deriv σ) 0 / deriv σ 0 ^ 2 * ((fit i - y i) * fit i ^ 2) / m) 0 := by
    convert! ((value_deriv hσ h0 m T (q i)).sub_const (y i)).fun_pow 2 using 1
    rw [← hfit i]
    simp only [value_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).div_const 2
  convert! hsum using 1
  unfold residualTest
  rw [← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- On the punctured reciprocal ray the network converges to the prescribed
affine fit. The second limit is the corresponding loss. -/
theorem ray_limit (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hm : m ≠ 0) (hfit : ∀ i, deriv σ 0 * T * q i = fit i) (y : I → ℝ) :
    Tendsto (fun s : ℝ => fun i => m * (1 / s * σ (s * T / m * q i)))
      (𝓝[≠] 0) (𝓝 fit) ∧
    Tendsto (fun s : ℝ => (∑ i, (m * (1 / s * σ (s * T / m * q i)) - y i) ^ 2) / 2)
      (𝓝[≠] 0) (𝓝 ((∑ i, (fit i - y i) ^ 2) / 2)) := by
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    rw [← hfit i, ← value_zero σ m]
    refine (value_deriv hσ h0 m T (q i)).continuousAt.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact value_eq h0 hm hs _ _
  · rw [← loss_zero hfit m]
    refine (loss_deriv (y := y) hσ h0 hb hm hfit).continuousAt.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ 0 := hs
    simp_rw [loss, value_eq h0 hm hne]


/-- A nonzero residual test gives strict descent for every sufficiently
small nonzero s of sign opposite to that test. -/
theorem opposite_sign (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hm : 0 < m) (hfit : ∀ i, deriv σ 0 * T * q i = fit i)
    (hg : residualTest σ fit y ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, s * residualTest σ fit y < 0 →
      (∑ i, (m * (1 / s * σ (s * T / m * q i)) - y i) ^ 2) / 2 <
        (∑ i, (fit i - y i) ^ 2) / 2 := by
  let g := residualTest σ fit y
  have pos : 0 < g * (g / (2 * m)) := by
    rw [← mul_div_assoc, ← sq]
    exact div_pos (sq_pos_of_ne_zero hg) (by positivity)
  have h := ((loss_deriv (y := y) hσ h0 hb hm.ne' hfit).tendsto_slope.const_mul g).eventually (lt_mem_nhds pos)
  filter_upwards [h, self_mem_nhdsWithin] with s hs hs0
  have hn : s ≠ 0 := hs0
  intro hsg
  have neg := mul_neg_of_neg_of_pos hsg hs
  rw [slope_def_field, sub_zero] at neg
  have hlt : loss σ m T q y s < loss σ m T q y 0 := by
    apply sub_neg.mp
    apply neg_of_mul_neg_left _ (sq_nonneg g)
    convert! neg using 1
    unfold g
    field_simp
  rw [loss_zero hfit] at hlt
  simpa only [loss, value_eq h0 hm.ne' hn] using hlt

/-- The shared reciprocal curve attains smaller loss at finite weights. -/
theorem better (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hm : 0 < m) (hfit : ∀ i, deriv σ 0 * T * q i = fit i)
    (hg : residualTest σ fit y ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ (∑ i, (m * (1 / s * σ (s * T / m * q i)) - y i) ^ 2) / 2 <
        (∑ i, (fit i - y i) ^ 2) / 2 := by
  have he := opposite_sign hσ h0 hb hm hfit hg
  rcases lt_or_gt_of_ne hg with hn | hp
  · obtain ⟨s, h, hs⟩ :=
      ((he.filter_mono (nhdsGT_le_nhdsNE _)).and (show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin)).exists
    exact ⟨s, ne_of_gt hs, h (mul_neg_of_pos_of_neg hs hn)⟩
  · obtain ⟨s, h, hs⟩ :=
      ((he.filter_mono (nhdsLT_le_nhdsNE _)).and (show ∀ᶠ s in 𝓝[<] (0 : ℝ), s < 0 from self_mem_nhdsWithin)).exists
    exact ⟨s, ne_of_lt hs, h (mul_neg_of_neg_of_pos hs hp)⟩


/-- For a positive strength T, taking w sufficiently large makes the
other inequalities strict at z=T/(mw). Here I₀ is the squared norm of
the chosen input coefficient vector. -/
theorem interior (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hm : 0 < m) (hfit : ∀ i, deriv σ 0 * T * q i = fit i)
    (y : I → ℝ) (I₀ : ℝ) {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d) :
    ∀ᶠ w : ℝ in atTop, let z := T / (m * w)
      0 < w ∧ |z| < d ∧ 1 + z ^ 2 < w ^ 2 ∧ |(I₀ - m * z ^ 2) - I₀| < δ ∧
      (∑ i, (m * (w * σ (z * q i)) - y i) ^ 2) / 2 <
        (∑ i, (fit i - y i) ^ 2) / 2 + δ := by
  have hz : Tendsto (fun w : ℝ => T / (m * w)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (T / m)
  have hi : Tendsto (fun w : ℝ => |(I₀ - m * (T / (m * w)) ^ 2) - I₀|) atTop (𝓝 0) := by
    simpa using (((hz.pow 2).const_mul m).const_sub I₀ |>.sub_const I₀).abs
  have hL := (ray_limit hσ h0 hb hm.ne' hfit y).2.comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE _))
  have hx : Tendsto (fun w : ℝ => |T / (m * w)|) atTop (𝓝 0) := by simpa using hz.abs
  filter_upwards [eventually_gt_atTop (2 : ℝ), hx.eventually (gt_mem_nhds hd),
      hx.eventually (gt_mem_nhds zero_lt_one), hi.eventually (gt_mem_nhds hδ),
      hL.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))] with w hw hd' h1 hI hl
  refine ⟨by linarith, hd', ?_, hI, ?_⟩
  · obtain ⟨hn, hp⟩ := abs_lt.mp h1
    nlinarith
  · have hw0 : w ≠ 0 := by linarith
    have he : w⁻¹ * T / m = T / (m * w) := by field_simp
    simpa only [Function.comp_apply, one_div, inv_inv, he] using hl


open Divergence.Generic

/-- Strict improvement in the actual width-|K| network on the data
satisfying the two tests, with finite shared output and input weights. -/
theorem finite_weights {J : Type} [Fintype J] [DecidableEq J]
    (K : Type) [Fintype K] [Nonempty K]
    (d : Data I J) (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hg : gamma (deriv σ 0) (deriv (deriv σ) 0) d ≠ 0) :
    ∃ (u : Option J → ℝ) (a v : K → ℝ),
      (∑ i, ((∑ j, a j * σ (v j * (design d *ᵥ u) i)) - labels d i) ^ 2) / 2 <
        (∑ i, (Generic.fit d i - labels d i) ^ 2) / 2 := by
  let u := (deriv σ 0)⁻¹ • ((normal d)⁻¹ *ᵥ ((design d)ᵀ *ᵥ labels d))
  have hf (i : I) : deriv σ 0 * 1 * (design d *ᵥ u) i = Generic.fit d i := by
    unfold u
    rw [mul_one, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hb]
    rfl
  have hm : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  obtain ⟨s, _, hs⟩ := better (y := labels d) hσ h0 hb hm hf hg
  refine ⟨u, fun _ => 1 / s, fun _ => s / Fintype.card K, ?_⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hs

end Divergence.Improvement
