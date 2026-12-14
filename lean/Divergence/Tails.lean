import Divergence.Rates
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tail identities for the regression flow

The input D records the extension of (zH′−H)/z² to z = 0 and C the
extension of (H′(z)−H′(0))/z. Here g = H′(0). The positive limiting
total and vanishing scales imply divergence without a separate
unboundedness assumption.
-/

open Filter Topology
noncomputable section
namespace Divergence.Tails
variable {J : Type*} [Fintype J] {w z wd C D : J → ℝ → ℝ}
  {L Ld g : ℝ → ℝ} {κ T : ℝ}

/-- If the total response tends to a positive limit while all input
scales vanish, the sum of the nonnegative output weights diverges. -/
theorem total_diverges (hT : 0 < T)
    (hw : ∀ᶠ t in atTop, ∀ j, 0 ≤ w j t)
    (hz : ∀ j, Tendsto (z j) atTop (𝓝 0))
    (hs : Tendsto (fun t => ∑ j, w j t * z j t) atTop (𝓝 T)) :
    Tendsto (fun t => ∑ j, w j t) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  let R := max K 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right K 1)
  let ε := (T / 2) / R
  have he : 0 < ε := by dsimp [ε]; positivity
  have hsmall : ∀ᶠ t in atTop, ∀ j, z j t < ε :=
    eventually_all.2 fun j => (hz j).eventually_lt_const he
  filter_upwards [hw,hsmall,hs.eventually_const_lt (show T/2 < T by linarith)]
    with t ht hlt hts
  have hbound : (∑ j, w j t * z j t) ≤ (∑ j, w j t) * ε := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlt j).le (ht j)
  apply (le_max_left K 1).trans
  apply le_of_mul_le_mul_right _ he
  have heq : R * ε = T/2 := by dsimp only [ε]; field_simp
  exact heq.le.trans (hts.le.trans hbound)

private theorem sqrt_ratio {u v : ℝ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hu : ∀ᶠ t in atTop, 1 ≤ u t ∧ 1 ≤ u t ^ 2 - v t ^ 2) :
    Tendsto (fun t => u t / √(u t^2 - v t^2)) atTop (𝓝 1) := by
  have hv' := ((hv.pow 2).const_add 1)
  norm_num at hv'
  have hbounds : ∀ᶠ t in atTop, 1 ≤ u t / √(u t^2 - v t^2) ∧
      u t / √(u t^2 - v t^2) ≤ 1 + v t^2 := by
    filter_upwards [hu] with t ht
    let h := √(u t^2 - v t^2)
    have h1 : 1 ≤ h := by simpa [h] using Real.sqrt_le_sqrt ht.2
    have hh : h^2 = u t^2 - v t^2 := Real.sq_sqrt (zero_le_one.trans ht.2)
    have hw := ht.1
    have h2 : h ≤ u t := by nlinarith [sq_nonneg (v t)]
    have h3 := zero_lt_one.trans_le h1
    refine ⟨(le_div_iff₀ h3).2 (by simpa using h2), (div_le_iff₀ h3).2 ?_⟩
    change u t ≤ (1 + v t^2) * h
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ u t + h - 1 by linarith),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg (v t))]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv'
    (hbounds.mono fun _ ht => ht.1) (hbounds.mono fun _ ht => ht.2)

variable (hκ : 0 < κ) (hT : 0 < T)
    (htail : ∀ᶠ t in atTop, 0 ≤ L t ∧ HasDerivAt L (Ld t) t ∧ ∀ j,
      1 ≤ w j t ∧ 1 ≤ w j t ^ 2 - z j t ^ 2 ∧
      HasDerivAt (w j) (wd j t) t ∧
      HasDerivAt (z j) (-w j t * (g t + C j t * z j t)) t ∧
      w j t * wd j t - z j t * (-w j t * (g t + C j t * z j t)) =
        w j t * D j t * z j t ^ 2 ∧
      (-w j t * (g t + C j t * z j t)) ^ 2 ≤ -Ld t)
    (hz : ∀ j, Tendsto (z j) atTop (𝓝 0))
    (hwd : ∀ j, Tendsto (wd j) atTop (𝓝 0))
    (hD : ∀ j, Tendsto (D j) atTop (𝓝 (κ/2)))
    (hC : ∀ j, Tendsto (C j) atTop (𝓝 κ))
    (hs : Tendsto (fun t => ∑ j, w j t * z j t) atTop (𝓝 T))

/-- Construct the quantities needed for the rate comparison directly
from the first-order equations. -/
def dynamics : Rates.Dynamics J where
  w := w
  z := z
  wd := wd
  h := fun j t => √(w j t ^ 2 - z j t ^ 2)
  A := fun j t => w j t / √(w j t ^ 2 - z j t ^ 2) * D j t
  C := C
  E := L
  Ed := Ld
  g := g
  κ := κ
  T := T
  kpos := hκ
  tpos := hT
  tail := by
    filter_upwards [htail] with t ht
    refine ⟨ht.1, ht.2.1, fun j => ?_⟩
    obtain ⟨hw,hh,dw,dz,he,hb⟩ := ht.2.2 j
    have hp := zero_lt_one.trans_le hh
    refine ⟨by simpa using Real.sqrt_le_sqrt hh,hw,Real.sq_sqrt hp.le,dw,dz,?_,hb⟩
    have hd := ((dw.fun_pow 2).fun_sub (dz.fun_pow 2)).sqrt hp.ne'
    convert! hd using 1
    norm_num
    have heq : 2 * w j t * wd j t - 2 * z j t * (-w j t * (g t + C j t * z j t)) =
        2 * (w j t * D j t * z j t ^ 2) := by linarith only [he]
    norm_num at heq
    rw [heq]
    have hpos := Real.sqrt_pos.2 hp
    field_simp
  zlim := hz
  wdlim := hwd
  Alim := by
    intro j
    have hu := htail.mono (fun _ ht => And.intro (ht.2.2 j).1 (ht.2.2 j).2.1)
    simpa only [one_mul] using (sqrt_ratio (hz j) hu).mul (hD j)
  Clim := hC
  unbounded := total_diverges hT
    (htail.mono fun _ ht j => zero_le_one.trans (ht.2.2 j).1) hz hs
  total := hs

include hκ hT htail hz hwd hD hC hs in
/-- Signed weights, input scales and unit products in Theorem 1(ii). -/
theorem individual_rates {Γ : ℝ} (hΓ : |Γ| = κ * T ^ 2) (j : J) :
    Tendsto (fun t => Real.sign Γ * w j t /
      (Real.sign Γ * (3 * |Γ| * t / (2 * (Fintype.card J : ℝ) ^ 2)) ^ ((1:ℝ)/3)))
        atTop (𝓝 1) ∧
    Tendsto (fun t => Real.sign Γ * z j t) atTop (𝓝 0) ∧
    Tendsto (fun t => Real.sign Γ * w j t * (Real.sign Γ * z j t))
      atTop (𝓝 (T / Fintype.card J)) :=
  Rates.individual_rates (dynamics hκ hT htail hz hwd hD hC hs) hΓ j

end Divergence.Tails
