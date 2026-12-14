import Divergence.EnlargedMeasure

/-! Quantitative lower bound from Fubini for independent Gaussian units.
The affine law may be any probability law with continuous positive density. -/
open Set MeasureTheory
noncomputable section
namespace Divergence.EnlargedLower
open EnlargedRectangle EnlargedBall EnlargedNormal EnlargedMeasure EnlargedStarts
open EnlargedRegion Coordinates ChanceNormal
variable {κ ι : Type} [Fintype κ] [Fintype ι]
local notation "U" => EuclideanSpace ℝ κ

theorem lower (X : U →L[ℝ] EuclideanSpace ℝ ι) (β : U) (y r : ι → ℝ)
    {σ : ℝ → ℝ} {ε d δ B : ℝ} (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    (he : ε ^ 2 = 1) (hr : ∀ i, r i = deriv σ 0 * X β i - y i)
    (hβ : β ≠ 0) (hd : 0 < d) (hδ : 0 < δ) (hB : 0 < B)
    {μ : Measure U} [IsProbabilityMeasure μ] (hμ : positiveDensity μ) :
    ∃ q > 0, ∃ p > 0, ∀ {J : Type} [Fintype J] [Nonempty J] {s t : ℝ},
      0 < s → 0 < t → scale J/s ≤ B → scale J/t ≤ B →
      let W := V (model J X β y r ε σ) d δ
      IsOpen W → p * scale J ^ (Module.finrank ℝ U) *
        (q * (scale J/s) * (scale J/t)) ^ Fintype.card J ≤ prob W μ s t := by
  obtain ⟨a,ha,hinc⟩ := inclusion X β y r hσ h0 he hr hβ hd hδ
  have hb := norm_pos_iff.mpr hβ
  let l := 3*‖β‖/4/a
  let h := 4*‖β‖/5/a
  have hh : l < h := div_lt_div_of_pos_right (by linarith) ha
  obtain ⟨q₁,hq₁,h₁⟩ := interval (by unfold l; positivity) hh hB
  obtain ⟨q₂,hq₂,h₂⟩ := interval ha (by linarith : a < 21*a/20) hB
  obtain ⟨p,hp,haff⟩ := affine_mass hμ ha
  refine ⟨q₁*q₂,by positivity,p,hp,?_⟩
  intro J _ _ s t hs ht hsB htB W hop
  obtain ⟨hsc,hsc1,_⟩ := sizes J
  let D := Ioo (scale J*l) (scale J*h) ×ˢ Ioo (scale J*a) (scale J*(21*a/20))
  have hm : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
  have hd' : q₁*q₂*(scale J/s)*(scale J/t) ≤ (law s t).real D := by
    have hpos : 0 ≤ q₂*(scale J/t) := by positivity
    have hl := mul_le_mul (h₁ hs hsc hsB) (h₂ ht hsc htB) hpos measureReal_nonneg
    unfold law D
    rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
    rw [show q₁*q₂*(scale J/s)*(scale J/t) = q₁*(scale J/s)*(q₂*(scale J/t)) by ring]
    exact hl
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' (Fintype.card J))
    (by positivity : 0 ≤ p * scale J ^ (Module.finrank ℝ U))).trans ?_
  apply conditional hm (by positivity) hop
  intro z hz
  let w := fun j => (z j).1 / scale J
  let v := fun j => (z j).2 / scale J
  have hbox : box ‖β‖ a w v := by
    intro j
    exact ⟨⟨(lt_div_iff₀' hsc).mpr (hz j).1.1,(div_lt_iff₀' hsc).mpr (hz j).1.2⟩,
      ⟨(lt_div_iff₀' hsc).mpr (hz j).2.1,(div_lt_iff₀' hsc).mpr (hz j).2.2⟩⟩
  obtain ⟨hcenter,hsub⟩ := hinc w v hbox
  refine (haff _ hcenter _ hsc hsc1).trans (measureReal_mono ?_)
  intro u hu
  rw [Metric.mem_ball,dist_eq_norm] at hu
  have hh := hsub u hu
  simp only [w,v,mul_div_cancel₀ _ hsc.ne'] at hh
  exact hh

end Divergence.EnlargedLower
