import Divergence.BoxBand
import Divergence.ChanceLaw

/-! Appendix E.3. Integrate the density on the original (a,w) rectangle
with z fixed. The zero branch handles a reversed w interval before the
four-corner formula for an oriented integral is applied. -/
open Real Set MeasureTheory
noncomputable section
namespace Divergence.BoxIntegral
open BoxGrid BoxSection

def kernel (s w : ℝ) := (1+s*s+w*w)^(-(3:ℝ)/2)
def mass (z x y : ℝ) :=
  ∫ p in BoxSection.rect x y, density z p ∂(volume.prod volume)

theorem integrable (z x y : ℝ) :
    IntegrableOn (density z) (BoxSection.rect x y) (volume.prod volume) := by
  have hz : 0 < 1 + z*z := by nlinarith [sq_nonneg z]
  have h : Continuous (fun p : ℝ × ℝ => (1 + (1+z*z)*p.1^2 + p.2^2)^((3:ℝ)/2)) :=
    (show Continuous (fun p : ℝ × ℝ => 1 + (1+z*z)*p.1^2 + p.2^2) by
      fun_prop).rpow_const (fun p => Or.inl (ne_of_gt (by positivity)))
  have hc : Continuous (density z) :=
    continuous_const.div (continuous_const.mul h) (fun p => by
      dsimp [radius]; exact ne_of_gt (by positivity))
  exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem substitute (z a w : ℝ) :
    density z (a,w) = kernel (a * radius z) w / (2 * π^2 * radius z) := by
  have hs : radius z ^ 2 = 1 + z*z := Real.sq_sqrt (by nlinarith [sq_nonneg z])
  have hz : 0 < 1 + z*z := by nlinarith [sq_nonneg z]
  have hd : 0 ≤ 1 + (1 + z*z)*a^2 + w^2 := by positivity
  unfold density kernel
  dsimp
  rw [show 1+a*radius z*(a*radius z)+w*w = 1+(1+z*z)*a^2+w^2 by
        rw [← hs]; ring, neg_div, Real.rpow_neg hd]
  ring

theorem four_corners (x y : ℝ) (ha : A x ≤ B x) :
    2 * π^2 * mass y x y =
      if U y ≤ V x then
        area (A x * radius y) (B x * radius y) (U y) (V x) * (1+y*y)⁻¹
      else 0 := by
  by_cases hw : U y ≤ V x
  · rw [if_pos hw]
    have hr := BoxBand.rad_pos y
    have hs : radius y ^ 2 = 1 + y*y := Real.sq_sqrt (by nlinarith [sq_nonneg y])
    unfold mass BoxSection.rect
    rw [setIntegral_prod _ (integrable y x y), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha]
    simp_rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hw,substitute,
      intervalIntegral.integral_div]
    rw [intervalIntegral.integral_comp_mul_right
      (fun s => ∫ w in U y..V x, kernel s w) hr.ne',smul_eq_mul]
    unfold kernel
    rw [ChanceRatio.rectangle,← hs]
    unfold area BoxAngle.angle ChanceRatio.angle
    field_simp
  · rw [if_neg hw,mass,BoxSection.rect,Icc_eq_empty_of_lt (lt_of_not_ge hw),prod_empty,
      setIntegral_empty,mul_zero]

theorem bounds {x z y : ℝ} (hx : 0 ≤ x) (hz : z ∈ Icc x y) :
    mass y x y ≤ mass z z z ∧ mass z z z ≤ mass x y x := by
  unfold mass
  have hi (r u v : ℝ) : Integrable ((BoxSection.rect u v).indicator (density r))
      (volume.prod volume) :=
    (integrable r u v).integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
  have hm (u v : ℝ) : MeasurableSet (BoxSection.rect u v) :=
    measurableSet_Icc.prod measurableSet_Icc
  rw [← integral_indicator (hm x y),← integral_indicator (hm z z),← integral_indicator (hm y x)]
  exact ⟨integral_mono (hi _ _ _) (hi _ _ _) (fun p => (weighted hx hz p).1),
    integral_mono (hi _ _ _) (hi _ _ _) (fun p => (weighted hx hz p).2)⟩

end Divergence.BoxIntegral
