import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact one- and two-dimensional Cauchy integrals for Proposition 13.
The interval integrals are oriented and the formulas hold for all real
endpoints. Normalizing constants can be taken outside each integral. -/
open Real Set MeasureTheory
noncomputable section
namespace Divergence.ChanceRatio

def angle (s w : ℝ) : ℝ := arctan ((s*w)*(√(1+s*s+w*w))⁻¹)
def primitive (s w : ℝ) : ℝ := w / √(1+s*s+w*w) / (1+s*s)

private theorem denom (s w : ℝ) : 0 < 1+s*s+w*w := by nlinarith [sq_nonneg s,sq_nonneg w]

theorem angle_deriv (s w : ℝ) : HasDerivAt (fun x => angle x w) (primitive s w) s := by
  let D := 1+s*s+w*w
  have hd : 0 < D := denom s w
  have hx : 0 < 1+s*s := by nlinarith [sq_nonneg s]
  have hw : 0 < 1+w*w := by nlinarith [sq_nonneg w]
  have hs : 0 < √D := Real.sqrt_pos.mpr hd
  have hsq : (√D)^2 = D := Real.sq_sqrt hd.le
  have der : HasDerivAt (fun x : ℝ => √(1+x*x+w*w)) (s/√D) s := by
    have h := hasDerivAt_id' s
    convert! (((h.fun_mul h).const_add 1).add_const (w*w)).sqrt hd.ne' using 1
    change s / √D = (1 * s + s * 1)/(2*√D)
    ring
  have hne : 1+(s*w/√D)^2 = (1+s*s)*(1+w*w)/D := by
    rw [div_pow,hsq]
    field_simp
    unfold D
    ring
  have he := (((hasDerivAt_id' s).mul_const w).fun_div der hs.ne').arctan
  simp only [angle,← div_eq_mul_inv]
  convert! he using 1
  change w / √D / (1+s*s) = 1/(1+(s*w/√D)^2)*((1*w*√D-s*w*(s/√D))/(√D)^2)
  rw [hne,hsq]
  field_simp
  rw [hsq]
  unfold D
  ring

theorem density_deriv (s w : ℝ) :
    HasDerivAt (primitive s) ((1+s*s+w*w)^(-(3:ℝ)/2)) w := by
  let D := 1+s*s+w*w
  have hd : 0 < D := denom s w
  have hx : 0 < 1+s*s := by nlinarith [sq_nonneg s]
  have hs : 0 < √D := Real.sqrt_pos.mpr hd
  have hsq : (√D)^2 = D := Real.sq_sqrt hd.le
  have der : HasDerivAt (fun x : ℝ => √(1+s*s+x*x)) (w/√D) w := by
    have h := hasDerivAt_id' w
    convert! ((h.fun_mul h).const_add (1+s*s)).sqrt hd.ne' using 1
    change w / √D = (1 * w + w * 1)/(2*√D)
    ring
  have he := ((hasDerivAt_id' w).fun_div der hs.ne').div_const (1+s*s)
  convert! he using 1
  change D ^ (-(3:ℝ)/2) = (1*√D-w*(w/√D))/(√D)^2/(1+s*s)
  rw [show -(3:ℝ)/2 = -((1/2:ℝ)*↑(3:ℕ)) by norm_num,
    Real.rpow_neg hd.le,Real.rpow_mul_natCast hd.le,← Real.sqrt_eq_rpow]
  field_simp
  rw [hsq]
  unfold D
  ring

theorem inner_mass (s bot top : ℝ) :
    (∫ w in bot..top, (1+s*s+w*w)^(-(3:ℝ)/2)) =
    primitive s top - primitive s bot := by
  have h : Continuous (fun w : ℝ => (1+s*s+w*w)^(-(3:ℝ)/2)) :=
    (show Continuous (fun w : ℝ => 1+s*s+w*w) by fun_prop).rpow_const
      (fun w => Or.inl (denom s w).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => density_deriv s w)
    (h.intervalIntegrable _ _)

theorem rectangle (lo hi bot top : ℝ) :
    (∫ s in lo..hi, ∫ w in bot..top, (1+s*s+w*w)^(-(3:ℝ)/2)) =
    angle hi top + angle lo bot - angle hi bot - angle lo top := by
  have hc (w : ℝ) : Continuous (fun s => primitive s w) := by
    have h₁ : ∀ s : ℝ, 1+s*s ≠ 0 := by intro s; nlinarith [sq_nonneg s]
    unfold primitive
    exact (continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
      (fun s => (Real.sqrt_pos.mpr (denom s w)).ne')).div (by fun_prop) h₁
  have he (w : ℝ) := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := lo) (b := hi) (fun s _ => angle_deriv s w) ((hc w).intervalIntegrable _ _)
  simp_rw [inner_mass]
  rw [intervalIntegral.integral_sub ((hc top).intervalIntegrable _ _)
      ((hc bot).intervalIntegrable _ _), he, he]
  ring

theorem line (x y : ℝ) :
    (∫ z in x..y, (1+z*z)⁻¹) = arctan y - arctan x := by
  have h : Continuous (fun z : ℝ => (1+z*z)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun z => by nlinarith [sq_nonneg z])
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => by simpa only [sq] using hasDerivAt_arctan' z) (h.intervalIntegrable _ _)

end Divergence.ChanceRatio
