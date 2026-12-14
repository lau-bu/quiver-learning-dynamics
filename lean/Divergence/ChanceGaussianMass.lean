import Divergence.ChanceLaw
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open Real Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

noncomputable section
namespace Divergence.ChanceGaussianMass

/-- A scalar standard normal. -/
def γ := gaussianReal 0 1
instance : IsProbabilityMeasure γ := by unfold γ; infer_instance

/-- Conditional density for one numerator given denominator t. -/
def pdf (t u : ℝ) := |t| / √(2*π) * exp (-(u*t)^2/2)

theorem pdf_pos (t u : ℝ) : 0 ≤ pdf t u := by
  unfold pdf
  positivity

theorem pdf_cont : Continuous (fun q : ℝ × ℝ => pdf q.1 q.2) := by
  unfold pdf
  fun_prop

private theorem m₁ {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ, |t| * exp (-b*t^2)) = b⁻¹ := by
  have he := integral_comp_abs (f := fun t => t * exp (-b*t^2))
  simp only [sq_abs] at he
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (by norm_num) (by norm_num) hb
  simp only [rpow_two,rpow_one,show -(1+1:ℝ)/2 = -1 by norm_num,
    show (1+1:ℝ)/2 = 1 by norm_num,Gamma_one,rpow_neg_one] at h
  rw [he,h]
  ring

private theorem m₂ {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ, t^2 * exp (-b*t^2)) = √π / (2*(√b)^3) := by
  have he := integral_comp_abs (f := fun t => t^2 * exp (-b*t^2))
  simp only [sq_abs] at he
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (by norm_num) (by norm_num) hb
  simp only [rpow_two,show -(2+1:ℝ)/2 = -((1/2:ℝ)*↑(3:ℕ)) by norm_num,
    show (2+1:ℝ)/2 = 1/2+1 by norm_num,Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),
    Gamma_one_half_eq,rpow_neg hb.le,rpow_mul_natCast hb.le,← Real.sqrt_eq_rpow] at h
  rw [he,h]
  ring

private theorem uni_mass (u : ℝ) :
    (∫ t, pdf t u ∂γ) = (1+u*u)⁻¹ / π := by
  let b := (1+u*u)/2
  have hb : 0 < b := by unfold b; nlinarith [sq_nonneg u]
  unfold γ
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (t : ℝ) : gaussianPDFReal 0 1 t • pdf t u =
      (1/(2*π)) * (|t| * exp (-b*t^2)) := by
    simp only [gaussianPDFReal,pdf,smul_eq_mul,NNReal.coe_one,mul_one,sub_zero]
    rw [show -b*t^2 = -t^2/2 + -(u*t)^2/2 by unfold b; ring, Real.exp_add]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  simp_rw [he]
  rw [integral_const_mul,m₁ hb]
  unfold b
  have hp : 0 < 1+u*u := by nlinarith [sq_nonneg u]
  field_simp

private theorem bi_mass (u v : ℝ) :
    (∫ t, pdf t u * pdf t v ∂γ) = (1+u*u+v*v)^(-(3:ℝ)/2) / (2*π) := by
  let D := 1+u*u+v*v
  have hd : 0 < D := by unfold D; nlinarith [sq_nonneg u,sq_nonneg v]
  have hb : 0 < D/2 := by positivity
  unfold γ
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (t : ℝ) : gaussianPDFReal 0 1 t • (pdf t u * pdf t v) =
      ((√(2*π))^3)⁻¹ * (t^2 * exp (-(D/2)*t^2)) := by
    simp only [gaussianPDFReal,pdf,smul_eq_mul,NNReal.coe_one,mul_one,sub_zero]
    rw [show -(D/2)*t^2 = -t^2/2 + (-(u*t)^2/2 + -(v*t)^2/2) by unfold D; ring,
      Real.exp_add,Real.exp_add]
    field_simp
    rw [sq_abs]
  simp_rw [he]
  rw [integral_const_mul,m₂ hb]
  change ((√(2*π))^3)⁻¹ * (√π / (2 * (√(D/2))^3)) = D^(-(3:ℝ)/2) / (2*π)
  rw [show -(3:ℝ)/2 = -((1/2:ℝ)*↑(3:ℕ)) by norm_num,rpow_neg hd.le,
    rpow_mul_natCast hd.le,← Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num),
    Real.sqrt_div hd.le]
  field_simp
  rw [Real.sq_sqrt pi_pos.le]

theorem marginal_one (u : ℝ) :
    (∫⁻ t, ENNReal.ofReal (pdf t u) ∂γ) = ENNReal.ofReal ((1+u*u)⁻¹ / π) := by
  have hi : Integrable (fun t => pdf t u) γ := by
    by_contra h
    have hz := uni_mass u
    rw [integral_undef h] at hz
    have hp : 0 < 1+u*u := by nlinarith [sq_nonneg u]
    exact (by positivity : 0 < (1+u*u)⁻¹ / π).ne hz
  rw [← uni_mass u,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun t => pdf_pos t u))]

theorem marginal_two (u v : ℝ) :
    (∫⁻ t, ENNReal.ofReal (pdf t u) * ENNReal.ofReal (pdf t v) ∂γ) =
      ENNReal.ofReal ((1+u*u+v*v)^(-(3:ℝ)/2) / (2*π)) := by
  have hi : Integrable (fun t => pdf t u * pdf t v) γ := by
    by_contra h
    have hz := bi_mass u v
    rw [integral_undef h] at hz
    have hp : 0 < 1+u*u+v*v := by nlinarith [sq_nonneg u,sq_nonneg v]
    exact (by positivity : 0 < (1+u*u+v*v)^(-(3:ℝ)/2) / (2*π)).ne hz
  rw [← bi_mass u v,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (fun t => mul_nonneg (pdf_pos t u) (pdf_pos t v)))]
  simp_rw [ENNReal.ofReal_mul (pdf_pos _ _)]

end Divergence.ChanceGaussianMass
