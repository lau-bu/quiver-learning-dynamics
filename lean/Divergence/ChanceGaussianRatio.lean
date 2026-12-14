import Divergence.ChanceGaussianMass

/-! The Cauchy density identities are derived from the product Gaussian
measures, by conditioning on the last (denominator) coordinate and
integrating over that coordinate. -/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace Divergence.ChanceGaussianRatio
open ChanceGaussianMass

def first (p : ℝ × ℝ) := p.1 / p.2
def second (p : (ℝ × ℝ) × ℝ) := (p.1.1 / p.2,p.1.2 / p.2)

theorem first_meas : Measurable first := by unfold first; fun_prop
theorem second_meas : Measurable second := by unfold second; fun_prop

private theorem scaled {t : ℝ} (ht : t ≠ 0) :
    γ.map (fun x => x/t) = volume.withDensity (fun u => ENNReal.ofReal (pdf t u)) := by
  unfold γ
  have hv : (NNReal.mk (t^2) (sq_nonneg _)) ≠ 0 := by
    intro h
    have e := congrArg NNReal.toReal h
    change t^2 = (0:ℝ) at e
    exact pow_ne_zero 2 ht e
  rw [gaussianReal_map_div_const,zero_div,gaussianReal_of_var_ne_zero _
    (div_ne_zero one_ne_zero hv)]
  congr 1
  funext u
  rw [gaussianPDF_def]
  apply congrArg ENNReal.ofReal
  simp only [gaussianPDFReal,NNReal.coe_div,NNReal.coe_one,NNReal.coe_mk,sub_zero,ChanceGaussianMass.pdf]
  rw [show 2*π*(1/t^2) = 2*π/t^2 by ring, Real.sqrt_div (by positivity),Real.sqrt_sq_eq_abs,
    inv_div]
  congr 2
  field_simp

private theorem nonzero : ∀ᵐ t ∂γ, t ≠ 0 := by
  let _ : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  rw [ae_iff]
  simp

theorem univariate {A : Set ℝ} (hA : MeasurableSet A) :
    (γ.prod γ).real (first ⁻¹' A) = ∫ x in A, (1+x*x)⁻¹ / π := by
  have eq : (γ.prod γ) (first ⁻¹' A) =
      ∫⁻ t, ∫⁻ u in A, ENNReal.ofReal (pdf t u) ∂volume ∂γ := by
    rw [Measure.prod_apply_symm (first_meas hA)]
    apply lintegral_congr_ae
    filter_upwards [nonzero] with t ht
    change γ ((fun x => x/t) ⁻¹' A) = _
    rw [← Measure.map_apply (by fun_prop) hA,scaled ht,withDensity_apply _ hA]
  have swap := lintegral_lintegral_swap (μ := γ) (ν := volume.restrict A)
    (f := fun t u => ENNReal.ofReal (pdf t u)) pdf_cont.measurable.ennreal_ofReal.aemeasurable
  rw [measureReal_def,eq,swap]
  simp_rw [marginal_one]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by
    have : 0 < 1+x*x := by nlinarith [sq_nonneg x]
    change 0 ≤ (1+x*x)⁻¹/π
    positivity) (by fun_prop)).symm

theorem bivariate {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    ((γ.prod γ).prod γ).real (second ⁻¹' A) =
      ∫ y in A, (1+y.1*y.1+y.2*y.2)^(-(3:ℝ)/2)/(2*π) ∂(volume.prod volume) := by
  let q := fun t : ℝ => fun y : ℝ × ℝ =>
    ENNReal.ofReal (pdf t y.1) * ENNReal.ofReal (pdf t y.2)
  have eq : ((γ.prod γ).prod γ) (second ⁻¹' A) =
      ∫⁻ t, ∫⁻ y in A, q t y ∂(volume.prod volume) ∂γ := by
    rw [Measure.prod_apply_symm (second_meas hA)]
    apply lintegral_congr_ae
    filter_upwards [nonzero] with t ht
    let f := fun x : ℝ => x/t
    have hf : Measurable f := by unfold f; fun_prop
    have hpdf : Measurable (fun u => ENNReal.ofReal (pdf t u)) :=
      (pdf_cont.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
    change (γ.prod γ) (Prod.map f f ⁻¹' A) = _
    rw [← Measure.map_apply (hf.prodMap hf) hA,← Measure.map_prod_map _ _ hf hf,
      show γ.map f = _ from scaled ht,prod_withDensity hpdf hpdf,withDensity_apply _ hA]
  have hm : Measurable (Function.uncurry q) := by
    exact ((pdf_cont.comp (continuous_fst.prodMk continuous_snd.fst)).measurable.ennreal_ofReal).mul
      ((pdf_cont.comp (continuous_fst.prodMk continuous_snd.snd)).measurable.ennreal_ofReal)
  have swap := lintegral_lintegral_swap (μ := γ) (ν := (volume.prod volume).restrict A)
    (f := q) hm.aemeasurable
  rw [measureReal_def,eq,swap]
  simp only [q,marginal_two]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by
    have : 0 < 1+y.1*y.1+y.2*y.2 := by nlinarith [sq_nonneg y.1,sq_nonneg y.2]
    change 0 ≤ (1+y.1*y.1+y.2*y.2)^(-(3:ℝ)/2)/(2*π)
    positivity) (by
      have hc : Continuous (fun y : ℝ × ℝ => (1+y.1*y.1+y.2*y.2)^(-(3:ℝ)/2)) :=
        (show Continuous (fun y : ℝ × ℝ => 1+y.1*y.1+y.2*y.2) by fun_prop).rpow_const
          (fun y => Or.inl (by nlinarith [sq_nonneg y.1,sq_nonneg y.2]))
      exact (hc.div_const _).aestronglyMeasurable)).symm

end Divergence.ChanceGaussianRatio
