import Divergence.BoxSummation
import Divergence.BoxFubini
import Divergence.BoxBoundary
import Divergence.BoxDraw

/-! Proposition 13 using the exact partition in Appendix E.3.
This proof needs no numerical estimates from the shorter partition. -/
open Real Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Divergence.BoxPaper
open BoxGrid BoxSummation BoxBoundary BoxProbability ChanceGaussianMass

theorem section_mass {z : ℝ} (hz : 0.09 ≤ z) :
    profile z = 2 * π^2 * BoxFubini.mass z := by
  rw [profile_eq hz,BoxIntegral.four_corners z z (a_bounds hz)]
  unfold BoxFubini.mass
  by_cases hw : U z ≤ V z
  · rw [if_pos hw]
    let f := fun p : ℝ × ℝ => (1+p.1*p.1+p.2*p.2)^(-(3:ℝ)/2)
    have hc : Continuous f :=
      (show Continuous (fun p : ℝ × ℝ => 1+p.1*p.1+p.2*p.2) by fun_prop).rpow_const
        (fun p => Or.inl (by nlinarith [sq_nonneg p.1,sq_nonneg p.2]))
    have hi : IntegrableOn f
        (Icc (A z * radius z) (B z * radius z) ×ˢ Icc (U z) (V z)) (volume.prod volume) :=
      hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have ha := mul_le_mul_of_nonneg_right (a_bounds hz) (BoxBand.rad_pos z).le
    rw [integral_div,setIntegral_prod f hi,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha]
    simp_rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hw]
    unfold f
    rw [ChanceRatio.rectangle]
    unfold area BoxAngle.angle ChanceRatio.angle
    field_simp
  · rw [if_neg hw,Icc_eq_empty_of_lt (lt_of_not_ge hw),prod_empty,
      setIntegral_empty,mul_zero,mul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z S W : Ω → ℝ}

theorem total (law : ChanceLaw.Ratios μ Z S W) :
    partialMass 4096 = 2 * π^2 / (0.61 / 4096) * μ.real (selected Z S W) := by
  rw [BoxFubini.paper_mass law,partialMass,BoxSection.partition.1,BoxSection.partition.2.1,
      intervalIntegral.integral_of_le (by norm_num : (0.09:ℝ) ≤ 0.70),← integral_Icc_eq_integral_Ioc]
  have he : ∫ z in Icc (0.09:ℝ) 0.70, profile z =
      ∫ z in Icc (0.09:ℝ) 0.70, 2*π^2 * BoxFubini.mass z :=
    setIntegral_congr_fun measurableSet_Icc (fun _ h => section_mass h.1)
  rw [he,integral_const_mul]
  ring

theorem enclosure (law : ChanceLaw.Ratios μ Z S W) (ok : BoxPaperGrid.passed = true) :
    0.00034887 < μ.real (selected Z S W) ∧ μ.real (selected Z S W) < 0.00034941 := by
  apply BoxPaperGrid.convert_bounds measureReal_nonneg ok
  rw [← total law]
  exact fit 4096 le_rfl

theorem strict_enclosure (law : ChanceLaw.Ratios μ Z S W) (ok : BoxPaperGrid.passed = true) :
    0.00034887 < μ.real (strict Z S W) ∧ μ.real (strict Z S W) < 0.00034941 := by
  rw [← selected_eq_strict law]
  exact enclosure law ok

theorem gaussian {G : Ω → ℝ × ℝ} {H : Ω → (ℝ × ℝ) × ℝ}
    (hG : MeasurePreserving G μ (γ.prod γ)) (hH : MeasurePreserving H μ ((γ.prod γ).prod γ))
    (hI : IndepFun G H μ) (ok : BoxPaperGrid.passed = true) :
    0.00034887 < μ.real {ω | BoxDraw.event (G ω) (H ω)} ∧
    μ.real {ω | BoxDraw.event (G ω) (H ω)} < 0.00034941 := by
  simp_rw [BoxDraw.selected_iff]
  exact enclosure (ChanceGaussian.ratios hG hH hI) ok

end Divergence.BoxPaper
