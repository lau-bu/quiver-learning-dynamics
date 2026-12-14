import Divergence.BoxProbability
import Divergence.BoxSection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Appendix E.3. Condition on the first ratio Z. The exact section in
(S,W) coordinates is obtained from (a,w) by multiplying each endpoint
in a by the positive radius. The tail contributes only on W = 1. -/
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace Divergence.BoxFubini
open BoxGrid

/-- Density in z multiplied by the conditional mass of the section.
Reversed endpoints give an empty interval, with integral zero. -/
def mass (z : ℝ) : ℝ := (1+z*z)⁻¹ / π *
    (∫ y in Icc (A z * radius z) (B z * radius z) ×ˢ Icc (U z) (V z),
      (1+y.1*y.1+y.2*y.2)^(-(3:ℝ)/2)/(2*π) ∂(volume.prod volume))

private def fiber (z : ℝ) := Icc (A z * radius z) (B z * radius z) ×ˢ Icc (U z) (V z)

private def region : Set (ℝ × ℝ × ℝ) :=
  {x | x.1 ∈ Icc (0.09:ℝ) 0.70 ∧ x.2 ∈ fiber x.1}

private theorem measurable_region : MeasurableSet region := by
  unfold region fiber
  simp only [mem_prod,mem_Icc,ofPred_and]
  unfold A B U V radius
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le <;> fun_prop

private theorem fiber_iff (z s w : ℝ) :
    (s,w) ∈ fiber z ↔ (s/radius z,w) ∈ BoxSection.rect z z := by
  simp only [fiber,BoxSection.rect,mem_prod,mem_Icc,
    le_div_iff₀ (BoxBand.rad_pos z),div_le_iff₀ (BoxBand.rad_pos z)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z S W : Ω → ℝ}

private theorem selected_eq (law : ChanceLaw.Ratios μ Z S W) :
    μ.real (BoxProbability.selected Z S W) =
      μ.real ((fun ω => (Z ω,S ω,W ω)) ⁻¹' region) := by
  apply le_antisymm
  · have sub : BoxProbability.selected Z S W ⊆
        ((fun ω => (Z ω,S ω,W ω)) ⁻¹' region) ∪ {ω | W ω = 1} := by
      intro ω h
      obtain ⟨hz,ha,hw,hb|ht⟩ := h
      · have hI : Z ω ∈ Icc (0.09:ℝ) 0.70 := ⟨hb.1,hb.2.1⟩
        exact Or.inl ⟨hI,(fiber_iff _ _ _).mpr
          ((BoxSection.slice hI).mpr ⟨hz,ha,hw,hb⟩)⟩
      · exact Or.inr (le_antisymm (abs_le.mp hw).2 ht.2.2)
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    simp only [measureReal_def,ChanceLaw.w_one law,ENNReal.toReal_zero,add_zero,le_refl]
  · refine measureReal_mono ?_
    intro ω h
    obtain ⟨hz,ha,hw,hb⟩ := (BoxSection.slice h.1).mp ((fiber_iff _ _ _).mp h.2)
    exact ⟨hz,ha,hw,Or.inl hb⟩

private def density (z : ℝ) := (1+z*z)⁻¹ / π

private theorem density_nonneg (z : ℝ) : 0 ≤ density z := by
  have : 0 < 1+z*z := by nlinarith [sq_nonneg z]
  unfold density
  positivity

private theorem first_law (law : ChanceLaw.Ratios μ Z S W) :
    μ.map Z = volume.withDensity (fun z => ENNReal.ofReal (density z)) := by
  have hi : Integrable density volume := by
    by_contra h
    unfold density at h
    have e := law.one univ MeasurableSet.univ
    rw [preimage_univ,Measure.restrict_univ,integral_undef h] at e
    exact measureReal_univ_ne_zero e
  ext T hT
  rw [Measure.map_apply law.z_meas hT,withDensity_apply _ hT,
    ← ofReal_measureReal (measure_ne_top μ _),law.one T hT]
  exact ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ density_nonneg)

/-- Fubini's theorem applied to the independent ratio laws, with the
chart selection event restricted to the exact integration interval. -/
theorem paper_mass (law : ChanceLaw.Ratios μ Z S W) :
    μ.real (BoxProbability.selected Z S W) = ∫ z in Icc (0.09:ℝ) 0.70, mass z := by
  let Y := fun ω => (S ω,W ω)
  have my : Measurable Y := law.s_meas.prodMk law.w_meas
  have prod := law.indep.map_prod_eq_prod_map_map law.z_meas.aemeasurable my.aemeasurable
  have hz : Measurable (fun z => ENNReal.ofReal (density z)) := by
    unfold density
    fun_prop
  have he : ((μ.map Z).prod (μ.map Y)).real region =
      ∫ z, (μ.map Y).real (Prod.mk z ⁻¹' region) ∂(μ.map Z) := by
    rw [measureReal_def,Measure.prod_apply measurable_region]
    exact (integral_toReal (measurable_measure_prodMk_left measurable_region).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)).symm
  rw [selected_eq law,← map_measureReal_apply (law.z_meas.prodMk my) measurable_region,
    prod,he,first_law law,integral_withDensity_eq_integral_toReal_smul hz
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [ENNReal.toReal_ofReal (density_nonneg z),smul_eq_mul]
  by_cases h : z ∈ Icc (0.09:ℝ) 0.70
  · have ep : Prod.mk z ⁻¹' region = fiber z := by
      ext y
      exact ⟨fun hy => hy.2,fun hy => ⟨h,hy⟩⟩
    have hf : MeasurableSet (fiber z) := measurableSet_Icc.prod measurableSet_Icc
    rw [indicator_of_mem h,ep,map_measureReal_apply my hf]
    exact congrArg (fun a => density z * a) (law.two _ hf)
  · have ep : Prod.mk z ⁻¹' region = ∅ := by
      exact eq_empty_of_forall_notMem fun _ hy => h hy.1
    rw [indicator_of_notMem h,ep,measureReal_empty,mul_zero]

end Divergence.BoxFubini
