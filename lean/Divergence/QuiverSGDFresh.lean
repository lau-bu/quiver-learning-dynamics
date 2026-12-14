import Divergence.SGD
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! A fresh draw with an arbitrary probability law is independent of
the past. Integrating the joint law gives the conditional expectation
of a vector-valued sample field evaluated at a predictable state. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory
noncomputable section
namespace Divergence.QuiverSGDFresh

variable {Ω S M D : Type*} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    [MeasurableSpace M] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure S} [IsProbabilityMeasure ν]

set_option maxHeartbeats 600000 in
/-- The sample gradient input is measurable on the product. Its norm
bound need only hold almost surely, simultaneously for all states. -/
theorem fresh (ℱ : Filtration ℕ mΩ) (n : ℕ) {x : Ω → M} {ξ : Ω → S}
    (hx : Measurable[ℱ n] x) (hξ : Measurable ξ)
    (law : μ.map ξ = ν) (ind : Indep (ℱ n) (MeasurableSpace.comap ξ mS) μ)
    {G : M → S → D} (hG : StronglyMeasurable (Function.uncurry G))
    {B : ℝ} (hb : ∀ᵐ u ∂ν, ∀ y, ‖G y u‖ ≤ B)
    {p : M → D} (hp : StronglyMeasurable p)
    (hmean : ∀ y, ∫ u, G y u ∂ν = p y) :
    (∀ᵐ ω ∂μ, ‖G (x ω) (ξ ω)‖ ≤ B) ∧
    μ[fun ω => G (x ω) (ξ ω) | ℱ n] =ᵐ[μ] fun ω => p (x ω) := by
  have hm := ℱ.le n
  have hm' : Measurable x := hx.mono hm le_rfl
  have bound : ∀ᵐ ω ∂μ, ‖G (x ω) (ξ ω)‖ ≤ B := by
    rw [← law] at hb
    filter_upwards [ae_of_ae_map hξ.aemeasurable hb] with ω hω using hω _
  refine ⟨bound,EventuallyEq.symm ?_⟩
  have hf : Integrable (fun ω => G (x ω) (ξ ω)) μ :=
    Integrable.of_bound (hG.comp_measurable (hm'.prodMk hξ)).aestronglyMeasurable B bound
  have hig : Integrable (fun ω => p (x ω)) μ := by
    refine Integrable.of_bound (hp.comp_measurable hm').aestronglyMeasurable B ?_
    refine Eventually.of_forall fun ω => ?_
    rw [← hmean]
    exact (norm_integral_le_integral_norm _).trans (by
      simpa using integral_mono_ae
        (Integrable.of_bound (hG.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          B (hb.mono fun u hu => hu (x ω))).norm (integrable_const B)
          (hb.mono fun u hu => hu (x ω)))
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun _ _ _ => hig.integrableOn) ?_ (hp.comp_measurable hx).aestronglyMeasurable
  intro s hs _
  have hs' := hm _ hs
  let Z := fun ω => (x ω, s.indicator (fun _ => (1:ℝ)) ω)
  have mz : Measurable[ℱ n] Z := hx.prodMk (measurable_const.indicator hs)
  have mz' : Measurable Z := mz.mono hm le_rfl
  have hZ : IndepFun Z ξ μ := indep_of_indep_of_le_left ind mz.comap_le
  have joint := hZ.map_prod_eq_prod_map_map mz'.aemeasurable hξ.aemeasurable
  rw [law] at joint
  let q := fun z : (M × ℝ) × S => z.1.2 • G z.1.1 z.2
  have mq : StronglyMeasurable q := measurable_fst.snd.stronglyMeasurable.smul
    (hG.comp_measurable (measurable_fst.fst.prodMk measurable_snd))
  have qω : q ∘ (fun ω => (Z ω,ξ ω)) = s.indicator (fun ω => G (x ω) (ξ ω)) := by
    funext ω
    by_cases hw : ω ∈ s <;> simp [q,Z,hw]
  have iq : Integrable q ((μ.map Z).prod ν) := by
    rw [← joint,integrable_map_measure mq.aestronglyMeasurable
      (mz'.prodMk hξ).aemeasurable,qω]
    exact hf.indicator hs'
  rw [← integral_indicator hs',← integral_indicator hs',← qω,Function.comp_def,← integral_map (μ := μ)
    (mz'.prodMk hξ).aemeasurable mq.aestronglyMeasurable,joint,integral_prod _ iq]
  simp only [q, integral_smul,hmean]
  have hmeanM : StronglyMeasurable (fun z : M × ℝ => z.2 • p z.1) :=
    measurable_snd.stronglyMeasurable.smul (hp.comp_measurable measurable_fst)
  rw [integral_map mz'.aemeasurable hmeanM.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hw : ω ∈ s <;> simp [Z,hw]

end Divergence.QuiverSGDFresh
