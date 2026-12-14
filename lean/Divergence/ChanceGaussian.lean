import Divergence.ChanceGaussianRatio

/-! Derivation of the independent Cauchy laws for the actual signed
Gaussian ratios used to select the BoolQ chart. -/
open Real Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Divergence.ChanceGaussian
open ChanceGaussianMass ChanceGaussianRatio
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
local notation "K" => (ℝ × ℝ) × ℝ
local notation "ν" => Measure.prod (Measure.prod γ γ) γ

private def reflect₁ : K → K := Prod.map (Prod.map id Neg.neg) id
private def reflect₂ : K → K := Prod.map (Prod.map Neg.neg Neg.neg) id

private theorem symm : MeasurePreserving (Neg.neg : ℝ → ℝ) γ γ := by
  refine ⟨by fun_prop,?_⟩
  unfold γ
  simpa using gaussianReal_map_neg (μ := 0) (v := 1)

private theorem r₁ : MeasurePreserving reflect₁ ν ν :=
  ((MeasurePreserving.id γ).prod symm).prod (MeasurePreserving.id γ)

private theorem r₂ : MeasurePreserving reflect₂ ν ν :=
  (symm.prod symm).prod (MeasurePreserving.id γ)

variable {G : Ω → ℝ × ℝ} {H : Ω → K}

/-- Reflect the first numerator of H according to the sign of the second
coordinate of G. The convention at a zero denominator is irrelevant. -/
def signed (G : Ω → ℝ × ℝ) (H : Ω → K) (ω : Ω) : K :=
  (((if 0 ≤ (G ω).2 then (H ω).1.1 else -(H ω).1.1),-(H ω).1.2),(H ω).2)

private theorem factor (hG : MeasurePreserving G μ (γ.prod γ))
    (hH : MeasurePreserving H μ ν) (hI : IndepFun G H μ)
    {A : Set (ℝ × ℝ)} {B : Set K} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    μ ((G ⁻¹' A) ∩ (signed G H ⁻¹' B)) = μ (G ⁻¹' A) * (ν B) := by
  let P := {p : ℝ × ℝ | 0 ≤ p.2}
  have hp : MeasurableSet P := measurableSet_le measurable_const measurable_snd
  have e : (G ⁻¹' A) ∩ (signed G H ⁻¹' B) =
      ((G ⁻¹' (A ∩ P)) ∩ (H ⁻¹' (reflect₁ ⁻¹' B))) ∪
      ((G ⁻¹' (A ∩ Pᶜ)) ∩ (H ⁻¹' (reflect₂ ⁻¹' B))) := by
    ext ω
    by_cases h : 0 ≤ (G ω).2 <;> simp [signed,h,reflect₁,reflect₂,P,Prod.map]
  have disj : Disjoint (G ⁻¹' (A ∩ P)) (G ⁻¹' (A ∩ Pᶜ)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have he : (G ⁻¹' (A ∩ P)) ∪ (G ⁻¹' (A ∩ Pᶜ)) = G ⁻¹' A := by
    rw [←preimage_union,←inter_union_distrib_left,union_compl_self,inter_univ]
  have h₁ := r₁.measurable hb
  have h₂ := r₂.measurable hb
  rw [e,measure_union (disj.mono inter_subset_left inter_subset_left)
      ((hG.measurable (ha.inter hp.compl)).inter (hH.measurable h₂)),
    hI.measure_inter_preimage_eq_mul _ _ (ha.inter hp) h₁,
    hI.measure_inter_preimage_eq_mul _ _ (ha.inter hp.compl) h₂,
    hH.measure_preimage h₁.nullMeasurableSet,hH.measure_preimage h₂.nullMeasurableSet,
    r₁.measure_preimage hb.nullMeasurableSet,r₂.measure_preimage hb.nullMeasurableSet,
    ← add_mul,← measure_union disj (hG.measurable (ha.inter hp.compl)),he]

/-- Independent standard Gaussian vectors give the two independent densities
used for the rectangle integration, including the chart-dependent sign. -/
theorem ratios [IsProbabilityMeasure μ] (hG : MeasurePreserving G μ (γ.prod γ))
    (hH : MeasurePreserving H μ ν) (hI : IndepFun G H μ) :
    ChanceLaw.Ratios μ (fun ω => (G ω).1 / (G ω).2)
      (fun ω => (if 0 ≤ (G ω).2 then (H ω).1.1 else -(H ω).1.1) / (H ω).2)
      (fun ω => -(H ω).1.2 / (H ω).2) := by
  have hg := hG.measurable
  have hh := hH.measurable
  have hs : Measurable (signed G H) := by
    have hx : Measurable (fun ω => if 0 ≤ (G ω).2 then (H ω).1.1 else -(H ω).1.1) :=
      Measurable.ite (measurableSet_le measurable_const hg.snd) hh.fst.fst hh.fst.fst.neg
    exact (hx.prodMk hh.fst.snd.neg).prodMk hh.snd
  have eq {B : Set K} (hb : MeasurableSet B) : μ (signed G H ⁻¹' B) = ν B := by
    simpa using factor hG hH hI MeasurableSet.univ hb
  have h : IndepFun G (signed G H) μ := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A B ha hb
    rw [factor hG hH hI ha hb,eq hb]
  have h2 := second_meas.comp hs
  refine ⟨first_meas.comp hg,h2.fst,h2.snd,h.comp first_meas second_meas,?_,?_⟩
  · intro A ha
    change μ.real (G ⁻¹' (first ⁻¹' A)) = _
    rw [measureReal_def,hG.measure_preimage (first_meas ha).nullMeasurableSet]
    exact univariate ha
  · intro A ha
    change μ.real (signed G H ⁻¹' (second ⁻¹' A)) = _
    rw [measureReal_def,eq (second_meas ha)]
    exact bivariate ha

end Divergence.ChanceGaussian
