import Divergence.BoxProbability

/-! Appendix E.3. The calculation uses weak comparisons for the
denominators. Removing the ties leaves the same probability, and
the tail T cannot meet the open chart-selection region. -/

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Divergence.BoxBoundary
open BoxGrid BoxBand BoxProbability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z S W : Ω → ℝ}

/-- Every vertical line has zero probability under the law of (S,W). -/
theorem s_const (law : ChanceLaw.Ratios μ Z S W) (c : ℝ) :
    μ {ω | S ω = c} = 0 := by
  let A := fun n : ℕ => (fun ω => (S ω,W ω)) ⁻¹' (Icc c c ×ˢ Icc (-(n:ℝ)) n)
  have zero (n : ℕ) : μ (A n) = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top μ _)]
    have he := ChanceLaw.bi law (le_refl c)
      (show -(n:ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
    unfold A
    rw [he]
    ring
  refine measure_mono_null ?_ (measure_iUnion_null zero)
  intro ω hs
  obtain ⟨n, hn⟩ := exists_nat_ge |W ω|
  change S ω = c at hs
  exact mem_iUnion.mpr ⟨n, ⟨hs.symm.le, hs.le⟩, abs_le.mp hn⟩

/-- Independence of Z from (S,W) allows the vertical line to vary with Z.
In particular the moving boundary S = √(1+Z²) has probability zero. -/
theorem s_graph (law : ChanceLaw.Ratios μ Z S W) {f : ℝ → ℝ} (hf : Measurable f) :
    μ {ω | S ω = f (Z ω)} = 0 := by
  let A := {p : ℝ × ℝ × ℝ | p.2.1 = f p.1}
  have ha : MeasurableSet A :=
    measurableSet_eq_fun measurable_snd.fst (hf.comp measurable_fst)
  have hp : Measurable (fun ω => (S ω, W ω)) := law.s_meas.prodMk law.w_meas
  have he := law.indep.map_prod_eq_prod_map_map law.z_meas.aemeasurable hp.aemeasurable
  change μ ((fun ω => (Z ω, S ω, W ω)) ⁻¹' A) = 0
  rw [← Measure.map_apply (law.z_meas.prodMk hp) ha, he]
  apply Measure.measure_prod_null_of_ae_null ha
  refine Filter.Eventually.of_forall fun z => ?_
  change (μ.map (fun ω => (S ω, W ω))) (Prod.mk z ⁻¹' A) = 0
  have hsection : MeasurableSet (Prod.mk z ⁻¹' A) := ha.preimage (by fun_prop)
  rw [Measure.map_apply hp hsection]
  exact s_const law (f z)

/-- The event in the integral in Appendix E.3, with a = S/√(1+Z²). -/
def strict (Z S W : Ω → ℝ) : Set Ω :=
  {ω | |Z ω| < 1 ∧ |S ω / radius (Z ω)| < 1 ∧ |W ω| < 1 ∧
    BoolQ.box (Z ω) (S ω / radius (Z ω)) (W ω)}

/-- On B all three coordinates are positive and z is strictly below 1.
On T the bound |w| ≤ 1 forces w = 1. These leave just two possible ties. -/
theorem hit_iff {z s w : ℝ} (hs : s ≠ radius z) (hw : w ≠ 1) :
    hit z s w ↔ |z| < 1 ∧ |s / radius z| < 1 ∧ |w| < 1 ∧
      BoolQ.box z (s / radius z) w := by
  constructor
  · rintro ⟨_,ha,hb,h|h⟩
    · have hne : s / radius z ≠ 1 := fun he =>
        hs ((div_eq_one_iff_eq (rad_pos z).ne').mp he)
      refine ⟨abs_lt.mpr ⟨?_,?_⟩, abs_lt.mpr ⟨?_,lt_of_le_of_ne (abs_le.mp ha).2 hne⟩,
        abs_lt.mpr ⟨?_,lt_of_le_of_ne (abs_le.mp hb).2 hw⟩, h⟩ <;>
        linarith [h.1,h.2.1,h.2.2.1,h.2.2.2.2.1]
    · exact False.elim (hw (le_antisymm (abs_le.mp hb).2 h.2.2))
  · rintro ⟨hz,ha,hb,h⟩
    exact ⟨hz.le,ha.le,hb.le,Or.inl h⟩

/-- The interval calculation for the weak inequalities computes the
probability of choosing the chart strictly and landing in B alone. -/
theorem selected_eq_strict (law : ChanceLaw.Ratios μ Z S W) :
    μ.real (selected Z S W) = μ.real (strict Z S W) := by
  have hs : ∀ᵐ ω ∂μ, S ω ≠ radius (Z ω) := by
    rw [ae_iff]
    simpa only [not_not] using s_graph law (f := radius) (by unfold radius; fun_prop)
  have hw : ∀ᵐ ω ∂μ, W ω ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not] using ChanceLaw.w_one law
  apply measureReal_congr
  filter_upwards [hs, hw] with ω h₁ h₂
  exact propext (hit_iff h₁ h₂)

theorem strict_bounds (law : ChanceLaw.Ratios μ Z S W) (ok : BoxGrid.passed = true) :
    0.00034887 < μ.real (strict Z S W) ∧ μ.real (strict Z S W) < 0.00034941 := by
  rw [← selected_eq_strict law]
  exact enclosure law ok

end Divergence.BoxBoundary
