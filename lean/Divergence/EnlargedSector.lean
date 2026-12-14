import Divergence.EnlargedMeasure

/-! The angle bound for independent equally scaled coordinates. Symmetry
under sign reversal and interchange suffices. No boundary-mass calculation
or density formula is needed. -/
open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Divergence.EnlargedSector
open EnlargedMeasure ChanceNormal

theorem quarter (s : ℝ) : (law s s).real {p | |p.2| < p.1} ≤ 1/4 := by
  let μ := law s s
  let A := {p : ℝ × ℝ | |p.2| < p.1}
  let neg := Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)
  let B := neg ⁻¹' A
  let C := A ∪ B
  let D := Prod.swap ⁻¹' C
  have hneg : Measurable neg := by unfold neg; fun_prop
  have ha : MeasurableSet A := (isOpen_lt continuous_snd.abs continuous_fst).measurableSet
  have hb : MeasurableSet B := hneg ha
  have hc : MeasurableSet C := ha.union hb
  have hd : MeasurableSet D := measurable_swap hc
  have hn : μ.map neg = μ := by
    unfold μ law neg
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    unfold normal
    rw [gaussianReal_map_neg,neg_zero]
  have hs : μ.map Prod.swap = μ := Measure.prod_swap
  have hB : μ.real B = μ.real A := by
    rw [measureReal_def,measureReal_def,← congrArg (fun ν : Measure (ℝ × ℝ) => ν A) hn,
      Measure.map_apply hneg ha]
  have hD : μ.real D = μ.real C := by
    rw [measureReal_def,measureReal_def,← congrArg (fun ν : Measure (ℝ × ℝ) => ν C) hs,
      Measure.map_apply measurable_swap hc]
  have d₁ : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    change |p.2| < p.1 at hp
    change |-p.2| < -p.1 at hq
    rw [abs_neg] at hq
    linarith [abs_nonneg p.2]
  have hsub (p : ℝ × ℝ) (hp : p ∈ C) : |p.2| < |p.1| := by
    rcases hp with hp|hp
    · exact lt_of_lt_of_le hp (le_abs_self _)
    · change |-p.2| < -p.1 at hp
      rw [abs_neg] at hp
      exact hp.trans_le (neg_le_abs _)
  have d₂ : Disjoint C D := Set.disjoint_left.mpr
    (fun p h₁ h₂ => (hsub p h₁).not_ge (hsub p.swap h₂).le)
  have h₁ : μ.real C = μ.real A + μ.real B := measureReal_union d₁ hb
  have h₂ : μ.real (C ∪ D) = μ.real C + μ.real D := measureReal_union d₂ hd
  have h₃ : μ.real (C ∪ D) ≤ 1 := (measureReal_mono (subset_univ _)).trans probReal_univ.le
  change μ.real A ≤ 1/4
  linarith

end Divergence.EnlargedSector
