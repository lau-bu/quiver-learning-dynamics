import Divergence.Drift
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Adaptive confidence from independent uniform draws.
H contains the information used for one decision. S supplies a fresh
stream of indices. Only the selected finite prefix of the stream is read.
Different checks need not be independent of one another. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace Divergence.Confidence

variable {Ω H S I : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
  [MeasurableSpace S] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def mean (D : I → ℝ) := (∑ i, D i) / (Fintype.card I : ℝ)

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
/-- Taking a signed directional derivative commutes with averaging a
finite collection of sample losses. -/
theorem signed_derivative (f : I → ℝ → ℝ) (d : I → ℝ) (a t : ℝ)
    (h : ∀ i, HasDerivAt (f i) (d i) t) :
    HasDerivAt (fun s => -a * mean (fun i => f i s))
      (mean (fun i => -a * d i)) t := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]
  exact ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i).div_const _).const_mul _

def lower (D : I → ℝ) (B α : ℝ) (n : ℕ) (j : ℕ → I) :=
  (∑ i ∈ Finset.range n, D (j i)) / n - B * Real.sqrt (2 * Real.log (1 / α) / n)

theorem uniform_check (ν : Measure S) [IsProbabilityMeasure ν]
    (j : ℕ → S → I) (mj : ∀ i, Measurable (j i)) (hi : iIndepFun j ν)
    (hu : ∀ i k, (ν.map (j i)).real {k} = (Fintype.card I : ℝ)⁻¹)
    (D : I → ℝ) {B α : ℝ} {n : ℕ}
    (hb : 0 ≤ B) (hd : ∀ i, |D i| ≤ B) (hn : 0 < n)
    (ha : 0 < α) (ha' : α ≤ 1) :
    ν {s | mean D < lower D B α n (fun i => j i s)} ≤ ENNReal.ofReal α := by
  have md := measurable_of_countable D
  have ex (i) : (∫ s, D (j i s) ∂ν) = mean D := by
    let _ : IsProbabilityMeasure (ν.map (j i)) :=
      Measure.isProbabilityMeasure_map (mj i).aemeasurable
    have hiD : Integrable D (ν.map (j i)) :=
      Integrable.of_bound md.aestronglyMeasurable B
        (Eventually.of_forall fun k => by simpa using hd k)
    rw [← integral_map (mj i).aemeasurable md.aestronglyMeasurable,integral_fintype hiD]
    simp only [hu,smul_eq_mul,Finset.sum_mul,mean,div_eq_mul_inv,mul_comm]
  have hi' := hi.comp (fun i k => D k - ∫ s, D (j i s) ∂ν)
    (fun _ => measurable_of_countable _)
  have h := Drift.lower_confidence (μ := ν) (fun i s => D (j i s)) (mean D) B α n
    hb ha ha' hn (fun i _ => (md.comp (mj i)).aemeasurable)
    (fun _ _ _ => abs_le.mp (hd _)) (fun i _ => ex i) hi'
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),lower]
    using ENNReal.ofReal_le_ofReal h

/-- The bad event at one check, expressed on the product of the
history space and the space of fresh draws. -/
def miss (run : Set H) (n : H → ℕ) (B : H → ℝ) (D : H → I → ℝ)
    (j : ℕ → S → I) (α : ℝ) : Set (H × S) :=
  {p | p.1 ∈ run ∧ mean (D p.1) < lower (D p.1) (B p.1) α (n p.1) (fun i => j i p.2)}

omit [MeasurableSingletonClass I] in
theorem measurable_miss {run : Set H} {n : H → ℕ} {B : H → ℝ} {D : H → I → ℝ}
    {j : ℕ → S → I} (α : ℝ) (hr : MeasurableSet run) (hn : Measurable n)
    (hb : Measurable B) (hd : Measurable (Function.uncurry D)) (mj : ∀ i, Measurable (j i)) :
    MeasurableSet (miss run n B D j α) := by
  have mD (f : H × S → I) (hf : Measurable f) :
      Measurable (fun p : H × S => D p.1 (f p)) :=
    hd.comp (measurable_fst.prodMk hf)
  have mm : Measurable (fun p : H × S => mean (D p.1)) := by
    unfold mean
    exact (Finset.measurable_fun_sum _ (fun i _ => mD _ measurable_const)).div_const _
  let A (k : ℕ) := {p : H × S | n p.1 = k} ∩
    {p | mean (D p.1) < lower (D p.1) (B p.1) α k (fun i => j i p.2)}
  have hA (k) : MeasurableSet (A k) := by
    have mX : Measurable (fun p : H × S => ∑ i ∈ Finset.range k, D p.1 (j i p.2)) :=
      Finset.measurable_fun_sum _ fun i _ => mD _ ((mj i).comp measurable_snd)
    exact ((hn.comp measurable_fst) (measurableSet_singleton k)).inter
      (measurableSet_lt mm ((mX.div_const _).sub ((hb.comp measurable_fst).mul_const _)))
  have eq : miss run n B D j α = Prod.fst ⁻¹' run ∩ ⋃ k, A k := by
    ext p
    simp [miss,A]
  rw [eq]
  exact (hr.preimage measurable_fst).inter (MeasurableSet.iUnion hA)

/-- Simultaneous coverage. At each check the measurable history determines
whether to run, the sample size, the bound and the full table of signed
derivatives. Its independence from that check's fresh stream suffices.
The proof computes the probability of a miss by the product integral. -/
theorem simultaneous (past : ℕ → Ω → H) (fresh : ℕ → Ω → S)
    (run : ℕ → Set H) (n : ℕ → H → ℕ) (B : ℕ → H → ℝ) (D : ℕ → H → I → ℝ)
    (j : ℕ → ℕ → S → I) (α : ℕ → ℝ) (δ : ℝ≥0∞)
    (mp : ∀ k, Measurable (past k)) (mf : ∀ k, Measurable (fresh k))
    (hp : ∀ k, IndepFun (past k) (fresh k) μ)
    (mr : ∀ k, MeasurableSet (run k)) (mn : ∀ k, Measurable (n k))
    (mb : ∀ k, Measurable (B k)) (md : ∀ k, Measurable (Function.uncurry (D k)))
    (mj : ∀ k i, Measurable (j k i))
    (hi : ∀ k, iIndepFun (j k) (μ.map (fresh k)))
    (hu : ∀ k i a, ((μ.map (fresh k)).map (j k i)).real {a} = (Fintype.card I : ℝ)⁻¹)
    (valid : ∀ k h, h ∈ run k → 0 < n k h ∧ 0 ≤ B k h ∧ ∀ i, |D k h i| ≤ B k h)
    (ha : ∀ k, 0 < α k) (ha' : ∀ k, α k ≤ 1)
    (budget : ∑' k, ENNReal.ofReal (α k) ≤ δ) :
    μ (⋃ k, {ω | past k ω ∈ run k ∧ mean (D k (past k ω)) <
      lower (D k (past k ω)) (B k (past k ω)) (α k) (n k (past k ω))
        (fun i => j k i (fresh k ω))}) ≤ δ := by
  refine Drift.simultaneous _ _ _ ?_ budget
  intro k
  have m := measurable_miss (α k) (mr k) (mn k) (mb k) (md k) (mj k)
  let _ := Measure.isProbabilityMeasure_map (mp k).aemeasurable (μ := μ)
  let _ := Measure.isProbabilityMeasure_map (mf k).aemeasurable (μ := μ)
  change μ ((fun ω => (past k ω, fresh k ω)) ⁻¹' miss (run k) (n k) (B k) (D k) (j k) (α k)) ≤ _
  rw [← Measure.map_apply ((mp k).prodMk (mf k)) m,
    (indepFun_iff_map_prod_eq_prod_map_map (mp k).aemeasurable (mf k).aemeasurable).mp (hp k),
    Measure.prod_apply m]
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal (α k)) ?_) (by simp)
  intro h
  by_cases hh : h ∈ run k
  · obtain ⟨hn,hb,hd⟩ := valid k h hh
    refine (measure_mono (fun s hs => hs.2)).trans ?_
    exact uniform_check _ (j k) (mj k) (hi k) (hu k) (D k h) hb hd hn (ha k) (ha' k)
  · have he : Prod.mk h ⁻¹' miss (run k) (n k) (B k) (D k) (j k) (α k) = ∅ := by
      ext s; simp [miss,hh]
    simp [he]

end Divergence.Confidence
