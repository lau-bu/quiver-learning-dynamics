import Divergence.MatrixChanceAngles
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
open Set Filter Topology Real MeasureTheory ProbabilityTheory Divergence.MatrixChanceAngles
noncomputable section
namespace Divergence.MatrixChanceLaw

/-- Normalized arc length of the sector of divergent initial angles. -/
def rate (τ : ℝ) : ℝ := if τ = 0 then 1/2 else 1/4 - τ/π

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Uniformity modulo pi in the coordinate interval centred on both pivots. -/
def Uniform (u : Ω → ℝ) :=
  ∀ a b : ℝ, -(π/4) ≤ a → a ≤ b → b ≤ 3*π/4 →
    μ.real (u ⁻¹' Ioo a b) = (b-a) / π

theorem support {u : Ω → ℝ} (h : Uniform μ u) (m : Measurable u)
    {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ < π/4) :
    ∀ᵐ ω ∂μ, u ω ∈ Ioo (-(π/4)) (3*π/4) ∧ u ω ≠ π/2-τ := by
  let a := -(π/4)
  let b := 3*π/4
  let c := π/2-τ
  have ac : a ≤ c := by unfold a c;linarith [pi_pos]
  have cb : c ≤ b := by unfold b c;linarith [pi_pos]
  have full : μ.real ((u ⁻¹' Ioo a c) ∪ (u ⁻¹' Ioo c b)) = 1 := by
    have dis : Disjoint (u ⁻¹' Ioo a c) (u ⁻¹' Ioo c b) :=
      Set.disjoint_left.mpr fun ω ha hb => ha.2.not_ge hb.1.le
    rw [measureReal_union (μ:=μ) dis
      (measurableSet_Ioo.preimage m),h a c le_rfl ac cb,h c b ac cb le_rfl]
    rw [← add_div,div_eq_iff pi_pos.ne']
    unfold a b
    ring
  let A := (u ⁻¹' Ioo a c) ∪ (u ⁻¹' Ioo c b)
  have null : μ.real Aᶜ = 0 := by
    rw [probReal_compl_eq_one_sub ((measurableSet_Ioo.preimage m).union
      (measurableSet_Ioo.preimage m)), full, sub_self]
  have ae : ∀ᵐ ω ∂μ, ω ∈ A := ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top μ Aᶜ)).mp null)
  filter_upwards [ae] with ω hw
  rcases hw with ⟨ha,hc⟩|⟨hc,hb⟩
  · exact ⟨⟨ha,hc.trans_le cb⟩,hc.ne⟩
  · exact ⟨⟨ac.trans_lt hc,hb⟩,hc.ne'⟩

omit [IsProbabilityMeasure μ] in
theorem single {u : Ω → ℝ} (h : Uniform μ u)
    {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ < π/4) :
    μ.real (u ⁻¹' sector τ) = rate τ := by
  unfold sector rate
  split_ifs
  · rw [h _ _ (by linarith [pi_pos]) (by linarith [pi_pos]) le_rfl,
      div_eq_iff pi_pos.ne']; ring
  · rw [h _ _ (by linarith [pi_pos]) (by linarith) (by linarith [pi_pos])]
    field_simp; ring

variable {r : ℕ}
theorem independent (u : Fin r → Ω → ℝ) (m : ∀ i, Measurable (u i))
    (h : ∀ i, Uniform μ (u i)) (ind : iIndepFun u μ)
    {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ < π/4) :
    μ.real {ω | ∃ i, u i ω ∈ sector τ} = 1 - (1-rate τ)^r := by
  let A := sector τ
  have hm : MeasurableSet A := measurableSet_Ioo
  let B := ⋂ i ∈ (Finset.univ : Finset (Fin r)), u i ⁻¹' Aᶜ
  have eq : {ω | ∃ i, u i ω ∈ sector τ} = Bᶜ := by ext ω; simp [B,A]
  rw [eq,probReal_compl_eq_one_sub (MeasurableSet.iInter fun i => MeasurableSet.iInter
    fun _ => hm.compl.preimage (m i))]
  have p : μ.real B = ∏ i, μ.real (u i ⁻¹' Aᶜ) := by
    simp only [Measure.real,B,ind.measure_inter_preimage_eq_mul (sets := fun _ => Aᶜ)
      Finset.univ (fun _ _ => hm.compl),ENNReal.toReal_prod]
  have v (i) : μ.real (u i ⁻¹' Aᶜ) = 1 - rate τ := by
    rw [Set.preimage_compl,probReal_compl_eq_one_sub (hm.preimage (m i))]
    exact congrArg (fun x => 1-x) (single μ (h i) ht ht')
  change 1 - μ.real B = _
  rw [p]
  simp only [v,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem norm_limit (ψ : Fin r → ℝ → ℝ) (c u : Fin r → ℝ) (hc : ∀ i, 0 < c i)
    {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ < π/4)
    (hu : ∀ i, u i ∈ Ioo (-(π/4)) (3*π/4) ∧ u i ≠ π/2-τ)
    (sol : ∀ i, Solution (coeff (c i) (u i)) τ (ψ i))
    (h0 : ∀ i, ψ i 0 = start (u i)) (N : ℝ → ℝ) (hn : ∀ t ≥ 0, 0 ≤ N t)
    (hnorm : ∀ t ≥ 0, N t ^ 2 = ∑ i, tan (ψ i t) ^ 2) :
    Tendsto N atTop atTop ↔ ∃ i, u i ∈ sector τ := by
  have h i := classify (hc i) ht ht' (u i) (hu i).1 (hu i).2 (sol i) (h0 i)
  constructor
  · intro he
    by_contra! bad
    choose b hb using (show ∀ i, ∃ B, ∀ t ≥ 0, |tan (ψ i t)| ≤ B from
       fun i => (h i).2 (bad i))
    obtain ⟨t,ht0,big⟩ := ((eventually_ge_atTop (0:ℝ)).and (he.eventually
      (eventually_gt_atTop (∑ i, b i ^ 2 + 1)))).exists
    have le : N t^2 ≤ ∑ i, b i^2 := by
      rw [hnorm t ht0]
      exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr ((hb i t ht0).trans (le_abs_self _))
    nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (b i))]
  · rintro ⟨i,hi⟩
    apply tendsto_atTop_mono' atTop _ ((h i).1 hi)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht0
    have le : tan (ψ i t)^2 ≤ N t ^ 2 := by
      rw [hnorm t ht0]
      exact Finset.single_le_sum (f:=fun j => tan (ψ j t)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ _)
    simpa only [abs_of_nonneg (hn t ht0)] using sq_le_sq.mp le

/-- Proposition 16 for the exact angular equation in the paired planes.
N is the Frobenius norm, so its square sums the squared diagonal slopes. -/
theorem paired (u : Fin r → Ω → ℝ) (m : ∀ i, Measurable (u i))
    (h : ∀ i, Uniform μ (u i)) (ind : iIndepFun u μ)
    {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ < π/4)
    (ψ : Ω → Fin r → ℝ → ℝ) (c : Fin r → ℝ) (hc : ∀ i, 0 < c i)
    (sol : ∀ ω i, Solution (coeff (c i) (u i ω)) τ (ψ ω i))
    (h0 : ∀ ω i, ψ ω i 0 = start (u i ω))
    (N : Ω → ℝ → ℝ) (hn : ∀ ω t, 0 ≤ t → 0 ≤ N ω t)
    (hnorm : ∀ ω t, 0 ≤ t → N ω t ^ 2 = ∑ i, tan (ψ ω i t) ^ 2) :
    μ.real {ω | Tendsto (N ω) atTop atTop} = 1 - (1-rate τ)^r := by
  rw [← independent μ u m h ind ht ht']
  apply measureReal_congr
  have aux : ∀ᵐ ω ∂μ, ∀ i, u i ω ∈ Ioo (-(π/4)) (3*π/4) ∧ u i ω ≠ π/2-τ :=
    ae_all_iff.mpr fun i => support μ (h i) (m i) ht ht'
  filter_upwards [aux] with ω hw
  exact propext (norm_limit (ψ ω) c (fun i => u i ω) hc ht ht' hw (sol ω) (h0 ω)
    (N ω) (hn ω) (hnorm ω))

end Divergence.MatrixChanceLaw
