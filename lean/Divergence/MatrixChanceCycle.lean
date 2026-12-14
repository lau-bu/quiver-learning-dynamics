import Divergence.Paired
import Divergence.ReferenceZero
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.InnerProductSpace.PiL2
open Set Filter MeasureTheory Function
open Divergence.PairedChart
noncomputable section
namespace Divergence.MatrixChanceCycle
variable {r : ℕ} [NeZero r]

def flag (i k : Fin r) : ℝ := if i < k then 1 else 0

def cut (X : Weights (Fin r)) (k : Fin r) : ℝ :=
  ∑ i, ∑ j, (flag i k - flag j k) * X (i,j)^2

def shift (X : Weights (Fin r)) : Weights (Fin r) :=
  WithLp.toLp 2 fun ij => X (ij.1+1,ij.2+1)

theorem zero (X : Weights (Fin r)) : cut X 0 = 0 := by
  simp [cut, flag]

private theorem cross (hr2 : 2 ≤ r) (i k : Fin r) :
    flag i k = flag (i+1) (k+1) - flag (i+1) 1 +
      (if k.val+1=r then 1 else 0) := by
  have hr : 0 < r := NeZero.pos _
  simp only [flag, Fin.lt_def, Fin.val_add, Fin.val_one', 
    Nat.add_mod_mod]
  rw [Nat.mod_eq_of_lt (show 1 < r by omega)]
  have aux (j : Fin r) : (j.val+1)%r = if j.val+1=r then 0 else j.val+1 := by
    split
    · rename_i hh
      rw [hh,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [aux,aux]
  split_ifs <;> first | omega | norm_num

theorem transport (hr2 : 2 ≤ r) (X : Weights (Fin r)) (k : Fin r) :
    cut (shift X) k = cut X (k+1) - cut X 1 := by
  unfold cut
  simp only [← Finset.sum_sub_distrib]
  apply Fintype.sum_equiv (Equiv.addRight (1 : Fin r))
  intro i
  apply Fintype.sum_equiv (Equiv.addRight (1 : Fin r))
  intro j
  change (flag i k - flag j k) * X (i+1,j+1)^2 = _
  rw [cross hr2 i k,cross hr2 j k]
  simp only [Equiv.coe_addRight]
  ring

omit [NeZero r] in
theorem regular (k : Fin r) : AnalyticOnNhd ℝ
    (fun X : Weights (Fin r) => cut X k) univ := by
  intro x _
  unfold cut
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (analyticAt_const (v := (flag i k - flag j k))).mul (((EuclideanSpace.proj (i,j) :
      Weights (Fin r) →L[ℝ] ℝ).analyticAt x).pow 2)

omit [NeZero r] in
theorem separate {k l : Fin r} (h : k < l) :
    ∃ X : Weights (Fin r), cut X k ≠ cut X l := by
  let X : Weights (Fin r) := WithLp.toLp 2 fun ij => if ij = (k,l) then 1 else 0
  refine ⟨X,?_⟩
  have eq (b : Fin r) : cut X b = flag k b - flag l b := by
    simp [cut,X,Prod.mk.injEq,ite_and]
  rw [eq,eq]
  simp [flag,h,not_lt_of_ge h.le]

variable [MeasurableSpace (Weights (Fin r))] [BorelSpace (Weights (Fin r))]
  {ν : Measure (Weights (Fin r))} [ν.IsAddHaarMeasure]

omit [NeZero r] in
theorem distinct (μ : Measure (Weights (Fin r))) (h : μ ≪ ν) :
    ∀ᵐ X ∂μ, Injective (cut X) := by
  have ne (k l : Fin r) : ∀ᵐ X ∂μ, k < l → cut X k ≠ cut X l := by
    by_cases hkl : k < l
    · obtain ⟨x,hx⟩ := separate hkl
      have f : ∀ᵐ X ∂ν, X ∈ (univ : Set (Weights (Fin r))) →
          cut X k - cut X l ≠ 0 :=
        ReferenceZero.zero_law ν isOpen_univ isPreconnected_univ _
          (fun X hx => (regular k X hx).sub (regular l X hx))
          ⟨x,mem_univ _,sub_ne_zero.mpr hx⟩
      filter_upwards [h.ae_le f] with X hX _
      exact sub_ne_zero.mp (hX (mem_univ X))
    · exact Filter.Eventually.of_forall (fun _ hh => (hkl hh).elim)
  have aux : ∀ᵐ X ∂μ, ∀ k l, k < l → cut X k ≠ cut X l :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ne k l
  filter_upwards [aux] with X hX k l heq
  exact le_antisymm (not_lt.mp fun hl => hX l k hl heq.symm)
    (not_lt.mp fun hk => hX k l hk heq)

def peak (k : Fin r) : Set (Weights (Fin r)) :=
  {X | ∀ l, l ≠ k → cut X l < cut X k}

omit [NeZero r] in
theorem measurable (k : Fin r) : MeasurableSet (peak k) := by
  change MeasurableSet {X : Weights (Fin r) | ∀ l, l ≠ k → cut X l < cut X k}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    measurableSet_lt (continuousOn_univ.mp (regular l).continuousOn).measurable
      (continuousOn_univ.mp (regular k).continuousOn).measurable

omit [MeasurableSpace (Weights (Fin r))] [BorelSpace (Weights (Fin r))] in
theorem rotate (hr2 : 2 ≤ r) (k : Fin r) : shift ⁻¹' peak k = peak (k+1) := by
  ext X
  change (∀ l, l ≠ k → cut (shift X) l < cut (shift X) k) ↔
     ∀ l, l ≠ k+1 → cut X l < cut X (k+1)
  simp only [transport hr2,sub_lt_sub_iff_right]
  constructor
  · intro h l hl
    simpa using h (l-1) (fun he => hl (sub_eq_iff_eq_add.mp he))
  · intro h l hl
    exact h (l+1) fun he => hl (add_right_cancel he)

/-- The probability of passing the positive-cut test is exact, for any
cyclically invariant law absolutely continuous for Lebesgue measure. -/
theorem probability (hr : 2 ≤ r) (μ : Measure (Weights (Fin r))) [IsProbabilityMeasure μ]
    (h : μ ≪ ν) (hinv : ∀ S, MeasurableSet S → μ (shift ⁻¹' S) = μ S) :
    μ.real {X | ∃ k : Fin r, 0 < cut X k} = 1 - 1 / (r:ℝ) := by
  have hdis : Pairwise (Disjoint on (peak (r:=r))) := by
    intro k l hkl
    exact Set.disjoint_left.mpr fun X hk hl => (hk _ hkl.symm).not_ge (hl _ hkl).le
  have hall : (⋃ k, peak k) =ᵐ[μ] univ := by
    filter_upwards [distinct μ h] with X hX
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (cut X) Finset.univ_nonempty
    exact propext ⟨fun _ => mem_univ X,fun _ => mem_iUnion.mpr ⟨k,
      fun l hl => (hk l (Finset.mem_univ _)).lt_of_ne (hX.ne hl)⟩⟩
  have hc (k : Fin r) : μ.real (peak (k+1)) = μ.real (peak k) := by
    rw [← rotate hr,Measure.real,Measure.real,hinv _ (measurable _)]
  have eq (k : Fin r) : μ.real (peak k) = μ.real (peak 0) := by
    have e (n : ℕ) (hn : n < r) : μ.real (peak (⟨n,hn⟩ : Fin r)) = μ.real (peak 0) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hn' : n < r := by omega
        have he : (⟨n+1,hn⟩ : Fin r) = ⟨n,hn'⟩ + 1 := by
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_one',Nat.mod_eq_of_lt (show 1 < r by omega)]
          exact (Nat.mod_eq_of_lt hn).symm
        rw [he,hc,ih hn']
    exact e k.val k.isLt
  have sum := measureReal_congr hall
  rw [measureReal_iUnion_fintype hdis measurable,show μ.real univ = 1 by simp [Measure.real]] at sum
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have res : μ.real (peak 0) = 1 / (r:ℝ) := by
    rw [eq_div_iff (by positivity : (r:ℝ) ≠ 0),mul_comm]; exact sum
  have almost : {X | ∃ k : Fin r, 0 < cut X k} =ᵐ[μ] (peak 0)ᶜ := by
    filter_upwards [distinct μ h] with X hX
    apply propext
    constructor
    · rintro ⟨k,hk⟩ hp
      have ne : k ≠ 0 := by rintro rfl; simp [zero] at hk
      exact (hp k ne).not_ge (by simpa [zero] using hk.le)
    · intro hn
      change ∃ k, 0 < cut X k
      by_contra! bad
      exact hn fun k hk => lt_of_le_of_ne (by rw [zero]; exact bad k) (hX.ne hk)
  exact (measureReal_congr almost).trans ((probReal_compl_eq_one_sub
    (μ:=μ) (measurable 0)).trans (congrArg (fun t : ℝ => 1-t) res))

end Divergence.MatrixChanceCycle
