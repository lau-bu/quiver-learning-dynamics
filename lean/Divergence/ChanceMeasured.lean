import Divergence.ChanceRows

/-! Proposition 17. The event in each probability is defined by the Euclidean
gradient equation. Every row is fixed and only the initial slope is random. -/
open Set
noncomputable section
namespace Divergence.ChanceMeasured
open ChanceRows ChancePairs ChanceNormal ChanceTail

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem value_worst : 0.16326 < prob worst ∧ prob worst < 0.16328 := by
  apply precision (n := 981107) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by norm_num) (by norm_num) <;>
    norm_num [primitive,radius]

theorem value_wine : 0.27335 < prob wine ∧ prob wine < 0.27345 := by
  apply precision (n := 602525) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by norm_num) (by norm_num) <;>
    norm_num [primitive,radius]

theorem value_breast : 0.23545 < prob breast ∧ prob breast < 0.23555 := by
  apply precision (n := 720889) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by norm_num) (by norm_num) <;>
    norm_num [primitive,radius]

theorem value_diabetes : 0.18865 < prob diabetes ∧ prob diabetes < 0.18875 := by
  apply precision (n := 882805) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by norm_num) (by norm_num) <;>
    norm_num [primitive,radius]

theorem value_air : 0.28955 < prob air ∧ prob air < 0.28965 := by
  apply precision (n := 554457) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by norm_num) (by norm_num) <;>
    norm_num [primitive,radius]

theorem classification {r : Row} (hr : r ∈ rows) :
    (0.30 < prob r ↔ high r = true) ∧
    (r ≠ worst → prob worst < prob r) := by
  have h := List.all_eq_true.mp verified _ hr
  simp only [checks,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hc⟩,hw⟩ := h
  constructor
  · have yes : high r = true → 0.30 < prob r := by
      intro h
      apply above hv (n := 510000) h
      rw [neg_div]
      apply tail_gt (by norm_num [Set.mem_Icc]) (by norm_num)
      norm_num [primitive,radius]
    refine ⟨fun hg => hc.resolve_right fun he => ?_,yes⟩
    have hn : prob r < 0.30 := by
      apply below hv he
      rw [neg_div]
      apply tail_lt (by norm_num [Set.mem_Icc]) (by norm_num)
      norm_num [primitive,radius]
    exact hg.not_ge hn.le
  · intro hn
    have hl := le_root (r := worst) (n := 981107) (by decide +kernel) (by decide +kernel)
    have hu := root_le hv (hw.resolve_left hn)
    rw [formula hv,formula (r := worst) (by decide +kernel)]
    exact phi_lt (by linarith only [hl,hu])

private theorem filter_eq {xs : List Row} (h : xs ⊆ rows) :
    xs.filter (fun r => decide (0.30 < prob r)) = xs.filter high := by
  apply List.filter_congr
  intro r hr
  simp only [(classification (h hr)).1]
  cases high r <;> rfl

/-- Exactly 258 of the 303 probabilities exceed 30 percent. -/
theorem above_thirty :
    rows.length = 303 ∧ (rows.filter (fun r => decide (0.30 < prob r))).length = 258 := by
  rw [filter_eq (xs := rows) (by exact fun _ hr => hr)]
  exact counts

/-- For a block of measured pairs, count the probabilities above 30 percent
and the total number of rows, in that order. -/
def block_counts (offset size : ℕ) : ℕ × ℕ :=
  let xs := (rows.drop offset).take size
  ((xs.filter (fun r => decide (0.30 < prob r))).length, xs.length)

/-- Appendix E.5, in the order Wine, WDBC, Diabetes and Air Quality. -/
theorem dataset_counts :
    block_counts 0 24 = (18,24) ∧ block_counts 24 257 = (228,257) ∧
    block_counts 281 16 = (12,16) ∧ block_counts 297 6 = (0,6) := by
  have test (i n : ℕ) : block_counts i n =
      let xs := (rows.drop i).take n
      ((xs.filter high).length, xs.length) := by
    have sub : (rows.drop i).take n ⊆ rows :=
      fun _ hr => List.mem_of_mem_drop (List.mem_of_mem_take hr)
    unfold block_counts
    simp only [filter_eq sub]
  rw [test,test,test,test]
  decide +kernel

theorem minimum : IsLeast (prob '' {r | r ∈ rows}) (prob worst) := by
  refine ⟨⟨worst,included.1,rfl⟩,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  by_cases h : r = worst
  · rw [h]
  exact ((classification hr).2 h).le

/-- All conclusions together, including intervals strictly inside the stated
rounding bins for the minimum and the four highlighted pairs. -/
theorem measured :
    rows.length = 303 ∧ (rows.filter (fun r => decide (0.30 < prob r))).length = 258 ∧
    IsLeast (prob '' {r | r ∈ rows}) (prob worst) ∧
    (0.16326 < prob worst ∧ prob worst < 0.16328) ∧
    (0.27335 < prob wine ∧ prob wine < 0.27345) ∧
    (0.23545 < prob breast ∧ prob breast < 0.23555) ∧
    (0.18865 < prob diabetes ∧ prob diabetes < 0.18875) ∧
    (0.28955 < prob air ∧ prob air < 0.28965) :=
  ⟨above_thirty.1,above_thirty.2,minimum,value_worst,value_wine,value_breast,
    value_diabetes,value_air⟩

end Divergence.ChanceMeasured
