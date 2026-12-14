import Divergence.NumSound

/-! Every real point of the closed interval is covered. In particular
the right endpoints are included in the last cell. -/
open Set
namespace Divergence.NumGrid
open Divergence.Num Divergence.NumSound

theorem parameter {l x h : ℝ} (hx : x ∈ Icc l h) :
    ∃ t ∈ Icc (0:ℝ) 1, x = l+(h-l)*t := by
  rcases (hx.1.trans hx.2).eq_or_lt with he|he
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith [hx.1,hx.2]⟩
  have p := sub_pos.mpr he
  refine ⟨(x-l)/(h-l),⟨div_nonneg (sub_nonneg.mpr hx.1) p.le,
    (div_le_iff₀ p).mpr (by linarith [hx.2])⟩,?_⟩
  rw [mul_div_cancel₀ _ p.ne']
  ring

theorem mesh {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i : ℕ, i < n ∧ x ∈ Icc ((i:ℝ)/n) (((i+1:ℕ):ℝ)/n) := by
  have hd : 0 < (n:ℝ) := by exact_mod_cast hn
  have aux (k : ℕ) (hk : 0 < k) (h : x ≤ (k:ℝ)/n) :
      ∃ i : ℕ, i < k ∧ x ∈ Icc ((i:ℝ)/n) (((i+1:ℕ):ℝ)/n) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases a : (k:ℝ)/n ≤ x
      · exact ⟨k,by omega,a,h⟩
      have p : 0 < k := by
        by_contra! he
        have e : k = 0 := by omega
        simp only [e,Nat.cast_zero,zero_div] at a
        exact a hx.1
      obtain ⟨i,hi,hi'⟩ := ih p (le_of_not_ge a)
      exact ⟨i,by omega,hi'⟩
  exact aux n hn (by rw [div_self hd.ne']; exact hx.2)

theorem cover {a b : I} {l h x : ℝ} {n : ℕ} {f : I → Bool}
    (ha : Fits a l) (hb : Fits b h) (hn : 0 < n) (test : onGrid a b n f = true)
    (hx : x ∈ Icc l h) : ∃ w, Fits w x ∧ f w = true := by
  obtain ⟨t,ht,rfl⟩ := parameter hx
  obtain ⟨i,hi,u,v⟩ := mesh hn ht
  refine ⟨cell a b n i,?_,List.all_eq_true.mp test i (List.mem_range.mpr hi)⟩
  have e : 0 < (↑(n:ℤ):ℝ) := by exact_mod_cast hn
  have l1 := NumSound.ratio i n e
  have r1 := NumSound.ratio (i+1:ℕ) n e
  simp only [Int.cast_natCast] at l1 r1
  exact add ha (mul (sub hb ha) (NumSound.span l1 r1 u v))

end Divergence.NumGrid
