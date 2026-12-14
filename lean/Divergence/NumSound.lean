import Divergence.Num
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! Soundness of the outward integer operations. Each enclosure
is a proposition about exact real numbers. Divisions require positive
denominators and the tests use integer comparisons only. -/
namespace Divergence.NumSound
open Divergence.Num

def Fits (a : I) (x : ℝ) : Prop := (a.l:ℝ) ≤ x*S ∧ x*S ≤ a.h

theorem scale : (0:ℝ) < S := by norm_num [S]

theorem down (n d : ℤ) (hd : 0 < (d:ℝ)) :
    ((n/d : ℤ) : ℝ) * (d:ℝ) ≤ n := by
  have h : 0 < d := by exact_mod_cast hd
  exact_mod_cast Int.ediv_mul_le n h.ne'

theorem upward (n d : ℤ) (hd : 0 < (d:ℝ)) : (n:ℝ) ≤ (up n d:ℝ) * d := by
  have h := down (-n) d hd
  simp only [up,Int.cast_neg,neg_mul] at *
  linarith

theorem point (n : ℤ) : Fits (Num.point n) ((n:ℝ)/S) := by
  simp [Fits,Num.point,div_mul_cancel₀ _ scale.ne']

theorem number (n : ℤ) : Fits (Num.number n) n := by simp [Fits,Num.number,Num.point]
theorem one : Fits Num.one 1 := by simpa [Num.one] using number 1
theorem two : Fits Num.two 2 := by simpa [Num.two] using number 2
theorem zero : Fits (Num.number 0) 0 := by simpa using number 0

theorem ratio (n d : ℤ) (hd : 0 < (d:ℝ)) : Fits (Num.ratio n d) ((n:ℝ)/d) := by
  have h := down (n*S) d hd
  have k := upward (n*S) d hd
  rw [Int.cast_mul] at h k
  unfold Fits Num.ratio
  rw [div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ hd).mpr h,(div_le_iff₀ hd).mpr k⟩

theorem milli (n : ℤ) : Fits (Num.milli n) ((n:ℝ)/1000) := by
  simpa [Num.milli] using ratio n 1000 (by norm_num)

variable {a b : I} {x y : ℝ}

theorem add (h : Fits a x) (k : Fits b y) : Fits (a+b) (x+y) := by
  change (↑(a.l+b.l) : ℝ) ≤ _ ∧ _ ≤ (↑(a.h+b.h) : ℝ)
  rw [add_mul,Int.cast_add,Int.cast_add]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem sub (h : Fits a x) (k : Fits b y) : Fits (a-b) (x-y) := by
  change (↑(a.l-b.h) : ℝ) ≤ _ ∧ _ ≤ (↑(a.h-b.l) : ℝ)
  rw [sub_mul,Int.cast_sub,Int.cast_sub]
  exact ⟨sub_le_sub h.1 k.2,sub_le_sub h.2 k.1⟩

private theorem endpoints {l h v : ℝ} (hl : l ≤ v) (hh : v ≤ h) (y : ℝ) :
    min (l*y) (h*y) ≤ v*y ∧ v*y ≤ max (l*y) (h*y) := by
  rcases le_total 0 y with hy|hy
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hl hy),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hh hy)⟩
  exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hh hy),
    le_max_of_le_left (mul_le_mul_of_nonpos_right hl hy)⟩

theorem mul (h : Fits a x) (k : Fits b y) : Fits (a*b) (x*y) := by
  have l := endpoints k.1 k.2 a.l
  have r := endpoints k.1 k.2 a.h
  simp only [mul_comm _ (a.l:ℝ),mul_comm _ (a.h:ℝ)] at l r
  have m := endpoints h.1 h.2 (y*S)
  have d := down (min (min (a.l*b.l) (a.l*b.h)) (min (a.h*b.l) (a.h*b.h))) S scale
  have u := upward (max (max (a.l*b.l) (a.l*b.h)) (max (a.h*b.l) (a.h*b.h))) S scale
  simp only [Int.cast_min,Int.cast_max,Int.cast_mul] at d u
  constructor
  · apply le_of_mul_le_mul_right _ scale
    rw [show x*y*S*S = (x*S)*(y*S) by ring]
    exact d.trans ((min_le_min l.1 r.1).trans m.1)
  · apply le_of_mul_le_mul_right _ scale
    rw [show x*y*S*S = (x*S)*(y*S) by ring]
    exact (m.2.trans (max_le_max l.2 r.2)).trans u

theorem inverse (h : Fits a x) (p : pos a = true) : Fits (recip a) x⁻¹ := by
  have al : 0 < (a.l:ℝ) := by exact_mod_cast (of_decide_eq_true p : 0 < a.l)
  have ax : 0 < x := pos_of_mul_pos_left (al.trans_le h.1) scale.le
  have ah := (al.trans_le h.1).trans_le h.2
  have d := down (S*S) a.h ah
  have u := upward (S*S) a.l al
  rw [Int.cast_mul] at d u
  unfold Fits recip
  rw [inv_mul_eq_div]
  constructor
  · apply (le_div_iff₀ ax).mpr
    apply le_of_mul_le_mul_right _ scale
    have hh : 0 ≤ (↑(S*S/a.h) : ℝ) := by
      have h₁ : 0 < a.h := by exact_mod_cast ah
      exact_mod_cast Int.ediv_nonneg (mul_self_nonneg S) h₁.le
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h.2 hh).trans d
  · apply (div_le_iff₀ ax).mpr
    apply le_of_mul_le_mul_right _ scale
    have hh := (pos_of_mul_pos_left ((mul_pos scale scale).trans_le u) al.le).le
    rw [mul_assoc]
    exact u.trans (mul_le_mul_of_nonneg_left h.1 hh)

theorem divN (h : Fits a x) {n : ℕ} (hn : 0 < n) :
    Fits (Num.divN a n) (x/n) := by
  have d := down a.l n (by exact_mod_cast hn)
  have u := upward a.h n (by exact_mod_cast hn)
  rw [Int.cast_natCast] at d u
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold Fits Num.divN
  rw [div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ p).mpr (d.trans h.1),(div_le_iff₀ p).mpr (h.2.trans u)⟩

theorem span (h : Fits a x) (k : Fits b y) {z : ℝ} (l : x ≤ z) (r : z ≤ y) :
    Fits (Num.span a b) z :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right l scale.le),
    (mul_le_mul_of_nonneg_right r scale.le).trans k.2⟩

theorem above (h : Fits a x) {n : ℤ} (p : Num.above a n = true) : (n:ℝ)/1000 < x := by
  have u : (n:ℝ)*S < 1000*a.l := by exact_mod_cast (of_decide_eq_true p : n*S < 1000*a.l)
  apply (div_lt_iff₀ (by norm_num : (0:ℝ)<1000)).mpr
  apply lt_of_mul_lt_mul_right _ scale.le
  linarith [h.1]

theorem below (h : Fits a x) {n : ℤ} (p : Num.below a n = true) : x < (n:ℝ)/1000 := by
  have u : 1000*(a.h:ℝ) < n*S := by exact_mod_cast (of_decide_eq_true p : 1000*a.h < n*S)
  apply (lt_div_iff₀ (by norm_num : (0:ℝ)<1000)).mpr
  apply lt_of_mul_lt_mul_right _ scale.le
  linarith [h.2]

theorem enclosed (h : Fits a x) {l u d : ℤ} (hd : 0 < (d:ℝ))
    (p : Num.enclosed a l u d = true) : (l:ℝ)/d ≤ x ∧ x ≤ (u:ℝ)/d := by
  have s : l*S ≤ d*a.l ∧ d*a.h ≤ u*S := of_decide_eq_true p
  have l1 : (l:ℝ)*S ≤ d*(a.l:ℝ) := by exact_mod_cast s.1
  have u1 : (d:ℝ)*a.h ≤ u*(S:ℝ) := by exact_mod_cast s.2
  rw [div_le_iff₀ hd,le_div_iff₀ hd]
  constructor
  · apply le_of_mul_le_mul_right _ scale
    linarith only [l1,mul_le_mul_of_nonneg_left h.1 hd.le]
  · apply le_of_mul_le_mul_right _ scale
    linarith only [u1,mul_le_mul_of_nonneg_left h.2 hd.le]

end Divergence.NumSound
