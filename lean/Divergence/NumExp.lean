import Divergence.NumSound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A lower bound for exp(2x) by 48 squarings starting with
max(0,1+2x/2^48). The same lower bound at −x supplies an upper
bound for tanh x. No library floating-point functions are used. -/
open Real
namespace Divergence.NumExp
open Divergence.Num Divergence.NumSound

theorem squares (n : ℕ) (a : ℕ) (x : ℝ) (h : (a:ℝ) ≤ x*S) :
    (squarings n a : ℝ) ≤ x^(2^n : ℕ) * S := by
  induction n generalizing a x with
  | zero => simpa [squarings] using h
  | succ n ih =>
    rw [squarings,pow_succ',pow_mul]
    apply ih
    have d : (((a*a) >>> 100 : ℕ) : ℝ) * S ≤ (a:ℝ)*a := by
      rw [Nat.shiftRight_eq_div_pow]
      have e : (S:ℝ) = ((2^100:ℕ):ℝ) := by norm_num [S]
      rw [e]
      exact_mod_cast Nat.div_mul_le_self (a*a) (2^100)
    apply le_of_mul_le_mul_right _ scale
    apply d.trans
    have l := pow_le_pow_left₀ (Nat.cast_nonneg a) h 2
    nlinarith only [l]

theorem exponential {z : ℤ} {x : ℝ} (h : (z:ℝ) ≤ x*S) :
    (lowerExp z:ℝ) ≤ exp (2*x)*S := by
  have hn : (0:ℝ) < N := by norm_num [N]
  have f := down (2*z) N hn
  have a : ((S + (2*z)/N : ℤ).toNat : ℝ) ≤ exp (2*x/N)*S := by
    rcases le_total 0 (S+(2*z)/N) with u|u
    · rw [← Int.cast_natCast,Int.toNat_of_nonneg u,Int.cast_add]
      have d : (((2*z)/N:ℤ):ℝ) ≤ 2*x/N*S := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hn).mpr
        push_cast at f
        linarith only [h,f]
      linarith only [d,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x/N)) scale.le]
    · rw [Int.toNat_eq_zero.mpr u,Nat.cast_zero]
      exact (mul_pos (exp_pos _) scale).le
  have r := squares 48 _ _ a
  rw [← Real.exp_nat_mul,show ((2^48:ℕ):ℝ) = N by norm_num [N],
    mul_div_cancel₀ _ hn.ne'] at r
  simpa [lowerExp] using r

theorem formula (x : ℝ) :
    tanh x = (exp (2*x)-1)/(exp (2*x)+1) := by
  rw [Real.tanh_eq,Real.exp_neg,two_mul,Real.exp_add]
  have e := Real.exp_pos x
  field_simp

theorem lower {z : ℤ} {x : ℝ} (h : (z:ℝ) ≤ x*S) :
    (lowerTanh z : ℝ) ≤ tanh x * S := by
  have l := exponential h
  have hp : (0:ℝ) ≤ lowerExp z := by simp [lowerExp]
  have a : (0:ℝ) < ↑(lowerExp z+S) := by rw [Int.cast_add]; linarith [scale]
  have f := down ((lowerExp z-S)*S) _ a
  rw [Int.cast_add,Int.cast_mul,Int.cast_sub] at f
  rw [formula]
  apply le_of_mul_le_mul_right _ (add_pos_of_nonneg_of_pos hp scale)
  refine f.trans ?_
  have he : 0 < exp (2*x)+1 := by positivity
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ he]
  linarith only [mul_le_mul_of_nonneg_right l scale.le]

theorem tanh {a : I} {x : ℝ} (h : Fits a x) : Fits (th a) (Real.tanh x) := by
  refine ⟨lower h.1,?_⟩
  have u := lower (z := -a.h) (x := -x) (by rw [Int.cast_neg,neg_mul]; exact neg_le_neg h.2)
  rw [Real.tanh_neg,neg_mul] at u
  change _ ≤ ((-lowerTanh (-a.h) : ℤ) : ℝ)
  rw [Int.cast_neg]
  exact le_neg.mpr u

end Divergence.NumExp
