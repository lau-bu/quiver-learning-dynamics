import Divergence.EnlargedRectangle
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Explicit all-width bounds imply the two asymptotic statements. -/
open Real
noncomputable section
namespace Divergence.EnlargedDecay
open EnlargedRectangle
variable {J : Type} [Fintype J] [Nonempty J]

def cost (p q : ℝ) (k : ℕ) := 1 + |log p| + k + |log q|

theorem cost_pos (p q : ℝ) (k : ℕ) : 0 < cost p q k := by unfold cost; positivity

theorem logarithm (J : Type) [Fintype J] [Nonempty J] :
    log (scale J) = - log (Fintype.card J) / 2 := by
  unfold scale
  rw [log_inv,log_sqrt (by positivity),neg_div]

theorem polynomial (J : Type) [Fintype J] [Nonempty J] {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    exp (-cost p q k * Fintype.card J) ≤ p * scale J ^ k * q ^ Fintype.card J := by
  have hs := (sizes J).1
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,logarithm]
  let n := (Fintype.card J : ℝ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (Fintype.card_pos (α := J))
  have hn' : 0 < n := by linarith
  have h : log n ≤ n := by linarith [log_le_sub_one_of_pos hn']
  have hk : 0 ≤ (k:ℝ) := by positivity
  unfold cost
  nlinarith only [mul_le_mul_of_nonneg_left h hk, neg_le_abs (log p),
    le_mul_of_one_le_right (abs_nonneg (log p)) hn,
    mul_le_mul_of_nonneg_left (neg_le_abs (log q)) hn'.le,hn',mul_nonneg hk hn'.le]

theorem mixed {p q P : ℝ} (hp : 0 < p) (hq : 0 < q) (k : ℕ)
    (lo : p * scale J ^ k * (q*scale J) ^ Fintype.card J ≤ P)
    (hi : P ≤ (2*scale J) ^ Fintype.card J) :
    0 < P ∧ |log P + (Fintype.card J : ℝ)*log (Fintype.card J)/2| ≤
      (cost p q k + |log 2|)*Fintype.card J := by
  have hs := (sizes J).1
  have hp' : 0 < P := lt_of_lt_of_le (by positivity) lo
  have hlo := mul_le_mul_of_nonneg_right (polynomial J hp hq k)
    (pow_nonneg hs.le (Fintype.card J))
  rw [mul_pow,← mul_assoc] at lo
  have low := Real.log_le_log (by positivity) (hlo.trans lo)
  have high := Real.log_le_log hp' hi
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow,logarithm] at low
  rw [log_pow,log_mul (by positivity) (by positivity),logarithm] at high
  have hn : 0 ≤ (Fintype.card J : ℝ) := by positivity
  refine ⟨hp',abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [low,mul_nonneg (abs_nonneg (log 2)) hn]
  · linarith only [high,mul_le_mul_of_nonneg_right (le_abs_self (log 2)) hn,
      mul_nonneg (cost_pos p q k).le hn]

theorem ratios (J : Type) [Fintype J] [Nonempty J] {s c C : ℝ}
    (hs : 0 < s) (hc : 0 < c) (_hC : 0 < C)
    (hlo : c ≤ Fintype.card J * s^2) (hhi : Fintype.card J * s^2 ≤ C) :
    (Real.sqrt C)⁻¹ ≤ scale J/s ∧ scale J/s ≤ (Real.sqrt c)⁻¹ := by
  have hn : 0 < (Fintype.card J : ℝ) := by positivity
  have he : scale J/s = (Real.sqrt ((Fintype.card J : ℝ)*s^2))⁻¹ := by
    rw [Real.sqrt_mul hn.le,Real.sqrt_sq hs.le,scale,mul_inv,div_eq_mul_inv]
  rw [he]
  constructor
  · simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt hhi)
  · simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt hlo)

end Divergence.EnlargedDecay
