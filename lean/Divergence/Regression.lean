import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Selected arguments of Theorem 1(ii). All sums are finite.
The scalar H used in the unit calculation holds the residual fixed. -/

namespace Divergence.Regression

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- The loss gap about the affine fit. Orthogonality is needed only
against that fit. Here F is the matrix of unit responses. -/
theorem loss_gap (y fit R : ι → ℝ) (F : ι → J → ℝ) (w : J → ℝ)
    (hR : ∀ i, R i = (∑ j, w j * F i j) - y i)
    (horth : ∑ i, (fit i - y i) * fit i = 0) :
    (∑ i, R i ^ 2) / 2 - (∑ i, (fit i - y i) ^ 2) / 2 =
    (∑ i, (R i - (fit i - y i)) ^ 2) / 2 +
      ∑ j, w j * ∑ i, (fit i - y i) * F i j := by
  have cross : (∑ j, w j * ∑ i, (fit i - y i) * F i j) =
      ∑ i, (fit i - y i) * (R i + y i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [hR i, sub_add_cancel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [cross, ← sub_zero (∑ i, (fit i - y i) * (R i + y i)), ← horth]
  simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The quantitative barrier for the unit inputs from the loss gap. -/
theorem gap_lower_bound (y fit R : ι → ℝ) (F : ι → J → ℝ) (w z : J → ℝ) (c : ℝ)
    (hR : ∀ i, R i = (∑ j, w j * F i j) - y i)
    (horth : ∑ i, (fit i - y i) * fit i = 0)
    (hw : ∀ j, 0 ≤ w j)
    (hF : ∀ j, c * z j ^ 2 ≤ ∑ i, (fit i - y i) * F i j) :
    (∑ i, (R i - (fit i - y i)) ^ 2) / 2 + c * ∑ j, w j * z j ^ 2 ≤
    (∑ i, R i ^ 2) / 2 - (∑ i, (fit i - y i) ^ 2) / 2 := by
  rw [loss_gap y fit R F w hR horth, Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hF j) (hw j)

/-- Differentiate the difference of squares along the two weight
equations. The last hypothesis is the scalar Taylor inequality. -/
theorem unit_growth (w z : ℝ → ℝ) (t H H' c : ℝ)
    (hw : HasDerivAt w (-H) t) (hz : HasDerivAt z (-(w t) * H') t)
    (hw0 : 0 ≤ w t) (h : c * z t ^ 2 ≤ z t * H' - H) :
    HasDerivAt (fun s => (w s ^ 2 - z s ^ 2) / 2) (w t * (z t * H' - H)) t ∧
    c * w t * z t ^ 2 ≤ w t * (z t * H' - H) := by
  constructor
  · convert! ((hw.fun_pow 2).fun_sub (hz.fun_pow 2)).div_const 2 using 1
    norm_num
    ring
  · rw [mul_comm c, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hw0

/-- A critical point in the barrier would force each unit input to
vanish. This contradicts positive total strength. -/
theorem no_critical_point (w z H H' : J → ℝ) (c : ℝ) (hc : 0 < c)
    (hw : ∀ j, 0 < w j) (hT : 0 < ∑ j, w j * z j)
    (h : ∀ j, c * z j ^ 2 ≤ z j * H' j - H j) :
    ¬ (∀ j, H j = 0 ∧ w j * H' j = 0) := by
  intro hcrit
  have zero (j : J) : w j * z j = 0 := by
    have hd := (mul_eq_zero.mp (hcrit j).2).resolve_left (hw j).ne'
    have bound := h j
    rw [hd, (hcrit j).1, mul_zero, sub_zero] at bound
    have hz : z j = 0 := by
      by_contra hne
      exact (not_lt_of_ge bound) (mul_pos hc (sq_pos_of_ne_zero hne))
    rw [hz, mul_zero]
  simp [zero] at hT

/-- On the three data points the affine fit x ↦ x is uniquely optimal.
The intercept is a and the slope is b. -/
theorem three_point_fit (a b : ℝ) :
    ((a - b + 2) ^ 2 + (a - 2) ^ 2 + (a + b) ^ 2) / 2 =
      3 + 3 * a ^ 2 / 2 + (b - 1) ^ 2 := by ring

/-- Residual test for the three points with σ'(0) = σ''(0) = 1/2. -/
theorem three_point_gamma :
    (1 / 2 : ℝ) / (1 / 2) ^ 2 *
    ((-1 - -2) * (-1) ^ 2 + (0 - 2) * 0 ^ 2 + (1 - 0) * 1 ^ 2) = 4 := by
  norm_num

noncomputable def silu (x : ℝ) := x / (1 + Real.exp (-x))

/-- On the shared reciprocal-weight curve, the negative input residual
equals the positive input residual. This removes the apparent pole at s = 0. -/
theorem silu_curve (m s : ℝ) (hm : 0 < m) (hs : s ≠ 0) :
    ((m * (1 / s) * silu (-2 * s / m) + 2) ^ 2 + (m * (1 / s) * silu 0 - 2) ^ 2 +
     (m * (1 / s) * silu (2 * s / m)) ^ 2) / 2 =
      2 + (2 / (1 + Real.exp (-(2 * s / m)))) ^ 2 := by
  have ep := Real.exp_pos (2 * s / m)
  unfold silu
  rw [show -2 * s / m = -(2 * s / m) by ring, neg_neg, Real.exp_neg (2 * s / m)]
  simp only [neg_zero, Real.exp_zero, zero_div, mul_zero]
  field_simp
  ring

/-- The extended loss has derivative Γ/(2m) at zero. -/
theorem silu_slope (m : ℝ) (hm : 0 < m) :
    HasDerivAt (fun s : ℝ => 2 + (2 / (1 + Real.exp (-(2 * s / m)))) ^ 2)
      (2 / m) 0 := by
  have e := ((((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).div_const m).neg.exp).const_add 1
  have f := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).div e (by positivity)).pow 2
  convert! f.const_add (2 : ℝ) using 1
  norm_num
  field_simp
  ring

/-- Every negative reciprocal weight in this explicit example improves
on the value 3 attained at the affine limit. -/
theorem silu_strict_descent (m s : ℝ) (hm : 0 < m) (hs : s < 0) :
    2 + (2 / (1 + Real.exp (-(2 * s / m)))) ^ 2 < 3 := by
  have e : 1 < Real.exp (-(2 * s / m)) := Real.one_lt_exp_iff.mpr
    (neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) hm))
  have r : 2 / (1 + Real.exp (-(2 * s / m))) < 1 :=
    (div_lt_iff₀ (by positivity)).2 (by linarith)
  have p : 0 < 2 / (1 + Real.exp (-(2 * s / m))) := by positivity
  nlinarith

end Divergence.Regression
