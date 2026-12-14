import Divergence.Paired
import Mathlib.Analysis.Matrix.Normed

/-! The pivot test in Appendix B. The columns of W are written in the
orthonormal eigenbasis V. Multiplication by V returns to neuron coordinates.
All matrix norms here are Frobenius norms. -/
open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace Divergence.PairedNeuron
variable {I J : Type} [Fintype I] [Fintype J]

theorem sqnorm (W : Matrix I J ℝ) : ‖W‖^2 = ∑ i, ∑ j, (W i j)^2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs,Real.rpow_two,sq_abs]

theorem rotate [DecidableEq I] (V : Matrix I I ℝ) (ortho : Vᵀ * V = 1) (W : Matrix I J ℝ) :
    ‖V * W‖ = ‖W‖ := by
  have gram (A : Matrix I J ℝ) : ‖A‖^2 = (Aᵀ * A).trace := by
    rw [sqnorm,Finset.sum_comm]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,pow_two]
  have e : ‖V * W‖^2 = ‖W‖^2 := by
    rw [gram,gram W,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᵀ,ortho,Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

/-- Remove the components outside the leading eigenvectors. -/
def keep (S : Set I) [DecidablePred (· ∈ S)] (W : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => if i ∈ S then W i j else 0

variable [DecidableEq I] [DecidableEq J]

theorem leakage (ev : I → ℝ) (d : J → ℝ) (W : Matrix I J ℝ)
    (S : Set I) [DecidablePred (· ∈ S)] (δ : ℝ) (hd : 0 < δ)
    (gap : ∀ i, i ∉ S → ∀ j, δ ≤ d j - ev i) :
    ‖W - keep S W‖ ≤ ‖diagonal ev * W - W * diagonal d‖ / δ := by
  rw [le_div_iff₀ hd]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,sqnorm,sqnorm,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  simp only [Matrix.sub_apply,keep,Matrix.of_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  split
  · simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
    exact sq_nonneg _
  · next h =>
    rw [sub_zero,show ev i * W i j - W i j * d j = -(W i j * (d j - ev i)) by ring,
      neg_sq,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (gap i h j) 2) (sq_nonneg _)

theorem rows (e : J ↪ I) (A : Matrix I J ℝ) :
    ‖A.submatrix e id‖ ≤ ‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [sqnorm,submatrix_apply,id_eq]
  let f := fun i => ∑ j, (A i j)^2
  change ∑ i, f (e i) ≤ ∑ i, f i
  rw [← Finset.sum_image (f := f) (Set.injOn_of_injective e.injective)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pivot (e : J ↪ I) (V : Matrix I I ℝ) (ortho : Vᵀ * V = 1)
    (ev : I → ℝ) (d : J → ℝ) (W : Matrix I J ℝ) (H : Matrix J J ℝ)
    (S : Set I) [DecidablePred (· ∈ S)] (δ : ℝ) (hd : 0 < δ)
    (gap : ∀ i, i ∉ S → ∀ j, δ ≤ d j - ev i)
    (test : ‖1 - H * (V * W).submatrix e id‖ +
      ‖H‖ * (‖diagonal ev * W - W * diagonal d‖ / δ) < 1) :
    IsUnit ((V * keep S W).submatrix e id) := by
  let X := (V * W).submatrix e id
  let Y := (V * keep S W).submatrix e id
  have diff : X - Y = (V * (W - keep S W)).submatrix e id := by
    rw [Matrix.mul_sub]
    rfl
  have small : ‖1 - H * Y‖ < 1 := by
    rw [show 1 - H * Y = 1 - H * X + H * (X-Y) by rw [Matrix.mul_sub]; abel]
    apply lt_of_le_of_lt (norm_add_le _ _)
    apply lt_of_le_of_lt _ test
    refine add_le_add le_rfl ((Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    rw [diff]
    exact (rows e _).trans ((rotate V ortho _).le.trans (leakage ev d W S δ hd gap))
  have hu : IsUnit (H * Y) := by simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one small
  exact isUnit_of_mul_isUnit_right hu

end Divergence.PairedNeuron
