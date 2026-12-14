import Divergence.Projection

/-! Positivity and inversion of the normalization of projected covariances. -/
open Matrix
noncomputable section
namespace Divergence.ProjectionScale

variable {N I J : Type} [Fintype N] [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]

/-- A full joint rank precludes vanishing empirical variance.
The coefficient a is the reciprocal sample size. -/
theorem positive (T : Matrix N I ℝ) {a : ℝ} (ha : 0 < a) (A : Matrix I J ℝ)
    (he : (Projection.joint (a • (Tᵀ * T)) A).rank = 2 * Fintype.card J) :
    0 < (Aᵀ * (a • (Tᵀ * T)) * A).trace / Fintype.card J := by
  obtain ⟨D,_,hd⟩ := Projection.lifting _ _ he (0 : Matrix J J ℝ) 1
  have hn : T * A ≠ 0 := by
    intro h
    rw [Matrix.smul_mul, Matrix.mul_assoc,h,Matrix.mul_zero,smul_zero,
      Matrix.transpose_zero,Matrix.zero_mul] at hd
    exact zero_ne_one hd
  have hx : ∃ i j, (T * A) i j ≠ 0 := by
    by_contra! h
    exact hn (by ext i j; exact h i j)
  obtain ⟨i,j,hij⟩ := hx
  have ht : 0 < ((T * A)ᵀ * (T * A)).trace := by
    change 0 < ∑ j, ((T * A)ᵀ * (T * A)) j j
    simp only [Matrix.mul_apply (M := (T * A)ᵀ),Matrix.transpose_apply]
    apply Finset.sum_pos'
    · intro k _
      exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    · refine ⟨j,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ?_⟩
      exact ⟨i,Finset.mem_univ _,mul_self_pos.mpr hij⟩
  have h : Aᵀ * (a • (Tᵀ * T)) * A = a • ((T * A)ᵀ * (T * A)) := by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [h,Matrix.trace_smul,smul_eq_mul]
  exact div_pos (mul_pos ha ht) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Given the other diagonal entries' sum k, the last raw diagonal
is recovered from the scale. Every other raw coefficient y is
recovered from its normalized value by multiplication. -/
theorem recover {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (k d y : ℝ) (h : s = (k + d) / r) :
    r * s - k = d ∧ s * (y / s) = y := by
  constructor
  · rw [h]
    field_simp
    ring
  · field_simp

end Divergence.ProjectionScale
