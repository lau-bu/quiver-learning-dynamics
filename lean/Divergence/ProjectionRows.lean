import Divergence.ProjectionRoot

/-! Recovering the normalized covariance from the actual fitting rows.
The coefficient a is the weight of one row, usually 1/N. -/
open Matrix Filter Topology
noncomputable section
namespace Divergence.ProjectionRows
open Divergence.ProjectionDraw Divergence.ProjectionFormula

variable {N V I J L H : Type} [Fintype N] [Fintype V] [Fintype I] [Fintype J]

def row (T : Matrix N V ℝ) (a : ℝ) (A : Frame V I J) (n : N) (i : Columns I J) : ℝ :=
  (T * A) n i / Real.sqrt (safe (variance (covariance T a) A)).val

theorem moment (T : Matrix N V ℝ) (a : ℝ) (A : Frame V I J) (i j : Columns I J) :
    W (covariance T a) A i j = ∑ n, a * row T a A n i * row T a A n j := by
  let c := (safe (variance (covariance T a) A)).val
  have hc : 0 < c := (safe _).property
  have he : Aᵀ * covariance T a * A = a • ((T * A)ᵀ * (T * A)) := by
    simp only [covariance,Matrix.mul_smul,Matrix.smul_mul,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [W,he,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  change a * ((T * A) n i * (T * A) n j) / c =
    a * ((T * A) n i / Real.sqrt c) * ((T * A) n j / Real.sqrt c)
  rw [mul_assoc a (_ / _) _,div_mul_div_comm,Real.mul_self_sqrt hc.le]
  ring

variable [Fintype L] [Fintype H]

theorem swap (f : L → H → N → ℝ) :
    ∑ i, ∑ j, ∑ n, f i j n = ∑ n, ∑ i, ∑ j, f i j n := by
  rw [Finset.sum_comm (f := fun n i => ∑ j, f i j n)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem bilinear (a d : ℝ) (X : N → L → ℝ) (Y : N → H → ℝ) (u : L → ℝ) (b : H → ℝ) :
    (∑ i, ∑ j, d * u i * b j * (∑ n, a * X n i * Y n j)) =
      ∑ n, a * (d * (∑ i, u i * X n i) * (∑ j, b j * Y n j)) := by
  simp only [Finset.mul_sum]
  rw [swap]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Squared error for a prediction z w along a unit vector w. -/
theorem error (x w : L → ℝ) (z : ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    (∑ i, (x i - z * w i)^2) = (∑ i, x i ^ 2) - 2 * z * (∑ i, w i * x i) + z^2 := by
  calc
    _ = ∑ i, (x i ^ 2 - 2 * z * (w i * x i) + z^2 * w i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hw,mul_one]

end Divergence.ProjectionRows
