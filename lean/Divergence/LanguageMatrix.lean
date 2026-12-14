import Divergence.LanguageBall
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Lower Hessian bounds from the diagonal and absolute off-diagonal
entries in each row. The estimate is proved by pairing symmetric terms
in the quadratic form. -/
open Metric Set
noncomputable section
namespace Divergence.LanguageMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

def signed (A : ι → ι → ℝ) (i j : ι) := if i = j then A i i else -|A i j|

omit [Fintype ι] in
private theorem entry (A : ι → ι → ℝ) (x : ι → ℝ) (i j : ι) :
    signed A i j * (x i ^ 2 + x j ^ 2) / 2 ≤ A i j * x i * x j := by
  by_cases h : i = j
  · subst j
    rw [signed,if_pos rfl]
    exact le_of_eq (by ring)
  rw [signed,if_neg h]
  rcases le_total 0 (A i j) with p|p
  · rw [abs_of_nonneg p]
    linarith only [mul_nonneg p (sq_nonneg (x i + x j))]
  · rw [abs_of_nonpos p]
    linarith only [mul_nonpos_of_nonpos_of_nonneg p (sq_nonneg (x i - x j))]

/-- The row sum of the signed entries equals the diagonal entry
minus the sum of absolute values of all other entries. -/
theorem rows (A : ι → ι → ℝ) (i : ι) :
    ∑ j, signed A i j = A i i - ∑ j ∈ Finset.univ.erase i, |A i j| := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · exact if_pos rfl
  · exact Finset.sum_congr rfl fun _ hj => if_neg (Finset.mem_erase.mp hj).1.symm

theorem lower (A : ι → ι → ℝ) (sym : ∀ i j, A i j = A j i) {m : ℝ}
    (diag : ∀ i, m ≤ A i i - ∑ j ∈ Finset.univ.erase i, |A i j|) (x : ι → ℝ) :
    m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, A i j * x i * x j := by
  have swap : (∑ i, ∑ j, signed A i j * x j ^ 2) =
      ∑ i, ∑ j, signed A i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j; rfl
    · simp only [signed,if_neg h,if_neg (Ne.symm h),sym j i]
  calc
    _ ≤ ∑ i, (∑ j, signed A i j) * x i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [rows]
      exact mul_le_mul_of_nonneg_right (diag i) (sq_nonneg _)
    _ = ∑ i, ∑ j, signed A i j * (x i ^ 2 + x j ^ 2) / 2 := by
      simp only [Finset.sum_mul,mul_add,← Finset.sum_div,Finset.sum_add_distrib,swap]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry A x i j

def e (i : ι) : E := EuclideanSpace.single i 1

/-- Hessian entries in the standard orthonormal basis. -/
def matrix (W : E → ℝ) (x : E) (i j : ι) :=
  fderiv ℝ (fderiv ℝ W) x (e i) (e j)

theorem quadratic (A : E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    A v v = ∑ i, ∑ j, A (e i) (e j) * v i * v j := by
  have expand : v = ∑ i, v i • e i := by
    ext k
    simp [e,EuclideanSpace.single,Pi.single_apply]
  conv_lhs => rw [expand]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem curvature {W : E → ℝ} (h : ContDiff ℝ 2 W) {r m : ℝ}
    (diag : ∀ x ∈ closedBall 0 r, ∀ i, m ≤ matrix W x i i -
      ∑ j ∈ Finset.univ.erase i, |matrix W x i j|) : LanguageBall.Curvature W r m := by
  intro x hx v
  rw [EuclideanSpace.real_norm_sq_eq,quadratic]
  have sym : IsSymmSndFDerivAt ℝ W x := h.contDiffAt.isSymmSndFDerivAt (by simp)
  exact lower (matrix W x) (fun i j => sym (e i) (e j)) (diag x hx) v

end Divergence.LanguageMatrix
