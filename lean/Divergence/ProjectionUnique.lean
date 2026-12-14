import Divergence.ProjectionQR
import Mathlib.Tactic.FieldSimp

/-! Uniqueness of the thin QR decomposition with positive diagonal.
The input columns are recovered by an upper triangular change of an
orthonormal system. Gram-Schmidt cancels the earlier columns exactly. -/
open InnerProductSpace Matrix Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ProjectionUnique
open Divergence.ProjectionQR Divergence.ProjectionSchmidt

variable {V L : Type} [Fintype V] [Fintype L]
  [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L]

def col (Q : Matrix V L ℝ) (i : L) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (Q.col i)

def raw (Q : Matrix V L ℝ) (R : Matrix L L ℝ) (p : V × L) := (Q * R) p.1 p.2

def triangular (R : Matrix L L ℝ) : Prop :=
  (∀ i j, i < j → R j i = 0) ∧ ∀ i, 0 < R i i

omit [Fintype L] [LocallyFiniteOrderBot L] [WellFoundedLT L] in
theorem unit {Q : Matrix V L ℝ} (hq : Qᵀ * Q = 1) (i : L) : ‖col Q i‖ = 1 := by
  have ht : ⟪col Q i,col Q i⟫ = (Qᵀ * Q) i i := by
    simp only [col,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Matrix.mul_apply,Matrix.transpose_apply,Matrix.col]
  rw [hq,Matrix.one_apply_eq,real_inner_self_eq_norm_sq] at ht
  nlinarith [norm_nonneg (col Q i)]

omit [LocallyFiniteOrderBot L] [WellFoundedLT L] in
theorem component {Q : Matrix V L ℝ} (hq : Qᵀ * Q = 1) (R : Matrix L L ℝ) (i j : L) :
    ⟪col Q j,columns (raw Q R) i⟫ = R j i := by
  have h : Qᵀ * (Q * R) = R := by rw [← Matrix.mul_assoc,hq,Matrix.one_mul]
  conv_rhs => rw [← h]
  rw [real_inner_comm]
  simp only [col,columns,raw,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,dotProduct,Matrix.mul_apply,Matrix.transpose_apply,Matrix.col]

omit [Fintype V] [WellFoundedLT L] in
theorem split (Q : Matrix V L ℝ) {R : Matrix L L ℝ} (hr : triangular R) (i : L) :
    columns (raw Q R) i = R i i • col Q i + ∑ j ∈ Finset.Iio i, R j i • col Q j := by
  have hx : columns (raw Q R) i = ∑ j, R j i • col Q j := by
    ext v
    simp [columns,raw,Matrix.mul_apply,col,mul_comm]
  rw [hx,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  refine (Finset.sum_subset (s₁ := Finset.Iio i) (s₂ := Finset.univ.erase i) ?_ ?_).symm
  · intro j hj
    exact Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hj).ne,Finset.mem_univ _⟩
  · intro j hj hn
    have h := lt_of_le_of_ne (not_lt.mp (mt Finset.mem_Iio.mpr hn)) (Finset.mem_erase.mp hj).1.symm
    rw [hr.1 _ _ h,zero_smul]

theorem residual {Q : Matrix V L ℝ} (hq : Qᵀ * Q = 1) {R : Matrix L L ℝ}
    (hr : triangular R) (i : L) :
    gramSchmidt ℝ (columns (raw Q R)) i = R i i • col Q i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [ProjectionSchmidt.step,sub_eq_iff_eq_add]
    refine (split Q hr i).trans ?_
    apply congrArg (R i i • col Q i + ·)
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih j (Finset.mem_Iio.mp hj),real_inner_smul_left,component hq,norm_smul,
      unit hq,mul_one,Real.norm_eq_abs,abs_of_pos (hr.2 j),smul_smul]
    congr 1
    have h := (hr.2 j).ne'
    field_simp

theorem unique {Q : Matrix V L ℝ} (hq : Qᵀ * Q = 1) {R : Matrix L L ℝ}
    (hr : triangular R) : frame (raw Q R) = Q := by
  ext v i
  have he : gramSchmidtNormed ℝ (columns (raw Q R)) i = col Q i := by
    rw [gramSchmidtNormed,residual hq hr,norm_smul,unit hq,Real.norm_eq_abs,
      abs_of_pos (hr.2 i),mul_one]
    change (R i i)⁻¹ • R i i • col Q i = col Q i
    exact inv_smul_smul₀ (hr.2 i).ne' _
  exact congrArg (fun y : EuclideanSpace ℝ V => y v) he

end Divergence.ProjectionUnique
