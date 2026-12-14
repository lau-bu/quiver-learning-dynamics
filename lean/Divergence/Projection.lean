import Divergence.PairedMatrix
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Block

open MeasureTheory Filter Set Matrix Polynomial
open scoped BigOperators Matrix
noncomputable section
namespace Divergence.Projection
section Measure
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every line through a nonzero witness meets the exceptional set only
finitely often. Exchange the direction and scalar variables using Fubini,
then undo the resulting translation and nonzero dilation. -/
theorem line_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : Continuous f) {x : E}
    (pol : ∀ y : E, ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = f (x + t • y)) (hx : f x ≠ 0) :
    ∀ᵐ y ∂μ, f y ≠ 0 := by
  have along (y : E) : ∀ᵐ t : ℝ, f (x + t • y) ≠ 0 := by
    obtain ⟨p, hp⟩ := pol y
    have hne : p ≠ 0 := by
      intro h
      exact hx (by simpa [h] using (hp 0).symm)
    rw [ae_iff]
    apply Set.Finite.measure_zero
    apply (Polynomial.finite_setOfPred_isRoot hne).subset
    intro t ht
    change p.eval t = 0
    rw [hp]
    exact not_not.mp ht
  have meas : MeasurableSet {z : E × ℝ | f (x + z.2 • z.1) ≠ 0} :=
    (isOpen_ne_fun (hf.comp (continuous_const.add (continuous_snd.smul continuous_fst)))
      continuous_const).measurableSet
  have almost : ∀ᵐ t : ℝ, ∀ᵐ y ∂μ, f (x + t • y) ≠ 0 :=
    (Measure.ae_ae_comm (p := fun y t => f (x + t • y) ≠ 0) meas).mp
      (Eventually.of_forall along)
  obtain ⟨t, ht, hn⟩ := (almost.and (volume.ae_ne 0)).exists
  have hh := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hn)).ae ht
  have h := (quasiMeasurePreserving_add_left μ (-x)).ae hh
  filter_upwards [h] with y hy
  simpa [smul_smul, hn] using hy



end Measure

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]

/-- Horizontal concatenation [A, SA]. -/
def joint (S : Matrix I I ℝ) (A : Matrix I J ℝ) : Matrix I (J ⊕ J) ℝ :=
  Matrix.of fun i => Sum.elim (A i) ((S * A) i)

def data (x : I × J → ℝ) := Matrix.of fun i j => x (i,j)

theorem gram_iff (A : Matrix I J ℝ) :
    IsUnit (Aᵀ * A).det ↔ A.rank = Fintype.card J := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Aᵀ * A).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self,LinearMap.ker_eq_bot]
  change Function.Injective A.mulVec ↔ _
  rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span,
    Matrix.rank_eq_finrank_span_cols, Set.finrank,eq_comm]

private theorem line_gram (B D : Matrix I J ℝ) :
    ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = ((B + t • D)ᵀ * (B + t • D)).det := by
  let R : Matrix I J ℝ[X] := Matrix.of fun i j => C (B i j) + X * C (D i j)
  refine ⟨(Rᵀ * R).det, fun t => ?_⟩
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.eval t ((Rᵀ * R) i j) = _
  simp only [R, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul,eval_finsetSum,eval_mul,eval_C,eval_add,eval_X]

omit [DecidableEq J] [Fintype J] in
private theorem joint_affine (S : Matrix I I ℝ) (x y : I × J → ℝ) (t : ℝ) :
    joint S (data (x + t • y)) = joint S (data x) + t • joint S (data y) := by
  have eq : data (x + t • y) = data x + t • data y := rfl
  rw [eq]
  ext i j
  cases j <;> simp [joint, Matrix.mul_add,Matrix.mul_smul]

/-- A full rank witness makes the rank condition almost sure before QR.
The drawing law may be any measure with a density in all entries. -/
theorem rank_ae (S : Matrix I I ℝ) (E : Matrix I J ℝ)
    (he : (joint S E).rank = 2 * Fintype.card J)
    (μ : Measure (I × J → ℝ)) (hμ : μ ≪ volume) :
    ∀ᵐ x ∂μ, (joint S (data x)).rank = 2 * Fintype.card J := by
  let B := fun x : I × J → ℝ => joint S (data x)
  have hc : Continuous B := by
    apply continuous_matrix
    intro i j
    cases j <;> simp only [B,joint,data, Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,Matrix.mul_apply]
    all_goals fun_prop
  let v := fun p : I × J => E p.1 p.2
  have hn : ((B v)ᵀ * B v).det ≠ 0 := by
    apply IsUnit.ne_zero
    apply (gram_iff _).mpr
    have hE : data v = E := by ext i j; rfl
    unfold B
    rw [hE,Fintype.card_sum,← two_mul]
    exact he
  have ha : ∀ᵐ x ∂volume, ((B x)ᵀ * B x).det ≠ 0 := by
    refine line_ae volume ((hc.matrix_transpose.matrix_mul hc).matrix_det) ?_ hn
    intro y
    obtain ⟨p,hp⟩ := line_gram (B v) (B y)
    exact ⟨p,fun t => by rw [hp]; unfold B; rw [joint_affine]⟩
  filter_upwards [ha.filter_mono (Measure.ae_mono' hμ)] with x hx
  simpa only [Fintype.card_sum,← two_mul] using
    (gram_iff _).mp (isUnit_iff_ne_zero.mpr hx)

/-- The QR triangular factor acts on both blocks by the same invertible
basis change. Neither triangularity nor a sign convention is required. -/
theorem change (S : Matrix I I ℝ) (A : Matrix I J ℝ) (R : Matrix J J ℝ)
    (hr : IsUnit R.det) : (joint S (A * R)).rank = (joint S A).rank := by
  let T : Matrix (J ⊕ J) (J ⊕ J) ℝ := Matrix.fromBlocks R 0 0 R
  have ht : IsUnit T.det := by unfold T;rw [det_fromBlocks_zero₂₁];exact hr.mul hr
  have eq : joint S (A * R) = joint S A * T := by
    rw [joint,← Matrix.mul_assoc]
    ext i j
    cases j <;> simp [joint,T,Matrix.mul_apply,Fintype.sum_sum_type]
  rw [eq,rank_mul_eq_left_of_isUnit_det T _ ht]

theorem qr_rank (S : Matrix I I ℝ) (E : Matrix I J ℝ)
    (he : (joint S E).rank = 2 * Fintype.card J)
    (μ : Measure (I × J → ℝ)) (hμ : μ ≪ volume) :
    ∀ᵐ x ∂μ, ∀ (A : Matrix I J ℝ) (R : Matrix J J ℝ), data x = A * R →
      IsUnit R.det → (joint S A).rank = 2 * Fintype.card J := by
  filter_upwards [rank_ae S E he μ hμ] with x hx
  intro A R h hr
  rwa [h,change S A R hr] at hx

omit [Fintype K] in
theorem lifting (S : Matrix I I ℝ) (A : Matrix I J ℝ)
    (he : (joint S A).rank = 2 * Fintype.card J) (U V : Matrix J K ℝ) :
    ∃ D : Matrix I K ℝ, Aᵀ * D = U ∧ (S * A)ᵀ * D = V := by
  let B := joint S A
  let W : Matrix (J ⊕ J) K ℝ := Matrix.of (Sum.elim U V)
  have hu : IsUnit (Bᵀ * B).det :=
    (gram_iff _).mpr (by simpa only [Fintype.card_sum,← two_mul] using he)
  let D := B * (Bᵀ * B)⁻¹ * W
  have h : Bᵀ * D = W := by
    unfold D
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]
  refine ⟨D,?_,?_⟩
  · ext i j; exact congrArg (fun M => M (.inl i) j) h
  · ext i j; exact congrArg (fun M => M (.inr i) j) h

end Divergence.Projection
