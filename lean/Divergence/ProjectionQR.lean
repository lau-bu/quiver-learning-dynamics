import Divergence.ProjectionSchmidt
import Divergence.Projection
import Divergence.PairedMatrix

/-! The thin QR factors in the order of the column index.
The left factor consists of normalized Gram-Schmidt columns. -/
open Matrix InnerProductSpace Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
namespace Divergence.ProjectionQR
open Divergence.ProjectionSchmidt
variable {V L : Type} [Fintype V] [Fintype L]
  [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L]

def columns (x : V × L → ℝ) (i : L) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun v => x (v,i))

def frame (x : V × L → ℝ) : Matrix V L ℝ :=
  Matrix.of fun v i => gramSchmidtNormed ℝ (columns x) i v

def Full (x : V × L → ℝ) := LinearIndependent ℝ (columns x)

omit [Fintype V] [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L] in
theorem independent {x : V × L → ℝ} : Full x ↔ Function.Injective (Projection.data x).mulVec := by
  rw [Matrix.mulVec_injective_iff]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : V => ℝ)
  constructor
  · intro h
    exact LinearIndependent.map' (f := e.toLinearEquiv.toLinearMap) h (LinearMap.ker_eq_bot.mpr e.injective)
  · intro h
    exact LinearIndependent.map' (f := e.symm.toLinearEquiv.toLinearMap) h (LinearMap.ker_eq_bot.mpr e.symm.injective)

omit [LocallyFiniteOrderBot L] [WellFoundedLT L] in
theorem of_rank (S : Matrix V V ℝ) {x : V × L → ℝ}
    (hr : (Projection.joint S (Projection.data x)).rank = 2 * Fintype.card L) : Full x := by
  have hu : IsUnit ((Projection.joint S (Projection.data x))ᵀ *
      Projection.joint S (Projection.data x)).det :=
    (Projection.gram_iff _).mpr (by rw [Fintype.card_sum,← two_mul]; exact hr)
  have hi : Function.Injective (Projection.joint S (Projection.data x)).mulVec := by
    intro v w hv
    have h := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
    apply h
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hv]
  apply independent.mpr
  rw [Matrix.mulVec_injective_iff] at hi ⊢
  exact hi.comp Sum.inl Sum.inl_injective

omit [Fintype L] in
theorem orthogonal {x : V × L → ℝ} (h : Full x) : (frame x)ᵀ * frame x = 1 := by
  have ho := gramSchmidtNormed_orthonormal (𝕜 := ℝ) h
  ext i j
  have he : ⟪gramSchmidtNormed ℝ (columns x) j,gramSchmidtNormed ℝ (columns x) i⟫ =
      (1 : Matrix L L ℝ) i j := by
    by_cases e : j = i
    · subst j
      simp [ho.1 i]
    · rw [ho.inner_eq_zero e,Matrix.one_apply_ne (Ne.symm e)]
  simpa [EuclideanSpace.inner_eq_star_dotProduct,frame,Matrix.mul_apply,dotProduct] using he

theorem span (x : V × L → ℝ) :
    (frame x).mulVecLin.range = (Projection.data x).mulVecLin.range := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V => ℝ)).toLinearEquiv.toLinearMap
  have he := (span_gramSchmidtNormed_range (𝕜 := ℝ) (columns x)).trans
    (span_gramSchmidt ℝ (columns x))
  have hh := congrArg (Submodule.map e) he
  rw [Submodule.map_span,Submodule.map_span,← range_comp,← range_comp] at hh
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  exact hh

theorem factor {x : V × L → ℝ} (h : Full x) :
    ∃ R : Matrix L L ℝ, Projection.data x = frame x * R ∧ IsUnit R.det := by
  have hm (i : L) : (Projection.data x).col i ∈ (frame x).mulVecLin.range := by
    rw [span,Matrix.range_mulVecLin]
    exact Submodule.subset_span (mem_range_self i)
  choose r hr using hm
  let R := Matrix.of (fun i j => r j i)
  have he : Projection.data x = frame x * R := by
    ext i j
    exact congrFun (hr j).symm i
  refine ⟨R,he,(Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)⟩
  intro u v huv
  apply independent.mp h
  rw [he,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,huv]

theorem smooth {x : V × L → ℝ} (h : Full x) : ContDiffAt ℝ 2 frame x := by
  have hc (i : L) : ContDiffAt ℝ 2 (fun y : V × L → ℝ => columns y i) x := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V => ℝ)).symm
    exact e.contDiff.contDiffAt.comp (f := fun y v => y (v,i)) x
      (contDiffAt_pi.mpr (fun v => (ContinuousLinearMap.proj (v,i) : (V × L → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt))
  apply PairedMatrix.cmat
  intro v i
  exact (EuclideanSpace.proj v).contDiff.contDiffAt.comp x (smooth_normal hc h i)

omit [Fintype L] in
theorem coefficient (x : V × L → ℝ) (i j : L) :
    ((frame x)ᵀ * Projection.data x) j i =
      ⟪gramSchmidtNormed ℝ (columns x) j,columns x i⟫ := by
  rw [real_inner_comm]
  simp [frame,EuclideanSpace.inner_eq_star_dotProduct,columns,Projection.data,
    Matrix.mul_apply,dotProduct]

omit [Fintype L] in
theorem triangular (x : V × L → ℝ) {i j : L} (h : i < j) :
    ((frame x)ᵀ * Projection.data x) j i = 0 := by
  rw [coefficient,gramSchmidtNormed,real_inner_smul_left,gramSchmidt_inv_triangular (𝕜 := ℝ) (columns x) h,mul_zero]

omit [Fintype L] in
theorem diagonal {x : V × L → ℝ} (h : Full x) (i : L) :
    0 < ((frame x)ᵀ * Projection.data x) i i := by
  let f := columns x
  let g := gramSchmidt ℝ f
  have hr : ⟪g i, f i⟫ = ‖g i‖^2 := by
    conv_lhs => rhs; rw [gramSchmidt_def'' ℝ f i]
    rw [inner_add_right,inner_sum,Finset.sum_eq_zero]
    · exact (add_zero _).trans (real_inner_self_eq_norm_sq _)
    · intro j hj
      rw [real_inner_smul_right]
      have hji := Finset.mem_Iio.mp hj
      rw [show ⟪g i,gramSchmidt ℝ f j⟫ = 0 from gramSchmidt_orthogonal ℝ f hji.ne',mul_zero]
  have hp : 0 < ‖g i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i h)
  rw [coefficient,gramSchmidtNormed,real_inner_smul_left]
  change 0 < ‖g i‖⁻¹ * ⟪g i,f i⟫
  rw [hr]
  exact mul_pos (inv_pos.mpr hp) (sq_pos_of_pos hp)

/-- The unique triangular coefficients for the constructed orthonormal
factor. The preceding lemmas give upper triangularity and positive diagonal. -/
theorem reconstruction {x : V × L → ℝ} (h : Full x) :
    frame x * ((frame x)ᵀ * Projection.data x) = Projection.data x := by
  obtain ⟨R,he,_⟩ := factor h
  rw [he,← Matrix.mul_assoc (frame x)ᵀ,orthogonal h,Matrix.one_mul]

end Divergence.ProjectionQR
