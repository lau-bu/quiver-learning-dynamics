import Divergence.Paired
open Matrix Filter Topology Divergence.PairedMatrix Divergence.PairedChart
open scoped Matrix.Norms.L2Operator ContDiff RealInnerProductSpace
noncomputable section
namespace Divergence.MatrixChanceGradient
set_option maxHeartbeats 1000000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]


def normal (a : Axes I J) (x : Weights J) := a.Nᵀ - proj (graph a x) * a.Nᵀ
def dual (a : Axes I J) (x : Weights J) :=
  ((graph a x)ᵀ * graph a x)⁻¹ * (graph a x)ᵀ

/-- Projector derivative along an arbitrary matrix variation. -/
theorem differential (a : Axes I J) (x v : Weights J) :
    let W := normal a x * unpack v * dual a x
    HasDerivAt (fun t : ℝ => proj (graph a (x + t • v)))
      (W + Wᵀ) 0 := by
  intro T
  let Q := proj (graph a x)
  let g := fun t : ℝ => graph a (x + t • v)
  let A := graph a x
  have hz : g 0 = A := by simp [g,A]
  have hv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hg : HasDerivAt g (a.Nᵀ * unpack v) 0 := by
    have dd := (unpack (J:=J)).hasFDerivAt.comp_hasDerivAt 0 hv
    have hm := dmul (hasDerivAt_const (0:ℝ) a.Nᵀ) dd
    simpa only [Matrix.zero_mul,zero_add,Function.comp_def,g,graph] using hm.const_add a.Pᵀ
  have hgram : IsUnit ((g 0)ᵀ * g 0).det := graph_gram a _
  let W := fun t => proj (g t)
  obtain ⟨B,hB⟩ : ∃ B, HasDerivAt W B 0 := by
    exact ⟨_,((proj_smooth hgram).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hg⟩
  have w0 : W 0 = Q := by change proj (g 0) = _; rw [hz]
  have hBt : Bᵀ = B := by
    have hh : HasDerivAt (fun t => (W t)ᵀ) Bᵀ 0 := dmat fun i j => dentry hB j i
    exact (hh.congr_of_eventuallyEq (f₁ := W)
      (Filter.Eventually.of_forall fun _ => (proj_symm _).symm)).unique hB
  have aa := dmul hB hg
  have ag : B * A + Q * (a.Nᵀ * unpack v) = a.Nᵀ * unpack v := by
    rw [hz,w0] at aa
    exact aa.unique (hg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => proj_frame (graph_gram a _)))
  have ba : B * A = normal a x * unpack v := by
    rw [normal,Matrix.sub_mul, Matrix.mul_assoc Q a.Nᵀ]
    exact eq_sub_of_add_eq ag
  have bq : B * Q = T := by
    change B * (A * (Aᵀ * A)⁻¹ * Aᵀ) = normal a x * unpack v * ((Aᵀ * A)⁻¹ * Aᵀ)
    simp only [← Matrix.mul_assoc,ba]
  have qb := congrArg Matrix.transpose bq
  have qt : Qᵀ = Q := proj_symm _
  simp only [transpose_mul,qt,hBt] at qb
  have hh := dmul hB hB
  rw [w0,bq,qb] at hh
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ =>
    (proj_sq (graph_gram a _)).symm)


theorem entry (a : Axes I J) (x : Weights J) (ev : I → ℝ) (d : ℝ) (l j : J) :
    gradient (loss a ev d) x (l,j) =
      (∑ i, ev i * (0 - 2 * (normal a x i l * dual a x j i))) / d := by
  let v : Weights J := EuclideanSpace.single (l,j) 1
  have vv : unpack v = Matrix.single l j 1 := by
    ext u w
    change v (u,w) = _
    simp [v,EuclideanSpace.single,PiLp.single_apply,Matrix.single_apply,eq_comm]
  let W := normal a x * unpack v * dual a x
  have diag (i : I) : (W + Wᵀ) i i = 2 * (normal a x i l * dual a x j i) := by
    rw [Matrix.add_apply,Matrix.transpose_apply,← two_mul]
    unfold W
    rw [vv,Matrix.mul_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
      mul_single_apply_same,mul_one]
    intro k _ h
    rw [mul_single_apply_of_ne _ _ _ _ _ h,zero_mul]
  have hh := differential a x v
  have df : HasDerivAt (fun t : ℝ => loss a ev d (x + t • v))
      ((∑ i, ev i * (0 - 2 * (normal a x i l * dual a x j i))) / d) 0 := by
    simp only [← diag]
    exact (HasDerivAt.fun_sum fun i _ =>
      (((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (dentry hh i i)).const_mul (ev i))).div_const d
  have ht : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have gg := ((loss_smooth a ev d).differentiable (by decide) (x + (0:ℝ) • v)).hasGradientAt
  have ge := gg.hasFDerivAt.comp_hasDerivAt 0 ht
  have eq := ge.unique df
  simpa only [zero_smul,add_zero,InnerProductSpace.toDual_apply_apply,v,
    EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul] using eq

def lift : EuclideanSpace ℝ J →L[ℝ] Weights J :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => pack (Matrix.diagonal fun i => z i)
      map_add' := by
        intro z w
        exact (congrArg pack (Matrix.diagonal_add (fun i => z i) (fun i => w i)).symm).trans
          (map_add pack _ _)
      map_smul' := by
        intro t z
        exact (congrArg pack (Matrix.diagonal_smul t (fun i => z i))).trans (map_smul pack _ _) }

variable (a : Axes I J) (z : EuclideanSpace ℝ J)

theorem gram : (graph a (lift z))ᵀ * graph a (lift z) =
    Matrix.diagonal (fun j => 1 + z j ^ 2) := by
  have np : a.N * a.Pᵀ = 0 := by simpa using congrArg Matrix.transpose a.pn
  have uz : unpack (lift z) = Matrix.diagonal (fun i => z i) := rfl
  rw [graph,uz,transpose_add,transpose_mul,transpose_transpose,transpose_transpose,
    diagonal_transpose, Matrix.add_mul,Matrix.mul_add,a.pp,← Matrix.mul_assoc a.P,a.pn,
    Matrix.zero_mul,add_zero,Matrix.mul_add,Matrix.mul_assoc _ a.N a.Pᵀ,np,Matrix.mul_zero,
    zero_add,Matrix.mul_assoc,← Matrix.mul_assoc a.N,a.nn,Matrix.one_mul]
  ext i j
  by_cases he : i = j
  · subst j; simp [pow_two]
  · simp [Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he]

theorem col (i : I) (j : J) :
    graph a (lift z) i j = a.P j i + a.N j i * z j := by
  change (a.Pᵀ + a.Nᵀ * Matrix.diagonal (fun i => z i)) i j = _
  rw [Matrix.add_apply,Matrix.mul_diagonal,transpose_apply,transpose_apply]

theorem inv : ((graph a (lift z))ᵀ * graph a (lift z))⁻¹ =
    Matrix.diagonal (fun j => (1+z j ^ 2)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [gram]
  ext i j
  by_cases he : i = j
  · subst j; simp [mul_inv_cancel₀ (show 1 + z i ^ 2 ≠ 0 by positivity)]
  · simp [Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he]

theorem dual_entry (i : I) (j : J) :
    dual a (lift z) j i = (a.P j i + a.N j i * z j) / (1 + z j^2) := by
  rw [dual,inv,Matrix.diagonal_mul,transpose_apply,col]
  simp [div_eq_inv_mul]

theorem normal_entry (i : I) (j : J) :
    normal a (lift z) i j = (a.N j i - a.P j i * z j) / (1 + z j^2) := by
  have ng : (graph a (lift z))ᵀ * a.Nᵀ = Matrix.diagonal (fun j => z j) := by
    have uz : unpack (lift z) = Matrix.diagonal (fun i => z i) := rfl
    rw [graph,uz,transpose_add,transpose_mul,transpose_transpose,transpose_transpose,
      diagonal_transpose,Matrix.add_mul,a.pn,zero_add,Matrix.mul_assoc,a.nn,Matrix.mul_one]
  rw [normal,Matrix.sub_apply,transpose_apply,proj,Matrix.mul_assoc _ _ a.Nᵀ,ng,
    Matrix.mul_diagonal,inv,Matrix.mul_diagonal,col]
  have : 0 < 1 + z j ^ 2 := by positivity
  change a.N j i - (a.P j i + a.N j i * z j)*(1 + z j ^ 2)⁻¹ * z j = _
  field_simp
  ring

end Divergence.MatrixChanceGradient
