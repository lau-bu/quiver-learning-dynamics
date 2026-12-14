import Divergence.Paired
open Matrix Filter Topology Divergence.PairedMatrix Divergence.PairedChart
open scoped Matrix.Norms.L2Operator ContDiff RealInnerProductSpace
noncomputable section
namespace Divergence.MatrixChanceScale
set_option maxHeartbeats 1000000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Projector derivative along a graph variation of the form HA − AD. -/
theorem differential (a : Axes I J) (x v : Weights J)
    (H : Matrix I I ℝ) (D : Matrix J J ℝ) (hs : Hᵀ = H)
    (h : a.Nᵀ * unpack v = H * graph a x - graph a x * D) :
    let Q := proj (graph a x)
    HasDerivAt (fun t : ℝ => proj (graph a (x + t • v)))
      ((H * Q - Q * H * Q) + (Q * H - Q * H * Q)) 0 := by
  intro Q
  let g := fun t : ℝ => graph a (x + t • v)
  let A := graph a x
  have hz : g 0 = A := by simp [g,A]
  have hv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hg : HasDerivAt g (H * A - A * D) 0 := by
    rw [show H * A - A * D = _ from h.symm]
    have dd := (unpack (J:=J)).hasFDerivAt.comp_hasDerivAt 0 hv
    have hm := dmul (hasDerivAt_const (0:ℝ) a.Nᵀ) dd
    simpa only [Matrix.zero_mul,zero_add,Function.comp_def,g,graph] using hm.const_add a.Pᵀ
  have hgram : IsUnit ((g 0)ᵀ * g 0).det := graph_gram a _
  let W := fun t => proj (g t)
  obtain ⟨B,hB⟩ : ∃ B, HasDerivAt W B 0 := by
    exact ⟨_,((proj_smooth hgram).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hg⟩
  have w0 : W 0 = Q := by change proj (g 0) = _; rw [hz]
  have qa : Q * A = A := proj_frame (graph_gram a _)
  have hBt : Bᵀ = B := by
    have hh : HasDerivAt (fun t => (W t)ᵀ) Bᵀ 0 := dmat fun i j => dentry hB j i
    exact (hh.congr_of_eventuallyEq (f₁ := W)
      (Filter.Eventually.of_forall fun _ => (proj_symm _).symm)).unique hB
  have aa := dmul hB hg
  have ag : B * A + Q * (H * A - A * D) = H * A - A * D := by
    rw [hz,w0] at aa
    exact aa.unique (hg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => proj_frame (graph_gram a _)))
  rw [Matrix.mul_sub,← Matrix.mul_assoc Q A D,qa] at ag
  have ba : B * A = H * A - Q * (H * A) := by
    rw [← add_sub_assoc] at ag
    exact eq_sub_of_add_eq (sub_left_inj.mp ag)
  have bq : B * Q = H * Q - Q * H * Q := by
    change B * (A * (Aᵀ * A)⁻¹ * Aᵀ) = H * (A * (Aᵀ * A)⁻¹ * Aᵀ) -
      Q * H * (A * (Aᵀ * A)⁻¹ * Aᵀ)
    simp only [← Matrix.mul_assoc,ba,Matrix.sub_mul]
  have qb := congrArg Matrix.transpose bq
  have qt : Qᵀ = Q := proj_symm _
  simp only [transpose_mul,qt,hBt,transpose_sub,hs,← Matrix.mul_assoc] at qb
  have hh := dmul hB hB
  rw [w0,bq,qb] at hh
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ =>
    (proj_sq (graph_gram a _)).symm)

/-- The diagonal variation rewrites as a sum of squared entries. -/
theorem entries {Q : Matrix I I ℝ} (symm : Qᵀ = Q) (sq : Q * Q = Q) (h : I → ℝ) (i : I) :
    ((Matrix.diagonal h * Q - Q * Matrix.diagonal h * Q) +
      (Q * Matrix.diagonal h - Q * Matrix.diagonal h * Q)) i i =
       2 * ∑ j, (h i - h j) * Q i j ^ 2 := by
  have sy (j : I) : Q j i = Q i j := congrArg (fun M => M i j) symm
  have qi : Q i i = ∑ j, Q i j ^ 2 := by
    simpa only [Matrix.mul_apply,sy,← pow_two] using
      congrArg (fun M => M i i) sq.symm
  have mul : (Q * Matrix.diagonal h * Q) i i = ∑ j, h j * Q i j ^ 2 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal,sy];ring
  simp only [Matrix.add_apply, Matrix.sub_apply,mul,Matrix.diagonal_mul,Matrix.mul_diagonal]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [qi]
  ring

omit [DecidableEq I] in
theorem nonneg (Q : Matrix I I ℝ) (symm : Qᵀ = Q) (h ev : I → ℝ)
    (ord : ∀ i j, 0 ≤ (ev i - ev j)*(h i - h j)) :
    0 ≤ ∑ i, ev i * (2 * ∑ j, (h i - h j) * Q i j ^ 2) := by
  let d := fun i j => ev i * ((h i - h j) * Q i j ^ 2)
  have nn (i j) : 0 ≤ d i j + d j i := by
    have sy : Q j i = Q i j := congrArg (fun M => M i j) symm
    unfold d
    rw [sy]
    convert! mul_nonneg (ord i j) (sq_nonneg (Q i j)) using 1
    ring
  have pos := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    Finset.sum_nonneg (s:=Finset.univ) fun j _ => nn i j
  simp only [Finset.sum_add_distrib] at pos
  rw [Finset.sum_comm (f:=fun i j => d j i)] at pos
  simp only [mul_left_comm (ev _) 2,Finset.mul_sum] 
  simpa only [d, two_mul,Finset.sum_add_distrib] using pos

theorem inner_nonpos (a : Axes I J) (x v : Weights J) (h ev : I → ℝ) (d : ℝ)
    (hd : 0 < d) (D : Matrix J J ℝ)
    (ord : ∀ i j, 0 ≤ (ev i - ev j)*(h i - h j))
    (hv : a.Nᵀ * unpack v = Matrix.diagonal h * graph a x - graph a x * D) :
    ⟪gradient (loss a ev d) x,v⟫ ≤ (0:ℝ) := by
  have hh := differential a x v (Matrix.diagonal h) D (by simp) hv
  let Q := proj (graph a x)
  have df : HasDerivAt (fun t : ℝ => loss a ev d (x + t • v))
      ((∑ i, ev i * (0 - 2 * ∑ j, (h i - h j)*Q i j^2)) / d) 0 := by
    unfold Q
    simp only [← entries (proj_symm _) (proj_sq (graph_gram a x)) h] 
    exact (HasDerivAt.fun_sum fun i _ =>
      (((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (dentry hh i i)).const_mul (ev i))).div_const d
  have ht : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have gg := ((loss_smooth a ev d).differentiable (by decide) (x + (0:ℝ) • v)).hasGradientAt
  have ge := gg.hasFDerivAt.comp_hasDerivAt 0 ht
  have eq := df.unique ge
  simp only [zero_smul,add_zero,InnerProductSpace.toDual_apply_apply, zero_sub,mul_neg,
    Finset.sum_neg_distrib] at eq
  rw [← eq]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (nonneg Q (proj_symm _) h ev ord)) hd.le

end Divergence.MatrixChanceScale
