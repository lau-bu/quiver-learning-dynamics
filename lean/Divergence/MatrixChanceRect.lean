import Divergence.PairedMatrix
/-! Rectangular version of PairedChart, used here for Gr(k,n).
Graph matrices in an arbitrary orthonormal split into pivots and
nonpivots. Ambient coordinates are the principal axes of the covariance. -/
open Matrix Filter Topology Divergence.PairedMatrix
open scoped Matrix.Norms.L2Operator ContDiff
noncomputable section
namespace Divergence.MatrixChanceRect
set_option maxHeartbeats 1200000
variable {I J K : Type} [Fintype K] [DecidableEq K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The two orthonormal sets of coordinate rows. -/
structure Axes (I J K : Type) [Fintype K] [DecidableEq K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] where
  P : Matrix J I ℝ
  N : Matrix K I ℝ
  pp : P * Pᵀ = 1
  pn : P * Nᵀ = 0
  nn : N * Nᵀ = 1
  full : Pᵀ * P + Nᵀ * N = 1

abbrev Weights (K J : Type) := EuclideanSpace ℝ (K × J)

def unpack : Weights K J →L[ℝ] Matrix K J ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Matrix.of fun i j => x (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def pack : Matrix K J ℝ →L[ℝ] Weights K J :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => WithLp.toLp 2 (fun i => A i.1 i.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The frame [I;X] expressed in the principal coordinates. -/
def graph (a : Axes I J K) (x : Weights K J) := a.Pᵀ + a.Nᵀ * unpack x

def chart (a : Axes I J K) (B : Matrix I J ℝ) : Weights K J :=
  pack (a.N * B * (a.P * B)⁻¹)

/-- Reconstruction loss of a full frame, with the normalizing factor d. -/
def value (ev : I → ℝ) (d : ℝ) (B : Matrix I J ℝ) :=
  (∑ i, ev i * (1 - proj B i i)) / d

def loss (a : Axes I J K) (ev : I → ℝ) (d : ℝ) (x : Weights K J) :=
  value ev d (graph a x)

variable (a : Axes I J K) (ev : I → ℝ) (d : ℝ)

theorem pivot (x : Weights K J) : a.P * graph a x = 1 := by
  rw [graph,Matrix.mul_add,← Matrix.mul_assoc,a.pp,a.pn,Matrix.zero_mul,add_zero]

theorem graph_gram (x : Weights K J) : IsUnit ((graph a x)ᵀ * graph a x).det :=
  gram_unit (pivot a x)

theorem chart_graph (x : Weights K J) : chart a (graph a x) = x := by
  have np : a.N * a.Pᵀ = 0 := by simpa using congrArg Matrix.transpose a.pn
  rw [chart,pivot,inv_one,Matrix.mul_one,graph,Matrix.mul_add,np,← Matrix.mul_assoc,
    a.nn,Matrix.one_mul,zero_add]
  rfl

theorem graph_chart {B : Matrix I J ℝ} (h : IsUnit (a.P * B).det) :
    graph a (chart a B) = B * (a.P * B)⁻¹ := by
  calc
    _ = a.Pᵀ * ((a.P * B) * (a.P * B)⁻¹) + a.Nᵀ * (a.N * B * (a.P * B)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ h,Matrix.mul_one]; rfl
    _ = (a.Pᵀ * a.P + a.Nᵀ * a.N) * B * (a.P * B)⁻¹ := by
      simp only [Matrix.add_mul,Matrix.mul_assoc]
    _ = _ := by rw [a.full,Matrix.one_mul]

theorem loss_chart {B : Matrix I J ℝ} (h : IsUnit (a.P * B).det) :
    loss a ev d (chart a B) = value ev d B := by
  rw [loss,graph_chart _ h,value,value,proj_change B (isUnit_nonsing_inv_det _ h)]

theorem chart_smooth {B : Matrix I J ℝ} (h : IsUnit (a.P * B).det) :
    ContDiffAt ℝ 2 (chart a) B := by
  have hP : ContDiffAt ℝ 2 (fun x => a.P * x) B := cmul contDiffAt_const contDiffAt_id
  have hN : ContDiffAt ℝ 2 (fun x => a.N * x) B := cmul contDiffAt_const contDiffAt_id
  have inv := (invSmooth h).comp (f := fun x => a.P * x) B hP
  have prod := cmul hN inv
  have pk : ContDiffAt ℝ 2 pack (a.N * B * (a.P * B)⁻¹) := (pack (K := K) (J := J)).contDiff.contDiffAt
  have ans := pk.comp (f := fun x => a.N * x * (a.P * x)⁻¹) B prod
  exact ans

theorem value_smooth {B : Matrix I J ℝ} (h : IsUnit (Bᵀ * B).det) :
    ContDiffAt ℝ 2 (value ev d) B := by
  unfold value
  apply ContDiffAt.div_const
  refine ContDiffAt.sum fun i _ => contDiffAt_const.mul (contDiffAt_const.sub ?_)
  exact centry (proj_smooth h) i i

theorem loss_smooth : ContDiff ℝ 2 (loss a ev d) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hg : ContDiffAt ℝ 2 (graph a) x :=
    contDiffAt_const.add (cmul contDiffAt_const (unpack (K := K) (J := J)).contDiff.contDiffAt)
  exact (value_smooth ev d (graph_gram a x)).comp (f := graph a) x hg

omit [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem proj_le {B : Matrix I J ℝ} (h : IsUnit (Bᵀ * B).det) (i : I) :
    proj B i i ≤ 1 := by
  have eq (j) : proj B j i = proj B i j := congrArg (fun A => A i j) (proj_symm B)
  have hle : proj B i i * proj B i i ≤ (proj B * proj B) i i := by
    rw [Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun j => proj B i j * proj B j i)
      (fun j _ => by rw [eq j]; exact mul_self_nonneg _) (Finset.mem_univ i)
  rw [proj_sq h] at hle
  nlinarith

theorem loss_bounded (hev : ∀ i, 0 ≤ ev i) (hd : 0 < d) :
    BddBelow (Set.range (loss a ev d)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨x,rfl⟩
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hev i)
    (sub_nonneg.mpr (proj_le (graph_gram a x) i))) hd.le


/-- Infinitesimal rotation in the graph coordinates. -/
def field (S : Matrix I I ℝ) (x : Weights K J) :=
  fderiv ℝ (chart a) (graph a x) (S * graph a x)

theorem field_smooth (S : Matrix I I ℝ) (x : Weights K J) :
    DifferentiableAt ℝ (field a S) x := by
  have hg : ContDiffAt ℝ 2 (graph a) x :=
    contDiffAt_const.add (cmul contDiffAt_const (unpack (K:=K) (J:=J)).contDiff.contDiffAt)
  have hu : IsUnit (a.P * graph a x).det := by rw [pivot,Matrix.det_one];exact isUnit_one
  have hf : ContDiffAt ℝ 1 (fderiv ℝ (chart a)) (graph a x) :=
    (chart_smooth a hu).fderiv_right (by decide)
  have hs : ContDiffAt ℝ 2 (fun y => S * graph a y) x := cmul contDiffAt_const hg
  exact (((hf.comp (f:= graph a) x (hg.of_le (by decide))).clm_apply
    (hs.of_le (by decide))).differentiableAt (by decide))

/-- First variation along every ambient skew rotation. -/
theorem variation (x : Weights K J)
    {S : Matrix I I ℝ} (hs : Sᵀ = -S) :
    (∑ i, ev i * (0 - (S * proj (graph a x) - proj (graph a x) * S) i i)) / d =
      inner ℝ (gradient (loss a ev d) x) (field a S x) := by
  let A := graph a x
  let R := fun t : ℝ => A + t • (S * A)
  have hz : R 0 = graph a x := by simp [R,A]
  have hr : HasDerivAt R (S * A) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (S * A)).const_add A)
  have un : IsUnit (a.P * R 0).det := by rw [hz,pivot,Matrix.det_one]; exact isUnit_one
  have near : ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (a.P * R t).det := by
    have hm : Continuous (fun t => a.P * R t) := by
      unfold R
      exact continuous_const.matrix_mul
        (continuous_const.add (continuous_id.smul continuous_const))
    simpa only [isUnit_iff_ne_zero] using
      (hm.matrix_det.continuousAt.eventually_ne
        (show (a.P * R 0).det ≠ 0 from un.ne_zero))
  have hg : HasGradientAt (loss a ev d) (gradient (loss a ev d) x) (chart a (R 0)) := by
    rw [hz,chart_graph]
    exact ((loss_smooth a ev d).differentiable (by decide) x).hasGradientAt
  have df := ((chart_smooth a un).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hr
  have dd := hg.hasFDerivAt.comp_hasDerivAt 0 df
  have eq : HasDerivAt (fun t => value ev d (R t))
      (inner ℝ (gradient (loss a ev d) x) (field a S x)) 0 := by
    have d0 : HasDerivAt (fun t => loss a ev d (chart a (R t)))
        (inner ℝ (gradient (loss a ev d) x) (field a S x)) 0 := by
      simpa only [Function.comp_def,hz,field,A,InnerProductSpace.toDual_apply_apply] using dd
    exact d0.congr_of_eventuallyEq (near.mono fun _ h => (loss_chart a ev d h).symm)
  have hrot := rotation (graph_gram a x) hs
  have dv : HasDerivAt (fun t => value ev d (R t))
      ((∑ i, ev i * (0 - (S * proj A - proj A * S) i i)) / d) 0 := by
    unfold value
    exact (HasDerivAt.fun_sum fun i _ =>
      (((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (dentry hrot i i)).const_mul (ev i))).div_const d
  exact dv.unique eq

def turn (i j : I) : Matrix I I ℝ := single i j 1 - single j i 1

theorem rotation_slope (x : Weights K J) {i j : I} (hij : i ≠ j) :
    inner ℝ (gradient (loss a ev d) x) (field a (turn i j) x) =
      (-2 * (ev i - ev j) / d) * proj (graph a x) i j := by
  let S : Matrix I I ℝ := single i j 1 - single j i 1
  have hs : Sᵀ = -S := by simp [S]
  let Q := proj (graph a x)
  have ht : Q j i = Q i j := congrArg (fun A => A i j) (proj_symm (graph a x))
  have entry (k : I) : (S * Q - Q * S) k k =
      (if k = i then 2 * Q i j else 0) - (if k = j then 2 * Q i j else 0) := by
    unfold S
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply]
    by_cases hi : k = i
    · subst k
      rw [single_mul_apply_same,single_mul_apply_of_ne _ _ _ _ _ hij,
        mul_single_apply_of_ne _ _ _ _ _ hij,mul_single_apply_same]
      simp [hij,ht]; ring
    by_cases hj : k = j
    · subst k
      rw [single_mul_apply_of_ne _ _ _ _ _ hi,single_mul_apply_same,
        mul_single_apply_same,mul_single_apply_of_ne _ _ _ _ _ hi]
      simp [hi,ht]; ring
    rw [single_mul_apply_of_ne _ _ _ _ _ hi,single_mul_apply_of_ne _ _ _ _ _ hj,
      mul_single_apply_of_ne _ _ _ _ _ hj,mul_single_apply_of_ne _ _ _ _ _ hi]
    simp [hi,hj]
  have eq := variation a ev d x hs
  change _ = inner ℝ (gradient (loss a ev d) x) (field a (turn i j) x) at eq
  rw [← eq]
  unfold Q at entry
  simp only [entry,zero_sub,mul_neg,mul_sub,Finset.sum_neg_distrib,
    Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    if_true]
  ring

theorem critical (he : Function.Injective ev) (hd : d ≠ 0)
    {x : Weights K J} (hc : gradient (loss a ev d) x = 0)
    {i j : I} (hij : i ≠ j) : proj (graph a x) i j = 0 := by
  have eq := rotation_slope a ev d x hij
  rw [hc,inner_zero_left] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left
    (div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (he.ne hij))) hd)

end Divergence.MatrixChanceRect
