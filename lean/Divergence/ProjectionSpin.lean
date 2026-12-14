import Divergence.ProjectionQR

/-! Differentiating QR along a skew perturbation of the input.
The unnormalized ray is enough because the Gram matrix is stationary
to first order in that direction. -/
open Matrix InnerProductSpace Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
namespace Divergence.ProjectionSpin
open Divergence.ProjectionSchmidt Divergence.ProjectionQR
variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
  [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L]

def spin (K : Matrix V V ℝ) : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  K.toEuclideanLin.toContinuousLinearMap

theorem skew {K : Matrix V V ℝ} (hs : Kᵀ = -K) : Skew (spin K) := by
  intro x y
  have h (z : EuclideanSpace ℝ V) : (spin K z).ofLp = K *ᵥ z.ofLp := by
    rfl
  simp only [EuclideanSpace.inner_eq_star_dotProduct,h,star_trivial]
  rw [dotProduct_mulVec,← vecMul_transpose K y.ofLp,hs]
  simp [Matrix.vecMul_neg,neg_dotProduct]

def direction (K : Matrix V V ℝ) (x : V × L → ℝ) : V × L → ℝ :=
  fun p => (K * Projection.data x) p.1 p.2

def ray (K : Matrix V V ℝ) (x : V × L → ℝ) (t : ℝ) := x + t • direction K x

omit [Fintype L] [DecidableEq V] [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L] in
theorem start (K : Matrix V V ℝ) (x : V × L → ℝ) : ray K x 0 = x := by simp [ray]

omit [DecidableEq V] [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L] in
theorem deriv_ray (K : Matrix V V ℝ) (x : V × L → ℝ) :
    HasDerivAt (ray K x) (direction K x) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (direction K x)).const_add x

omit [Fintype L] [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L] in
theorem deriv_col (K : Matrix V V ℝ) (x : V × L → ℝ) (i : L) :
    HasDerivAt (fun t => columns (ray K x t) i) (spin K (columns x i)) 0 := by
  have eq : (fun t => columns (ray K x t) i) =
      (fun t : ℝ => columns x i + t • spin K (columns x i)) := by
    ext t v
    simp [ray,direction,columns,spin,Matrix.mul_apply,
      Projection.data,Matrix.mulVec,dotProduct]
  rw [eq]
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (spin K (columns x i))).const_add (columns x i)

theorem deriv_frame {K : Matrix V V ℝ} (hs : Kᵀ = -K)
    {x : V × L → ℝ} (hx : Full x) :
    HasDerivAt (fun t => frame (ray K x t)) (K * frame x) 0 := by
  let f := fun t => columns (ray K x t)
  have hf : ∀ i, HasDerivAt (fun t => f t i) (spin K (f 0 i)) 0 :=
    fun i => by simpa only [f,start] using deriv_col K x i
  have hi : LinearIndependent ℝ (f 0) := by simpa only [f,start,Full] using hx
  apply PairedMatrix.dmat
  intro i j
  have d := rotation_normal (skew hs) hf hi j
  have h := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 d
  simpa [f,start,frame,Function.comp_def,spin,Matrix.mul_apply,
    Matrix.mulVec,dotProduct] using! h

end Divergence.ProjectionSpin
