import Divergence.ProjectionErrors
import Divergence.ProjectionSphere

/-! Realization of the data-dependent affine term on the tree.
The descendant frames c determine the isometry U(c) from the root
arrows to path coordinates. L gives the coefficients of the activated
child outputs on the fitting rows, linear in those same arrows. -/
open Matrix Set Filter Topology
noncomputable section
namespace Divergence.ProjectionChildren
open Divergence.ProjectionDraw Divergence.ProjectionSphere Divergence.ProjectionErrors

variable {W C N V I J : Type} [Fintype V] [Fintype N] [Fintype I]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace C]

def applyRows : (N → I → ℝ) →L[ℝ] ((I → ℝ) →L[ℝ] (N → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun R => LinearMap.toContinuousLinearMap
        { toFun := fun u n => ∑ i, u i * R n i
          map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
          map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc] }
      map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum,mul_left_comm] }

structure Tree (V N I W C : Type) [Fintype N] [Fintype I]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace C] where
  U : C → W →L[ℝ] (I → ℝ)
  L : Base V I × C → W →L[ℝ] EuclideanSpace ℝ N
  cu : Continuous U
  cl : Continuous L
  unit : ∀ c u, (∑ i, (U c u i)^2) = ‖u‖^2

variable (T : Matrix N V ℝ) (R : Tree V N I W C)

def target (b : Base V I × C) : W →L[ℝ] EuclideanSpace ℝ N :=
  let M := fun n i => (T * b.1.1) n i / Real.sqrt b.1.2.val
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : N => ℝ)).symm.toContinuousLinearMap.comp
    ((applyRows M).comp (R.U b.2))

theorem continuous_target : Continuous (target T R) := by
  have hm : Continuous (fun b : Base V I × C =>
      fun n i => (T * b.1.1) n i / Real.sqrt b.1.2.val) := by
    apply continuous_pi
    intro n
    apply continuous_pi
    intro i
    have hc : Continuous (fun b : Base V I × C => (T * b.1.1) n i) := by
      simp only [Matrix.mul_apply]
      fun_prop
    exact hc.div (by fun_prop) (fun b => (Real.sqrt_pos.mpr b.1.2.property).ne')
  exact continuous_const.clm_comp ((applyRows.continuous.comp hm).clm_comp
    (R.cu.comp continuous_snd))

variable [DecidableEq I] [Fintype J] [LinearOrder J]

def family (a : ℝ) (j : J) : ProjectionFamily.Family (Base V I) (Face W J C) I J :=
  ProjectionSphere.family j R.U (Real.sqrt a • target T R)
    (Real.sqrt a • R.L) R.cu
    ((continuous_target T R).const_smul (Real.sqrt a)) (R.cl.const_smul (Real.sqrt a)) R.unit

def basePoint (a : ℝ) (A : Frame V I J) : Base V I :=
  (ProjectionLift.left A,safe (variance (covariance T a) A))

def activated (a : ℝ) (A : Frame V I J) (s : Face W J C) : N → ℝ :=
  (R.L (basePoint T a A,s.2) s.1.val.1).ofLp

theorem child_gain {a : ℝ} (ha : 0 < a) (j : J) (A : Frame V I J) (s : Face W J C) :
    (family T R a j).b (basePoint T a A) s =
      childGain T a A ((family T R a j).v s) (activated T R a A s) := by
  let y := target T R (basePoint T a A,s.2) s.1.val.1
  let z := R.L (basePoint T a A,s.2) s.1.val.1
  change ‖Real.sqrt a • y‖^2 - ‖Real.sqrt a • y - Real.sqrt a • z‖^2 = _
  rw [← smul_sub,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ha.le,
    EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  unfold childGain
  apply Finset.sum_congr rfl
  intro n _
  rw [← mul_sub]
  rfl

end Divergence.ProjectionChildren
