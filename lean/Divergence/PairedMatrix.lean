import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Divergence.Flow
import Divergence.Geometry
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff
noncomputable section
namespace Divergence.PairedMatrix
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

set_option maxHeartbeats 425000
variable {K : Type} [Fintype K] [DecidableEq K]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pack0 : (I → J → ℝ) →L[ℝ] Matrix I J ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap

def atL (i : I) (j : J) : Matrix I J ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)

omit [DecidableEq I] in
theorem cmat {x : E} {A : E → Matrix I J ℝ} (ha : ∀ i j, ContDiffAt ℝ 2 (fun s => A s i j) x) :
    ContDiffAt ℝ 2 A x := by
  let m := pack0 (I := I) (J := J)
  have f : ContDiffAt ℝ 2 (fun s i j => A s i j) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ha i j
  have b : ContDiffAt ℝ 2 m (fun i j => A x i j) := m.contDiff.contDiffAt
  have h := b.comp (f := fun s i j => A s i j) x f
  exact h

omit [DecidableEq I] in
theorem dmat {x : ℝ} {A : ℝ → Matrix I J ℝ} {a : Matrix I J ℝ}
    (ha : ∀ i j, HasDerivAt (fun s => A s i j) (a i j) x) : HasDerivAt A a x := by
  let m := pack0 (I := I) (J := J)
  have f : HasDerivAt (fun s i j => A s i j) (fun i j => a i j) x :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ha i j
  have b : HasFDerivAt m m (fun i j => A x i j) := m.hasFDerivAt
  exact b.comp_hasDerivAt x f

omit [DecidableEq I] in
theorem centry {x : E} {A : E → Matrix I J ℝ} (ha : ContDiffAt ℝ 2 A x) (i : I) (j : J) :
    ContDiffAt ℝ 2 (fun s => A s i j) x := by
  have f : ContDiffAt ℝ 2 (atL i j) (A x) := (atL i j).contDiff.contDiffAt
  exact f.comp x ha

omit [DecidableEq I] in
theorem dentry {x : ℝ} {A : ℝ → Matrix I J ℝ} {a : Matrix I J ℝ}
    (ha : HasDerivAt A a x) (i : I) (j : J) :
    HasDerivAt (fun s => A s i j) (a i j) x := by
  have f : HasFDerivAt (atL i j) (atL i j) (A x) := (atL i j).hasFDerivAt
  exact f.comp_hasDerivAt x ha

omit [DecidableEq I] in
theorem cmul {x : E} {A : E → Matrix I J ℝ} {B : E → Matrix J K ℝ}
    (ha : ContDiffAt ℝ 2 A x) (hb : ContDiffAt ℝ 2 B x) :
    ContDiffAt ℝ 2 (fun s => A s * B s) x := by
  apply cmat
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (centry ha i k).mul (centry hb k j)

omit [DecidableEq I] in
theorem dmul {x : ℝ} {A : ℝ → Matrix I J ℝ} {B : ℝ → Matrix J K ℝ}
    {a : Matrix I J ℝ} {b : Matrix J K ℝ}
    (ha : HasDerivAt A a x) (hb : HasDerivAt B b x) :
    HasDerivAt (fun s => A s * B s) (a * B x + A x * b) x := by
  apply dmat
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (dentry ha i k).fun_mul (dentry hb k j)

theorem invSmooth {A : Matrix I I ℝ} (h : IsUnit A.det) :
    ContDiffAt ℝ 2 (fun B : Matrix I I ℝ => B⁻¹) A := by
  have u := (Matrix.isUnit_iff_isUnit_det _).mpr h
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact contDiffAt_ringInverse ℝ u.unit

omit [DecidableEq I] in
theorem gram_unit {P : Matrix J I ℝ} {A : Matrix I J ℝ} (h : P * A = 1) :
    IsUnit (Aᵀ * A).det := by
  have hi : Function.Injective A.mulVec := by
    intro v w he
    simpa only [mulVec_mulVec,h,one_mulVec] using congrArg (fun z => P *ᵥ z) he
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Aᵀ * A).mulVecLin
  rw [← LinearMap.ker_eq_bot,Matrix.ker_mulVecLin_transpose_mul_self,LinearMap.ker_eq_bot]
  exact hi

/-- Projector onto the span of the columns of a full frame. -/
def proj (A : Matrix I J ℝ) := A * (Aᵀ * A)⁻¹ * Aᵀ

omit [DecidableEq I] in
theorem proj_symm (A : Matrix I J ℝ) : (proj A)ᵀ = proj A := by
  simp only [proj,transpose_mul,transpose_transpose,transpose_nonsing_inv,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem proj_frame {A : Matrix I J ℝ} (h : IsUnit (Aᵀ * A).det) :
    proj A * A = A := by
  rw [proj,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,Matrix.mul_one]

omit [DecidableEq I] in
theorem proj_sq {A : Matrix I J ℝ} (h : IsUnit (Aᵀ * A).det) :
    proj A * proj A = proj A := by
  calc
    _ = proj A * (A * (Aᵀ * A)⁻¹ * Aᵀ) := rfl
    _ = proj A := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,proj_frame h]; rfl

omit [DecidableEq I] in
theorem proj_change (A : Matrix I J ℝ) {B : Matrix J J ℝ} (h : IsUnit B.det) :
    proj (A * B) = proj A := by
  have ht : IsUnit Bᵀ.det := by rwa [det_transpose]
  rw [proj,proj,transpose_mul,show Bᵀ * Aᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B by
      simp only [Matrix.mul_assoc],Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  rw [← Matrix.mul_assoc (A * B) B⁻¹,Matrix.mul_assoc A B B⁻¹,Matrix.mul_nonsing_inv _ h,Matrix.mul_one]
  simp only [Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ ht]

theorem proj_smooth {A : Matrix I J ℝ} (h : IsUnit (Aᵀ * A).det) :
    ContDiffAt ℝ 2 proj A := by
  have ht : ContDiffAt ℝ 2 (fun a : Matrix I J ℝ => aᵀ) A :=
    cmat fun i j => centry contDiffAt_id j i
  have hg := cmul ht contDiffAt_id
  have hv := (invSmooth h).comp (f := fun s => sᵀ * s) A hg
  have hw := cmul contDiffAt_id hv
  exact cmul hw ht

/-- The first variation of the orthogonal projector under an infinitesimal rotation. -/
theorem rotation {A : Matrix I J ℝ} (h : IsUnit (Aᵀ * A).det)
    {S : Matrix I I ℝ} (hs : Sᵀ = -S) :
    HasDerivAt (fun t : ℝ => proj (A + t • (S * A))) (S * proj A - proj A * S) 0 := by
  let R := fun t : ℝ => A + t • (S * A)
  have hz : R 0 = A := by simp [R]
  have hr : HasDerivAt R (S * A) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (S * A)).const_add A)
  have ht : HasDerivAt (fun t => (R t)ᵀ) (S * A)ᵀ 0 :=
    dmat fun i j => dentry hr j i
  have hg : HasDerivAt (fun t => (R t)ᵀ * R t) 0 0 := by
    simpa only [hz,transpose_mul,hs,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,
      neg_add_cancel] using dmul ht hr
  have hi : HasDerivAt (fun t => ((R t)ᵀ * R t)⁻¹) 0 0 := by
    have u : IsUnit ((R 0)ᵀ * R 0).det := by rwa [hz]
    simpa only [Function.comp_def,map_zero] using
      ((invSmooth u).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hg
  have h' := dmul (dmul hr hi) ht
  simpa only [hz,Matrix.mul_zero,add_zero,transpose_mul,hs,Matrix.mul_neg,
    Matrix.mul_assoc,← sub_eq_add_neg,proj,R,zero_smul] using h'

end Divergence.PairedMatrix
