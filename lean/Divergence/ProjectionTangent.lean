import Divergence.ProjectionSpin
import Divergence.ProjectionOrder
import Divergence.ProjectionTarget

/-! A prescribed perturbation of the covariance is realized by an
infinitesimal rotation fixing the raw nonroot columns. -/
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Divergence.ProjectionTangent
open Divergence.ProjectionQR Divergence.ProjectionDraw Divergence.ProjectionOrder
open Divergence.ProjectionSpin Divergence.ProjectionTarget

variable {I J V : Type} [Fintype V] [Fintype I] [Fintype J] [LinearOrder J]
  [Blocks I J] {S : Matrix V V ℝ} {x : Entries V I J}

omit [LinearOrder J] in
theorem joint_frame (hr : (Projection.joint S (Projection.data x)).rank =
    2 * Fintype.card (Columns I J)) :
    (Projection.joint S (frame x)).rank = 2 * Fintype.card (Columns I J) := by
  obtain ⟨R,he,hu⟩ := factor (of_rank S hr)
  rwa [he,Projection.change S _ _ hu] at hr

omit [LinearOrder J] in
theorem fixed {K : Matrix V V ℝ} {Z : Frame V I J}
    (hx : Full x) (he : K * frame x = Z) (hz : ∀ v i, Z v (.inl i) = 0) :
    first (direction K x) = (0 : V × I → ℝ) := by
  have eq : K * Projection.data x = Z * ((frame x)ᵀ * Projection.data x) := by
    rw [← he,Matrix.mul_assoc,reconstruction hx]
  funext p
  change (K * Projection.data x) p.1 (.inl p.2) = 0
  rw [eq,Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  cases i with
  | inl i => rw [hz,zero_mul]
  | inr j => rw [triangular x (before p.2 j),mul_zero]

theorem perturb (hs : Sᵀ = S)
    (hr : (Projection.joint S (Projection.data x)).rank = 2 * Fintype.card (Columns I J))
    (s : ℝ) (v : Variables I J) :
    ∃ K : Matrix V V ℝ, Kᵀ = -K ∧ first (direction K x) = (0 : V × I → ℝ) ∧
      (frame x)ᵀ * S * (K * frame x) = half s v := by
  have hx := of_rank S hr
  let Q := frame x
  obtain ⟨M,h0,h1⟩ := Projection.lifting S Q (joint_frame hr)
    (0 : Matrix (Columns I J) (Columns I J) ℝ) 1
  let Z := M * half s v
  let K := Z * Qᵀ - Q * Zᵀ
  have hz : Qᵀ * Z = 0 := by unfold Z; rw [← Matrix.mul_assoc,h0,Matrix.zero_mul]
  have hz' : Zᵀ * Q = 0 := by simpa using congrArg Matrix.transpose hz
  have hk : K * frame x = Z := by
    change (Z * Qᵀ - Q * Zᵀ) * Q = Z
    have hq : Qᵀ * Q = 1 := orthogonal hx
    rw [Matrix.sub_mul,Matrix.mul_assoc Z,Matrix.mul_assoc Q Zᵀ,hq,hz',Matrix.mul_one,
      Matrix.mul_zero,sub_zero]
  refine ⟨K,?_,fixed hx hk ?_,?_⟩
  · simp only [K,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose,neg_sub]
  · intro i j
    simp [Z,Matrix.mul_apply,half]
  · rw [hk]
    rw [Matrix.transpose_mul,hs] at h1
    change Qᵀ * S * (M * half s v) = _
    rw [← Matrix.mul_assoc,h1,Matrix.one_mul]

variable [DecidableEq V]

def moments (S : Matrix V V ℝ) (x : Entries V I J) :=
  (frame x)ᵀ * S * frame x

omit [LinearOrder J] in
theorem derivative (hs : Sᵀ = S) (hx : Full x)
    {K : Matrix V V ℝ} (hk : Kᵀ = -K) {H : Matrix (Columns I J) (Columns I J) ℝ}
    (he : (frame x)ᵀ * S * (K * frame x) = H) :
    HasDerivAt (fun t => moments S (ray K x t)) (Hᵀ + H) 0 := by
  have h := deriv_frame hk hx
  have ht : (K * frame x)ᵀ * S * frame x = Hᵀ := by
    simp only [← he,Matrix.transpose_mul,Matrix.transpose_transpose,hs,Matrix.mul_assoc]
  have d := ProjectionLift.mixed_derivative S h h
  simpa only [start,ht,he] using! d

end Divergence.ProjectionTangent
