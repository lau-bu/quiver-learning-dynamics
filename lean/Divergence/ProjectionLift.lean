import Divergence.Projection

/-! Surjectivity of the covariance map differential.
The projection frame A is split as [P,Q], with K indexing the root columns.
Given an arbitrary motion of P and prescribed variations of the mixed
and symmetric root blocks, the joint rank hypothesis determines a
simultaneous lift. -/
open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
namespace Divergence.ProjectionLift
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def left (A : Matrix I (J ⊕ K) ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => A i (.inl j)

def right (A : Matrix I (J ⊕ K) ℝ) : Matrix I K ℝ :=
  Matrix.of fun i k => A i (.inr k)

omit [DecidableEq I] in
/-- The normal equations for the tangent lift. For U tangent to the
first Stiefel factor, [U,D] is tangent at [P,Q]. -/
theorem lift (S : Matrix I I ℝ) (hs : Sᵀ = S)
    (A : Matrix I (J ⊕ K) ℝ)
    (he : (Projection.joint S A).rank = 2 * Fintype.card (J ⊕ K))
    (U : Matrix I J ℝ) (B : Matrix J K ℝ) (G : Matrix K K ℝ) (hg : Gᵀ = G) :
    let P := left A
    let Q := right A
    ∃ D : Matrix I K ℝ,
      Uᵀ * Q + Pᵀ * D = 0 ∧ Dᵀ * Q + Qᵀ * D = 0 ∧
      Uᵀ * S * Q + Pᵀ * S * D = B ∧ Dᵀ * S * Q + Qᵀ * S * D = G := by
  intro P Q
  let F : Matrix (J ⊕ K) K ℝ := Matrix.of (Sum.elim (-(Uᵀ * Q)) 0)
  let H : Matrix (J ⊕ K) K ℝ :=
    Matrix.of (Sum.elim (B - Uᵀ * S * Q) ((1/2:ℝ) • G))
  obtain ⟨D,hd,hw⟩ := Projection.lifting S A he F H
  have h1 : Pᵀ * D = -(Uᵀ * Q) := by
    ext j k; exact congrArg (fun M => M (.inl j) k) hd
  have h2 : Qᵀ * D = 0 := by
    ext i k; exact congrArg (fun M => M (.inr i) k) hd
  have h3 : Pᵀ * S * D = B - Uᵀ * S * Q := by
    rw [← hs,← Matrix.transpose_mul]
    rw [hs]
    ext j k; exact congrArg (fun M => M (.inl j) k) hw
  have h4 : Qᵀ * S * D = (1/2:ℝ) • G := by
    rw [← hs,← Matrix.transpose_mul]
    ext i k; exact congrArg (fun M => M (.inr i) k) hw
  have h2' : Dᵀ * Q = 0 := by simpa using congrArg Matrix.transpose h2
  have h4' : Dᵀ * S * Q = (1/2:ℝ) • G := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul,
      hs,hg,Matrix.mul_assoc] using congrArg Matrix.transpose h4
  refine ⟨D,by rw [h1,add_neg_cancel],by rw [h2,h2',add_zero],
    by rw [h3,add_sub_cancel],?_⟩
  rw [h4,h4',← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]

/-- The differential of the mixed covariance map in ambient coordinates. -/
theorem mixed_derivative (S : Matrix I I ℝ) {P : ℝ → Matrix I J ℝ} {Q : ℝ → Matrix I K ℝ}
    {U : Matrix I J ℝ} {D : Matrix I K ℝ}
    (hu : HasDerivAt P U 0) (hd : HasDerivAt Q D 0) :
    HasDerivAt (fun t => (P t)ᵀ * S * Q t)
      (Uᵀ * S * Q 0 + (P 0)ᵀ * S * D) 0 := by
  have ht : HasDerivAt (fun t => (P t)ᵀ) Uᵀ 0 :=
    PairedMatrix.dmat fun i j => PairedMatrix.dentry hu j i
  have hp : HasDerivAt (fun t => (P t)ᵀ * S) (Uᵀ * S) 0 := by
    simpa only [Matrix.mul_zero,add_zero] using PairedMatrix.dmul ht (hasDerivAt_const (0:ℝ) S)
  exact PairedMatrix.dmul hp hd

end Divergence.ProjectionLift
