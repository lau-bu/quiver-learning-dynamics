import Divergence.Normalizer
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Matrix arguments for Proposition 3 and the lifted update in Section 7.
The field 𝕜 can be real or complex. A row frame B is normalized when
its rows are orthonormal, equivalently when B Bᴴ = 1. -/

open scoped Matrix Matrix.Norms.Elementwise
namespace Divergence.Stiefel
open Divergence.Normalizer

variable {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}

/-- The diagonal entries of the row Gram matrix give unit row lengths. -/
theorem row_unit {B : Matrix (Fin d) (Fin m) 𝕜} (hB : B * Bᴴ = 1) (i : Fin d) :
    ∑ j, ‖B i j‖ ^ 2 = 1 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  have h := congrArg (fun A => A i i) hB
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj,
    Matrix.one_apply_eq, RCLike.ofReal_sum, RCLike.ofReal_pow, RCLike.ofReal_one] using h

/-- Row Stiefel matrices form a compact set, including the empty case. -/
theorem compact_frames (𝕜 : Type*) [RCLike 𝕜] (d m : ℕ) :
    IsCompact {B : Matrix (Fin d) (Fin m) 𝕜 | B * Bᴴ = 1} := by
  have hc : Continuous (fun B : Matrix (Fin d) (Fin m) 𝕜 => B * Bᴴ) :=
    continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  refine (isCompact_closedBall (0 : Matrix (Fin d) (Fin m) 𝕜) 1).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro B hB
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
  intro i j
  have h : ‖B i j‖ ^ 2 ≤ ∑ k, ‖B i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖B i k‖ ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  rw [row_unit hB] at h
  nlinarith

/-- All vertex frames together form a compact product. -/
theorem compact_product (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} (d m : ι → ℕ) :
    IsCompact {B : (i : ι) → Matrix (Fin (d i)) (Fin (m i)) 𝕜 |
      ∀ i, B i * (B i)ᴴ = 1} := by
  simpa [Set.pi, Set.ofPred_forall] using
    (isCompact_univ_pi (fun i => compact_frames 𝕜 (d i) (m i)))

/-- The exact dimension condition for a row frame to exist. -/
theorem frames_nonempty (𝕜 : Type*) [RCLike 𝕜] (d m : ℕ) :
    (∃ B : Matrix (Fin d) (Fin m) 𝕜, B * Bᴴ = 1) ↔ d ≤ m := by
  constructor
  · rintro ⟨B, hB⟩
    have h := (Matrix.rank_mul_le_left B Bᴴ).trans B.rank_le_card_width
    simpa [hB] using h
  · intro h
    let f : Fin d ↪ Fin m := Fin.castLEEmb h
    let B : Matrix (Fin d) (Fin m) 𝕜 := Matrix.of fun i j => if f i = j then 1 else 0
    refine ⟨B, ?_⟩
    ext i j
    simp [B, Matrix.mul_apply, Matrix.one_apply, eq_comm]

/-- The tangent projection used by the lifted matrix update in Section 7.
The second term removes the Hermitian part of D Bᴴ, multiplied by B. -/
noncomputable def tangent (B D : Matrix (Fin d) (Fin m) 𝕜) :
    Matrix (Fin d) (Fin m) 𝕜 :=
  D - ((1/2 : ℝ) • (D * Bᴴ + B * Dᴴ)) * B

/-- The projected vector satisfies the linearized row constraint. -/
theorem tangent_condition (B D : Matrix (Fin d) (Fin m) 𝕜) (hB : B * Bᴴ = 1) :
    tangent B D * Bᴴ + B * (tangent B D)ᴴ = 0 := by
  let S := (1/2 : ℝ) • (D * Bᴴ + B * Dᴴ)
  have hs : Sᴴ = S := by simp [S, add_comm]
  change (D - S * B) * Bᴴ + B * (D - S * B)ᴴ = 0
  rw [Matrix.sub_mul, Matrix.mul_assoc S, hB, Matrix.mul_one,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hs, Matrix.mul_sub,
    ← Matrix.mul_assoc B, hB, Matrix.one_mul]
  unfold S
  module

/-- With the real trace inner product, the removed component is
perpendicular to every solution of the linearized constraint. -/
theorem tangent_orthogonal (B D T : Matrix (Fin d) (Fin m) 𝕜)
    (hT : T * Bᴴ + B * Tᴴ = 0) :
    RCLike.re (((D - tangent B D) * Tᴴ).trace) = 0 := by
  let S := (1/2 : ℝ) • (D * Bᴴ + B * Dᴴ)
  have hs : Sᴴ = S := by simp [S, add_comm]
  have hc : T * Bᴴ = -(B * Tᴴ) := eq_neg_of_add_eq_zero_left hT
  have h : star (S * (B * Tᴴ)).trace = -(S * (B * Tᴴ)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hs,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hc,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  have hr := congrArg RCLike.re h
  rw [RCLike.star_def, RCLike.conj_re, map_neg] at hr
  change RCLike.re (((D - (D - S * B)) * Tᴴ).trace) = 0
  rw [sub_sub_cancel, Matrix.mul_assoc]
  linarith

/-- Cross terms cancel for every tangent step and every real step size. -/
theorem step_gram (B T : Matrix (Fin d) (Fin m) 𝕜) (η : ℝ) (hB : B * Bᴴ = 1)
    (hT : T * Bᴴ + B * Tᴴ = 0) :
    (B - η • T) * (B - η • T)ᴴ = 1 + η^2 • (T * Tᴴ) := by
  have hc : T * Bᴴ = -(B * Tᴴ) := eq_neg_of_add_eq_zero_left hT
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hB, hc]
  module

open scoped ComplexOrder MatrixOrder

/-- Every tangent step has a positive definite Gram matrix. -/
theorem step_posDef (B T : Matrix (Fin d) (Fin m) 𝕜) (η : ℝ) (hB : B * Bᴴ = 1)
    (hT : T * Bᴴ + B * Tᴴ = 0) :
    ((B - η • T) * (B - η • T)ᴴ).PosDef := by
  rw [step_gram B T η hB hT]
  apply Matrix.PosDef.one.add_posSemidef
  simpa only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq] using Matrix.posSemidef_self_mul_conjTranspose (η • T)

/-- Polar normalization of a full row rank matrix. -/
noncomputable def polar (Y : Matrix (Fin d) (Fin m) 𝕜) :=
  normalizer (Y * Yᴴ) * Y

/-- The polar retraction restores orthonormal rows for the projected
update in Section 7, even for arbitrarily large finite step sizes. -/
theorem polar_step (B D : Matrix (Fin d) (Fin m) 𝕜) (η : ℝ) (hB : B * Bᴴ = 1) :
    let Y := B - η • tangent B D
    polar Y * (polar Y)ᴴ = 1 :=
  normalized_rows _ (step_posDef _ _ η hB (tangent_condition B D hB))

variable {U : Matrix (Fin d) (Fin d) 𝕜} {V : Matrix (Fin m) (Fin m) 𝕜}

/-- Under a two-sided unitary change of coordinates the row Gram matrix
transforms by conjugation on its row index alone. -/
theorem gram_change (U : Matrix (Fin d) (Fin d) 𝕜) (hV : V * Vᴴ = 1)
    (X Y : Matrix (Fin d) (Fin m) 𝕜) :
    (U * X * V) * (U * Y * V)ᴴ = U * (X * Yᴴ) * Uᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vᴴ, hV, Matrix.one_mul]

/-- The inverse positive square root commutes with unitary conjugation. -/
theorem normalizer_change (hU : U * Uᴴ = 1) {G : Matrix (Fin d) (Fin d) 𝕜}
    (hG : G.PosSemidef) :
    normalizer (U * G * Uᴴ) = U * normalizer G * Uᴴ := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hS : (CFC.sqrt G).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hs : CFC.sqrt (U * G * Uᴴ) = U * CFC.sqrt G * Uᴴ := by
    refine CFC.sqrt_unique ?_ (hS.mul_mul_conjTranspose_same U).nonneg
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, ← Matrix.mul_assoc (CFC.sqrt G),
      CFC.sqrt_mul_sqrt_self G hG.nonneg]
  unfold normalizer
  rw [hs, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hU,
    Matrix.inv_eq_right_inv hU', Matrix.mul_assoc]

private theorem cancel_middle (hU : U * Uᴴ = 1) (V : Matrix (Fin m) (Fin m) 𝕜)
    (S : Matrix (Fin d) (Fin d) 𝕜) (B : Matrix (Fin d) (Fin m) 𝕜) :
    (U * S * Uᴴ) * (U * B * V) = U * (S * B) * V := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, mul_eq_one_comm.mp hU, Matrix.one_mul]

/-- Projecting an ambient derivative is compatible with changes of
orthonormal coordinates at the row and column spaces. -/
theorem tangent_change (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (B D : Matrix (Fin d) (Fin m) 𝕜) :
    tangent (U * B * V) (U * D * V) = U * tangent B D * V := by
  unfold tangent
  rw [gram_change U hV D B, gram_change U hV B D, ← Matrix.add_mul, ← Matrix.mul_add,
    ← Matrix.smul_mul, ← Matrix.mul_smul, cancel_middle hU, Matrix.mul_sub, Matrix.sub_mul]

/-- Polar normalization commutes with two-sided unitary actions. -/
theorem polar_change (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (Y : Matrix (Fin d) (Fin m) 𝕜) :
    polar (U * Y * V) = U * polar Y * V := by
  unfold polar
  rw [gram_change U hV, normalizer_change hU (Matrix.posSemidef_self_mul_conjTranspose Y),
    cancel_middle hU]

/-- Combining tangent projection and polar normalization gives an update
which commutes with the orthogonal or unitary changes of basis in Section 7. -/
theorem update_change (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (B D : Matrix (Fin d) (Fin m) 𝕜) (η : ℝ) :
    polar (U * B * V - η • tangent (U * B * V) (U * D * V)) =
      U * polar (B - η • tangent B D) * V := by
  rw [tangent_change hU hV, ← polar_change hU hV, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- At a row frame B the polar map fixes B. Along a tangent
direction T it preserves the first derivative. -/
theorem polar_first_order (B T : Matrix (Fin d) (Fin m) 𝕜)
    (hB : B * Bᴴ = 1) (hT : T * Bᴴ + B * Tᴴ = 0) :
    polar B = B ∧ HasDerivAt (fun t : ℝ => polar (B + t • T)) T 0 := by
  constructor
  · rw [polar, hB, normalizer_one, Matrix.one_mul]
  · have hneg : (-T) * Bᴴ + B * (-T)ᴴ = 0 := by
      rw [Matrix.neg_mul, Matrix.conjTranspose_neg, Matrix.mul_neg, ← neg_add, hT, neg_zero]
    have h := polar_step_derivative B (-T) (fun t => step_gram B (-T) t hB hneg)
    simpa only [polar, smul_neg, sub_neg_eq_add, neg_neg] using h

end Divergence.Stiefel
