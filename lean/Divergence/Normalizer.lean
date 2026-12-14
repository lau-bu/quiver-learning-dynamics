import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Normalizing the path Gram matrix in Proposition 3

The positive polar representative in Jeffreys and Lau's earlier verification
(`GrassmannMetric.lean`, `QuiverGrassmannMetric.positive_representative_exists`)
uses the inverse square root of a chart Gram matrix. Here the input can be
any positive definite path Gram matrix, real or complex, in any finite dimension.
-/

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ContDiff

namespace Divergence.Normalizer

noncomputable section
variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
  {H : Matrix d d 𝕜}

/-- The positive inverse square root, used as the change of basis at a vertex. -/
def normalizer (H : Matrix d d 𝕜) : Matrix d d 𝕜 := (CFC.sqrt H)⁻¹

/-- The normalizing change of basis is itself positive definite. -/
theorem normalizer_posDef (h : H.PosDef) : (normalizer H).PosDef :=
  (Matrix.IsStrictlyPositive.posDef (IsStrictlyPositive.sqrt H h.isStrictlyPositive)).inv

/-- Normalization sends the path Gram matrix to the identity. -/
theorem normalizer_gram (h : H.PosDef) : normalizer H * H * (normalizer H)ᴴ = 1 := by
  let s := CFC.sqrt H
  have hp : s.PosDef := Matrix.IsStrictlyPositive.posDef
    (IsStrictlyPositive.sqrt H h.isStrictlyPositive)
  have hu := (isUnit_iff_isUnit_det s).mp hp.isUnit
  have he : s * s = H := CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg
  change s⁻¹ * H * (s⁻¹)ᴴ = 1
  rw [conjTranspose_nonsing_inv, hp.isHermitian.eq, ← he,
    nonsing_inv_mul_cancel_left _ _ hu, mul_nonsing_inv _ hu]

/-- The gauge required at a generated vertex in Proposition 3. -/
theorem exists_normalizer (h : H.PosDef) :
    ∃ g : Matrix d d 𝕜, IsUnit g ∧ g * H * gᴴ = 1 :=
  ⟨normalizer H, (normalizer_posDef h).isUnit, normalizer_gram h⟩

/-- A normalized vertex is fixed by this choice of change of basis. -/
theorem normalizer_one : normalizer (1 : Matrix d d 𝕜) = 1 := by
  rw [normalizer, CFC.sqrt_one, inv_one]

/-- Applied to a rectangular path matrix, the change of basis gives orthonormal rows. -/
theorem normalized_rows {m : Type*} [Fintype m] (P : Matrix d m 𝕜)
    (h : (P * Pᴴ).PosDef) :
    let B := normalizer (P * Pᴴ) * P
    B * Bᴴ = 1 := by
  dsimp only
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ P Pᴴ]
  exact normalizer_gram h

local instance realNormedAlgebra : NormedAlgebra ℝ (Matrix d d 𝕜) where
  norm_smul_le t x := by
    have he : (algebraMap ℝ 𝕜 t) • x = t • x := IsScalarTower.algebraMap_smul 𝕜 t x
    rw [← he, norm_smul, norm_algebraMap']

/-- The derivative of squaring has trivial kernel at every positive definite
matrix. Multiply on the left by the adjoint and take the trace. -/
theorem square_derivative_kernel (h : H.PosDef) (D : Matrix d d 𝕜)
    (hz : H * D + D * H = 0) : D = 0 := by
  have h1 := (h.posSemidef.conjTranspose_mul_mul_same D).trace_nonneg
  have h2 := (h.posSemidef.mul_mul_conjTranspose_same D).trace_nonneg
  have he := congrArg (fun Y => (Dᴴ * Y).trace) hz
  simp only [Matrix.mul_add, Matrix.mul_zero, trace_zero, trace_add] at he
  rw [← Matrix.mul_assoc, trace_mul_comm Dᴴ] at he
  have ht := ((add_eq_zero_iff_of_nonneg h1 h2).mp he).1
  let B := CFC.sqrt H
  have hB : B.PosDef := Matrix.IsStrictlyPositive.posDef
    (IsStrictlyPositive.sqrt H h.isStrictlyPositive)
  have hsq : B * B = H := CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg
  apply hB.isUnit.mul_left_cancel
  rw [Matrix.mul_zero, ← trace_conjTranspose_mul_self_eq_zero_iff]
  rw [conjTranspose_mul, hB.isHermitian.eq, ← Matrix.mul_assoc, Matrix.mul_assoc Dᴴ, hsq, ht]

/-- In the operator norm, the positive square root is smooth along the
positive definite cone. Invert squaring near each positive square root
and identify this local inverse by continuity of the functional calculus. -/
theorem contDiffOn_sqrt :
    ContDiffOn ℝ ∞ (CFC.sqrt : Matrix d d 𝕜 → Matrix d d 𝕜) {A | A.PosDef} := by
  intro A hA
  change A.PosDef at hA
  let B := CFC.sqrt A
  let f : Matrix d d 𝕜 → Matrix d d 𝕜 := fun X => X * X
  have hB : B.PosDef := Matrix.IsStrictlyPositive.posDef
    (IsStrictlyPositive.sqrt A hA.isStrictlyPositive)
  have hAB : f B = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  let I := ContinuousLinearMap.id ℝ (Matrix d d 𝕜)
  let T := B • I + MulOpposite.op B • I
  have hder : HasFDerivAt f T B :=
    (hasFDerivAt_id (𝕜 := ℝ) B).mul' (hasFDerivAt_id (𝕜 := ℝ) B)
  have hinj : Function.Injective T.toLinearMap := by
    intro X Y he
    apply sub_eq_zero.mp
    apply square_derivative_kernel hB
    change T.toLinearMap (X-Y) = 0
    rw [map_sub, he, sub_self]
  let e := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt f (e : Matrix d d 𝕜 →L[ℝ] Matrix d d 𝕜) B := hder
  have hc : ContDiffAt ℝ ∞ f B := contDiffAt_id.mul contDiffAt_id
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let q := hc.localInverse hd hn
  have hq : ContDiffAt ℝ ∞ q A := hAB ▸ hc.to_localInverse hd hn
  have hleft : ∀ᶠ X in 𝓝 B, q (f X) = X :=
    (hc.hasStrictFDerivAt' hd hn).eventually_left_inverse
  have hcont : ContinuousWithinAt CFC.sqrt {X : Matrix d d 𝕜 | X.PosDef} A :=
    (CFC.continuousOn_sqrt.mono (fun _ hx => Matrix.PosDef.posSemidef hx |>.nonneg)) A hA
  apply hq.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hA
  filter_upwards [hcont.tendsto.eventually hleft, self_mem_nhdsWithin] with X hin hx
  have hX : f (CFC.sqrt X) = X :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.PosDef.posSemidef hx).nonneg
  rw [hX] at hin
  exact hin.symm

/-- The simultaneous gauge at an individual vertex depends smoothly on
the positive definite Gram matrix. -/
theorem contDiffOn_normalizer :
    ContDiffOn ℝ ∞ (normalizer : Matrix d d 𝕜 → Matrix d d 𝕜) {A | A.PosDef} := by
  intro A hA
  change A.PosDef at hA
  have hu := (IsStrictlyPositive.sqrt A hA.isStrictlyPositive).isUnit
  have h : ContDiffAt ℝ ∞ Ring.inverse (CFC.sqrt A) :=
    contDiffAt_ringInverse ℝ hu.unit
  have hcomp := h.comp_contDiffWithinAt A (contDiffOn_sqrt A hA)
  change ContDiffWithinAt ℝ ∞ (fun H : Matrix d d 𝕜 => (CFC.sqrt H)⁻¹) _ _
  simp only [nonsing_inv_eq_ringInverse]
  exact hcomp

/-- Thus every smooth family of positive definite matrices gives a smooth
family of changes of basis, including the Gram matrices of paths. -/
theorem smooth_normalizer_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {G : E → Matrix d d 𝕜}
    (hs : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, (G x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => normalizer (G x)) U :=
  contDiffOn_normalizer.comp hs hp

variable {m : Type*} [Fintype m] [DecidableEq m]

local instance realNormedSpace : NormedSpace ℝ (Matrix d m 𝕜) where
  norm_smul_le t x := by
    have he : (algebraMap ℝ 𝕜 t) • x = t • x := IsScalarTower.algebraMap_smul 𝕜 t x
    rw [← he, norm_smul, norm_algebraMap']

omit [DecidableEq m] in
/-- The Gram correction in the polar step has zero velocity at time zero. -/
theorem polar_factor_derivative (T : Matrix d m 𝕜) :
    HasDerivAt (fun t : ℝ => normalizer (1 + t^2 • (T * Tᴴ))) 0 0 := by
  let G (t : ℝ) := 1 + t^2 • (T * Tᴴ)
  have hp (t : ℝ) : (G t).PosDef :=
    Matrix.PosDef.one.add_posSemidef
      ((Matrix.posSemidef_self_mul_conjTranspose T).smul (sq_nonneg t))
  have hd : HasDerivAt G 0 0 := by
    simpa [G] using (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).smul_const
      (T * Tᴴ)).const_add (1 : Matrix d d 𝕜)
  have hf := (contDiffOn_normalizer (G 0) (hp 0)).differentiableWithinAt
    (by simp)
  have h := hf.hasFDerivWithinAt.comp_hasDerivAt 0 hd (Eventually.of_forall hp)
  rw [map_zero] at h
  exact h

/-- The normalized step has derivative −T. The identity for its Gram
matrix follows from the tangent condition in Section 7. -/
theorem polar_step_derivative (B T : Matrix d m 𝕜)
    (hG : ∀ t : ℝ, (B - t • T) * (B - t • T)ᴴ = 1 + t^2 • (T * Tᴴ)) :
    HasDerivAt (fun t : ℝ => normalizer ((B - t • T) * (B - t • T)ᴴ) * (B - t • T))
      (-T) 0 := by
  let c (t : ℝ) := normalizer (1 + t^2 • (T * Tᴴ))
  have hmul (Y : Matrix d m 𝕜) : HasDerivAt (fun t => c t * Y) 0 0 := by
    let L := (mulRightLinearMap d ℝ Y).toContinuousLinearMap
    have hd := L.hasFDerivAt.comp_hasDerivAt 0 (polar_factor_derivative T)
    rw [map_zero] at hd
    exact hd
  have h := (hmul B).fun_sub ((hasDerivAt_id' (0 : ℝ)).fun_smul (hmul T))
  simp only [hG, Matrix.mul_sub, Matrix.mul_smul]
  simpa [c, normalizer_one] using h

end
end Divergence.Normalizer
