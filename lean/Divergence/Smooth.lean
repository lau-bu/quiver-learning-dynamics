import Divergence.Orbits

/-!
# Smooth simultaneous normalization for Proposition 3

The entrywise path argument is adapted from Jeffreys and Lau's
`SmoothPathGram.lean`. We use real differentiation for either field.
This also verifies the smooth dependence of the normalizing gauge and
of the full tuple of normalized framing and arrow blocks.
-/

open Matrix Divergence.Paths Divergence.Orbits Divergence.Normalizer
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ContDiff
noncomputable section
namespace Divergence.Smooth

variable {V : Type} {Q : Shape V} {𝕜 : Type} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
  {f : E → Rep Q 𝕜}

/-- Smoothness in the external parameters is checked for every entry. -/
def SmoothEntries {m n : Type*} (U : Set E) (A : E → Matrix m n 𝕜) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U

/-- Smoothness is preserved under multiplication of compatible blocks. -/
theorem smooth_mul {l m n : Type*} [Fintype m]
    {A : E → Matrix l m 𝕜} {B : E → Matrix m n 𝕜}
    (ha : SmoothEntries U A) (hb : SmoothEntries U B) :
    SmoothEntries U (fun x => A x * B x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (ha i k).mul (hb k j)

/-- Each path contributes a smooth column of the path matrix. -/
theorem smooth_paths (hf : ∀ v, SmoothEntries U (fun x => f x v)) (v : V) :
    SmoothEntries U (fun x => paths (f x) v) := by
  intro i p
  change ContDiffOn ℝ ∞ (fun x => Paths.eval (f x) p i) U
  induction p with
  | root v j =>
    exact hf v i (Fintype.equivFin (Column Q v) (.inl j))
  | step v a p ih =>
    simp only [Paths.eval, Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ =>
      (hf v i (Fintype.equivFin (Column Q v) (.inr ⟨a,j⟩))).mul (ih j)

/-- The path Gram matrix is smooth even when path generation fails. -/
theorem smooth_gram (hf : ∀ v, SmoothEntries U (fun x => f x v)) (v : V) :
    SmoothEntries U (fun x => gram (f x) v) := by
  unfold gram
  apply smooth_mul (smooth_paths hf v)
  intro i j
  exact (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).contDiff.comp_contDiffOn (smooth_paths hf v j i)

attribute [local instance] Divergence.Normalizer.realNormedAlgebra

private theorem entries_iff {n : Type} [Fintype n] [DecidableEq n]
    (A : E → Matrix n n 𝕜) :
    SmoothEntries U A ↔ ContDiffOn ℝ ∞ A U := by
  constructor
  · intro ha
    let L := (Matrix.ofLinearEquiv ℝ : (n → n → 𝕜) ≃ₗ[ℝ] Matrix n n 𝕜).toContinuousLinearEquiv
    have h : ContDiffOn ℝ ∞ (fun x i j => A x i j) U :=
      contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ha i j
    exact L.contDiff.comp_contDiffOn h
  · intro ha i j
    exact (Matrix.entryLinearMap ℝ 𝕜 i j).toContinuousLinearMap.contDiff.comp_contDiffOn ha

/-- The change of basis at v is the inverse square root of its path Gram matrix. -/
theorem smooth_gauge (hf : ∀ v, SmoothEntries U (fun x => f x v))
    (hg : ∀ x ∈ U, Generated (f x)) (v : V) :
    SmoothEntries U (fun x => normalizer (gram (f x) v)) := by
  exact (entries_iff _).mpr (smooth_normalizer_family
    ((entries_iff _).mp (smooth_gram hf v)) (fun x hx => (generated_iff _).mp (hg x hx) v))

/-- The inverse basis change, needed at the tail of each arrow. -/
theorem smooth_inverse_gauge (hf : ∀ v, SmoothEntries U (fun x => f x v))
    (hg : ∀ x ∈ U, Generated (f x)) (v : V) :
    SmoothEntries U (fun x => CFC.sqrt (gram (f x) v)) := by
  exact (entries_iff _).mpr (contDiffOn_sqrt.comp
    ((entries_iff _).mp (smooth_gram hf v)) (fun x hx => (generated_iff _).mp (hg x hx) v))

/-- Explicit formula on the ambient representation space. Its normalization
property is asserted only for generated representations. -/
def normalize (B : Rep Q 𝕜) : Rep Q 𝕜 :=
  assemble (Q := Q)
    (fun v => normalizer (gram B v) * frame B v)
    (fun v a => normalizer (gram B v) * arrow B v a * CFC.sqrt (gram B (Q.tail v a)))

/-- On the generated locus this formula gives precisely the change of basis
from the orbit equivalence. -/
theorem normalize_eq_change (B : {B : Rep Q 𝕜 // Generated B}) :
    normalize B.val = change B.val (normalGauge B) := by
  have hinv (v : V) : ((normalGauge B v)⁻¹).val = CFC.sqrt (gram B.val v) := by
    apply (normalGauge B v).isUnit.mul_left_cancel
    rw [Units.mul_inv]
    have hp := (generated_iff _).mp B.property v
    exact (Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (IsStrictlyPositive.sqrt (gram B.val v) hp.isStrictlyPositive).isUnit)).symm
  unfold normalize change
  simp only [hinv]
  rfl

/-- The full normalized tuple is smooth in every smooth family of
generated representations, including arrows between moving bases. -/
theorem smooth_normalize (hf : ∀ v, SmoothEntries U (fun x => f x v))
    (hg : ∀ x ∈ U, Generated (f x)) (v : V) :
    SmoothEntries U (fun x => normalize (f x) v) := by
  have he : SmoothEntries U (fun x => frame (f x) v) :=
    fun i j => hf v i (Fintype.equivFin (Column Q v) (.inl j))
  have ha (a : Fin (Q.k v)) : SmoothEntries U (fun x => arrow (f x) v a) :=
    fun i j => hf v i (Fintype.equivFin (Column Q v) (.inr ⟨a,j⟩))
  intro i j
  simp only [normalize, assemble, Matrix.of_apply]
  cases (Fintype.equivFin (Column Q v)).symm j with
  | inl k => exact smooth_mul (smooth_gauge hf hg v) he i k
  | inr z =>
    exact smooth_mul (smooth_mul (smooth_gauge hf hg v) (ha z.1))
      (smooth_inverse_gauge hf hg _) i z.2

/-- In particular the actual simultaneous gauge and its normalized
representative have smooth entries for a family valued in the generated locus. -/
theorem smooth_simultaneous_normalization
    (B : E → {b : Rep Q 𝕜 // Generated b})
    (hb : ∀ v, SmoothEntries U (fun x => (B x).val v)) (v : V) :
    SmoothEntries U (fun x => (normalGauge (B x) v).val) ∧
    SmoothEntries U (fun x => change (B x).val (normalGauge (B x)) v) := by
  have hg : ∀ x ∈ U, Generated (B x).val := fun x _ => (B x).property
  refine ⟨smooth_gauge (f := fun x => (B x).val) hb hg v, ?_⟩
  simp only [← normalize_eq_change]
  exact smooth_normalize (f := fun x => (B x).val) hb hg v

end Divergence.Smooth
