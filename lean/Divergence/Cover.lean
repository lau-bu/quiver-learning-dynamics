import Divergence.Moduli
import Mathlib.Topology.Covering.Quotient

/-! Proposition 3. For a finite quiver with real one-dimensional vertices,
the projection from the normalized row product to its orbit space is
a finite covering. We use the quotient topology and the actual change of
basis on the incoming arrows and external framings. -/

open Divergence.Paths Divergence.Orbits Topology
open scoped Matrix
noncomputable section
namespace Divergence.Cover

variable {V : Type} {Q : Shape V}

abbrev Rows (Q : Shape V) := {B : Rep Q ℝ // Normalized B}

/-- The compact gauge group over the real field. -/
def symmetry (Q : Shape V) : Subgroup (Gauge Q ℝ) where
  carrier := {g | IsOrthogonal g}
  one_mem' := by
    change IsOrthogonal (1 : Gauge Q ℝ)
    intro v
    simp
  mul_mem' := by
    intro g h hg hh v
    change IsOrthogonal g at hg
    change IsOrthogonal h at hh
    simp only [Pi.mul_apply, Units.val_mul, Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h v).val (h v).valᴴ, hh v,
      Matrix.one_mul, hg v]
  inv_mem' := by
    intro g hg v
    change IsOrthogonal g at hg
    have eq : ((g v)⁻¹).val = (g v).valᴴ := by
      have he := congrArg (fun A => ((g v)⁻¹).val * A) (hg v)
      simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_one] using he.symm
    simp only [Pi.inv_apply, eq, Matrix.conjTranspose_conjTranspose]
    rw [← eq]
    exact Units.inv_mul _

/-- Every entry of a one-dimensional real orthogonal matrix is a sign. -/
theorem entry_sign (h : ∀ v, Q.d v = 1) (g : symmetry Q) (v : V)
    (i j : Fin (Q.d v)) :
    (g.val v).val i j = 1 ∨ (g.val v).val i j = -1 := by
  have hsub : Subsingleton (Fin (Q.d v)) := by rw [h v]; infer_instance
  have he := Stiefel.row_unit ((show IsOrthogonal g.val from g.property) v) i
  rw [Finset.sum_eq_single j (fun k _ hn => (hn (hsub.elim k j)).elim)
    (by simp), Real.norm_eq_abs, sq_abs] at he
  exact sq_eq_one_iff.mp he

/-- There are precisely two possible orthogonal basis changes at every vertex.
The degree is 2^|V|. -/
def signEquiv (h : ∀ v, Q.d v = 1) : (symmetry Q) ≃ (V → Bool) := by
  classical
  let i : ∀ v, Fin (Q.d v) := fun v => ⟨0, by rw [h v]; decide⟩
  let code (g : symmetry Q) (v : V) : Bool := decide ((g.val v).val (i v) (i v) = 1)
  apply Equiv.ofBijective code
  constructor
  · intro g k he
    apply Subtype.ext
    funext v
    apply Units.ext
    ext j l
    have hsub : Subsingleton (Fin (Q.d v)) := by rw [h v]; infer_instance
    rw [hsub.elim j (i v), hsub.elim l (i v)]
    have hc : code g v = code k v := congrFun he v
    rcases entry_sign h g v (i v) (i v) with hg | hg <;>
      rcases entry_sign h k v (i v) (i v) with hk | hk <;>
      simp [code,hg,hk] at hc ⊢ <;> norm_num at hc
  · intro f
    let g : Gauge Q ℝ := fun v => if f v then 1 else -1
    have hg : IsOrthogonal g := by
      intro v
      unfold g
      split <;> simp
    refine ⟨⟨g,hg⟩, ?_⟩
    funext v
    have hf : f v = true ∨ f v = false := by cases f v <;> simp
    rcases hf with he | he <;> norm_num [code,g,he]

/-- Finitely many vertices give only finitely many residual basis changes. -/
theorem finite_symmetry [Finite V] (h : ∀ v, Q.d v = 1) : Finite (symmetry Q) := by
  exact Finite.of_equiv _ (signEquiv h).symm

/-- Orthogonal changes preserve the normalized rows. -/
@[instance_reducible]
def frameAction (Q : Shape V) : MulAction (symmetry Q) (Rows Q) where
  smul g B := ⟨change B.val g.val, (change_normalized_iff B.property g.val).mpr g.property⟩
  one_smul B := Subtype.ext (change_one B.val)
  mul_smul g k B := Subtype.ext (change_comp B.val k.val g.val).symm

attribute [local instance] frameAction

/-- The projection onto the normalized orbit space carries its quotient topology. -/
def projection (Q : Shape V) : Rows Q → Frames Q ℝ :=
  Quotient.mk (orbit (fun B : Rep Q ℝ => Normalized B))

/-- This action realizes the orbit projection as a covering map. -/
theorem sign_cover [Finite V] (h : ∀ v, Q.d v = 1) :
    IsQuotientCoveringMap (projection Q) (symmetry Q) := by
  let _ : Finite (symmetry Q) := finite_symmetry h
  let _ : CompactSpace (Rows Q) :=
    isCompact_iff_compactSpace.mp (Stiefel.compact_product ℝ Q.d (width Q))
  let _ : ContinuousConstSMul (symmetry Q) (Rows Q) := ⟨fun g =>
    ((continuous_change g.val).comp continuous_subtype_val).subtype_mk _⟩
  let _ : ProperlyDiscontinuousSMul (symmetry Q) (Rows Q) :=
    ⟨fun _ _ => Set.toFinite _⟩
  let _ : IsCancelSMul (symmetry Q) (Rows Q) := by
    apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
    intro g B hfix
    exact Subtype.ext (free (normalized_generated B.val B.property) g.val
      (congrArg Subtype.val hfix))
  have hq : IsQuotientMap (projection Q) := isQuotientMap_quotient_mk'
  apply hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul
  intro B C
  rw [eq_comm, projection, frame_eq_iff]
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨⟨g,hg⟩, Subtype.ext he⟩
  · rintro ⟨g,he⟩
    exact ⟨g.val, g.property, congrArg Subtype.val he⟩

/-- The map from the product of real unit rows to their orbit space
is a covering with finite fibers. -/
theorem finite_cover [Finite V] (h : ∀ v, Q.d v = 1) :
    IsCoveringMap (projection Q) ∧ ∀ y : Frames Q ℝ, (projection Q ⁻¹' {y}).Finite := by
  have hc := sign_cover h
  refine ⟨hc.isCoveringMap, fun y => ?_⟩
  obtain ⟨e, he⟩ := hc.surjective y
  let _ : Finite (symmetry Q) := finite_symmetry h
  exact Set.finite_coe_iff.mp
    (Finite.of_equiv _ (hc.fiberEquivGroup (x := y) ⟨e,he⟩).symm)

/-- The projection of normalized representatives to the original moduli
space is a finite covering of degree 2^|V|. -/
theorem finite_model_cover [Finite V] (h : ∀ v, Q.d v = 1) :
    let p : Rows Q → Models Q ℝ := fun B => project (projection Q B)
    IsCoveringMap p ∧ ∀ y : Models Q ℝ,
      (p ⁻¹' {y}).Finite ∧ Nat.card (p ⁻¹' {y}) = 2 ^ Nat.card V := by
  classical
  intro p
  have hc : IsQuotientCoveringMap p (symmetry Q) :=
    (sign_cover h).homeomorph_comp (Divergence.Moduli.modelHomeomorph (Q := Q) (𝕜 := ℝ))
  refine ⟨hc.isCoveringMap, fun y => ?_⟩
  obtain ⟨e,he⟩ := hc.surjective y
  let _ : Finite (symmetry Q) := finite_symmetry h
  let _ := Fintype.ofFinite V
  have eq := hc.fiberEquivGroup (x := y) ⟨e,he⟩
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ eq.symm), ?_⟩
  rw [Nat.card_congr (eq.trans (signEquiv h))]
  simp [Nat.card_eq_fintype_card]

end Divergence.Cover
