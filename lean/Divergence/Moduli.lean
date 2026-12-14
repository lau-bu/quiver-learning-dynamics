import Divergence.Orbits
import Divergence.Stiefel

/-! The compact topological quotient in Proposition 3. The topology on each
orbit set is the quotient topology from its indicated space of tuples.
No global choice of representative for an orbit is required. -/
open Matrix Divergence.Paths Divergence.Orbits Divergence.Normalizer
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ContDiff
noncomputable section
namespace Divergence.Moduli

attribute [local instance] Divergence.Normalizer.realNormedAlgebra

variable {V : Type} {Q : Shape V} {𝕜 : Type} [RCLike 𝕜]

/-- Each path column depends continuously on the representation. -/
theorem continuous_path {v : V} (p : Paths.Path Q v) :
    Continuous (fun B : Rep Q 𝕜 => Paths.eval B p) := by
  induction p with
  | root v j =>
    exact continuous_pi fun i => (continuous_apply v).matrix_elem i
      (Fintype.equivFin (Column Q v) (.inl j))
  | step v a p ih =>
    have ha : Continuous fun B : Rep Q 𝕜 => arrow B v a :=
      continuous_matrix fun i j => (continuous_apply v).matrix_elem i
        (Fintype.equivFin (Column Q v) (.inr ⟨a,j⟩))
    exact ha.matrix_mulVec ih

theorem continuous_gram (v : V) :
    Continuous (fun B : Rep Q 𝕜 => gram B v) := by
  have hp : Continuous (fun B : Rep Q 𝕜 => paths B v) :=
    continuous_matrix fun i p => (continuous_apply i).comp (continuous_path p)
  exact hp.matrix_mul hp.matrix_conjTranspose

/-- Normalize all path matrices simultaneously. -/
def normalize (B : {B : Rep Q 𝕜 // Generated B}) : {B : Rep Q 𝕜 // Normalized B} :=
  ⟨_, simultaneous_normalization B⟩

theorem continuous_normalize : Continuous (normalize (Q := Q) (𝕜 := 𝕜)) := by
  let S := {B : Rep Q 𝕜 // Generated B}
  have hg (v : V) : Continuous (fun B : S => gram B.val v) :=
    (continuous_gram v).comp continuous_subtype_val
  have hp (v : V) (B : S) : (gram B.val v).PosDef :=
    (generated_iff B.val).mp B.property v
  have hnormal (v : V) : Continuous (fun B : S => (normalGauge B v).val) :=
    contDiffOn_normalizer.continuousOn.comp_continuous (hg v) (hp v)
  have hinv (v : V) : Continuous (fun B : S => ((normalGauge B v)⁻¹).val) := by
    have he (B : S) : ((normalGauge B v)⁻¹).val = CFC.sqrt (gram B.val v) := by
      rw [Matrix.coe_units_inv]
      change (CFC.sqrt (gram B.val v))⁻¹⁻¹ = _
      let _ := (IsStrictlyPositive.sqrt _ (hp v B).isStrictlyPositive).isUnit.invertible
      exact Matrix.inv_inv_of_invertible _
    simp_rw [he]
    exact contDiffOn_sqrt.continuousOn.comp_continuous (hg v) (hp v)
  exact (continuous_family continuous_subtype_val hnormal hinv).subtype_mk _

/-- The inclusion of normalized tuples descends continuously to the orbit sets. -/
theorem continuous_project : Continuous (project (Q := Q) (𝕜 := 𝕜)) := by
  have hi : Continuous (includeFrame (Q := Q) (𝕜 := 𝕜)) :=
    continuous_subtype_val.subtype_mk _
  unfold project
  apply Continuous.quotient_lift
  exact (continuous_quotient_mk' (s := orbit (fun B : Rep Q 𝕜 => Generated B))).comp hi

/-- In the reverse direction the map is represented by the simultaneous
normalization, which is continuous on the generated locus. -/
theorem continuous_inverse :
    Continuous (orbitEquiv (Q := Q) (𝕜 := 𝕜)).symm := by
  let f := fun B : {B : Rep Q 𝕜 // Generated B} =>
    Quotient.mk (orbit (fun B : Rep Q 𝕜 => Normalized B)) (normalize B)
  have hf : Continuous f :=
    (continuous_quotient_mk' (s := orbit (fun B : Rep Q 𝕜 => Normalized B))).comp
      continuous_normalize
  have hs (B : {B : Rep Q 𝕜 // Generated B}) :
      project (f B) = Quotient.mk (orbit (fun B : Rep Q 𝕜 => Generated B)) B :=
    Eq.symm (Quotient.sound ⟨normalGauge B, rfl⟩)
  have hrel (B C : {B : Rep Q 𝕜 // Generated B})
      (h : (orbit (fun B : Rep Q 𝕜 => Generated B)).r B C) : f B = f C :=
    project_bijective.1 ((hs B).trans ((Quotient.sound h).trans (hs C).symm))
  have eq : (orbitEquiv (Q := Q) (𝕜 := 𝕜)).symm =
      Quotient.lift (s := orbit (fun B : Rep Q 𝕜 => Generated B)) f hrel := by
    funext y
    refine Quotient.inductionOn y fun B => ?_
    exact orbitEquiv.symm_apply_eq.mpr (hs B).symm
  rw [eq]
  exact hf.quotient_lift hrel

/-- The two quotient topologies agree. -/
def modelHomeomorph : Frames Q 𝕜 ≃ₜ Models Q 𝕜 where
  toEquiv := orbitEquiv
  continuous_toFun := continuous_project
  continuous_invFun := continuous_inverse

/-- Compactness is inherited from the product of row Stiefel manifolds. -/
theorem models_compact (Q : Shape V) (𝕜 : Type) [RCLike 𝕜] : CompactSpace (Models Q 𝕜) := by
  have hc : CompactSpace {B : Rep Q 𝕜 // Normalized B} :=
    isCompact_iff_compactSpace.mp (Stiefel.compact_product 𝕜 Q.d (width Q))
  have hf : CompactSpace (Frames Q 𝕜) := by
    unfold Frames
    infer_instance
  exact (modelHomeomorph (Q := Q) (𝕜 := 𝕜)).compactSpace

/-- The dimension inequality is both necessary and sufficient. -/
theorem models_nonempty (Q : Shape V) (𝕜 : Type) [RCLike 𝕜] :
    Nonempty (Models Q 𝕜) ↔
    ∀ v, Q.d v ≤ Q.f v + ∑ a : Fin (Q.k v), Q.d (Q.tail v a) := by
  simp_rw [← width_eq]
  constructor
  · rintro ⟨m⟩
    refine Quotient.inductionOn (modelHomeomorph.symm m) fun B v => ?_
    exact (Stiefel.frames_nonempty 𝕜 _ _).mp ⟨B.val v, B.property v⟩
  · intro h
    choose B hB using fun v => (Stiefel.frames_nonempty 𝕜 _ _).mpr (h v)
    exact ⟨project (Quotient.mk (orbit (fun C : Rep Q 𝕜 => Normalized C)) ⟨B, hB⟩)⟩

end Divergence.Moduli
