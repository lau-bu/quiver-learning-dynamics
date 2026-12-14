import Divergence.Paths
import Divergence.Normalizer

/-! Proposition 3. Changes of basis and the actual orbit sets.
The path evaluation argument follows SmoothPathGram.evalColumn_change_basis
and the freeness argument uses the whole path matrix in place of the
invertible minor of StableQuiverModuliAtlas.stable_gauge_free.
The quotient comparison here is with the compact row model of this paper. -/

open Matrix Divergence.Paths Divergence.Normalizer
open scoped Matrix ComplexOrder
noncomputable section
namespace Divergence.Orbits

variable {V : Type} {Q : Shape V} {𝕜 : Type} [RCLike 𝕜]

/-- A choice of invertible matrix in each internal space. -/
abbrev Gauge (Q : Shape V) (𝕜 : Type) [RCLike 𝕜] :=
  ∀ v, (Matrix (Fin (Q.d v)) (Fin (Q.d v)) 𝕜)ˣ

/-- An arrow changes basis at both ends. Framing inputs stay fixed. -/
def change (B : Rep Q 𝕜) (g : Gauge Q 𝕜) : Rep Q 𝕜 :=
  assemble (Q := Q) (fun v => (g v).val * frame B v)
    (fun v a => (g v).val * arrow B v a * ((g (Q.tail v a))⁻¹).val)

theorem change_one (B : Rep Q 𝕜) : change B 1 = B := by
  apply blocks_ext
  · rw [change, frame_assemble]
    simp
  · rw [change, arrow_assemble]
    simp

theorem change_comp (B : Rep Q 𝕜) (g h : Gauge Q 𝕜) :
    change (change B g) h = change B (h*g) := by
  apply blocks_ext
  · unfold change
    simp only [frame_assemble, Pi.mul_apply, Units.val_mul, Matrix.mul_assoc]
  · unfold change
    simp only [arrow_assemble, Pi.mul_apply, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

/-- All internal changes cancel except for the one at the endpoint. -/
theorem path_covariance (B : Rep Q 𝕜) (g : Gauge Q 𝕜) {v : V} (p : Paths.Path Q v) :
    Paths.eval (change B g) p = (g v).val *ᵥ Paths.eval B p := by
  induction p with
  | root v j =>
    simp only [Paths.eval, change, frame_assemble]
    rfl
  | step v a p ih =>
    rw [Paths.eval, Paths.eval, ih]
    unfold change
    rw [arrow_assemble]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem paths_covariance (B : Rep Q 𝕜) (g : Gauge Q 𝕜) (v : V) :
    paths (change B g) v = (g v).val * paths B v := by
  ext i p
  exact congrFun (path_covariance B g p) i

theorem gram_covariance (B : Rep Q 𝕜) (g : Gauge Q 𝕜) (v : V) :
    gram (change B g) v = (g v).val * gram B v * (g v).valᴴ := by
  simp only [gram, paths_covariance, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- No nonidentity gauge fixes a generated representation. -/
theorem free {B : Rep Q 𝕜} (hB : Generated B) (g : Gauge Q 𝕜) (h : change B g = B) :
    g = 1 := by
  funext v
  apply Units.ext
  obtain ⟨C, hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp (hB v)
  have e := paths_covariance B g v
  rw [h] at e
  have f := congrArg (fun M => M * C) e
  simpa only [Matrix.mul_assoc, hC, Matrix.mul_one, Pi.one_apply, Units.val_one] using f.symm

/-- This is the unitary group condition over ℂ and the orthogonal group
condition over ℝ, applied at every vertex. -/
def IsOrthogonal (g : Gauge Q 𝕜) : Prop :=
  ∀ v, (g v).val * (g v).valᴴ = 1

/-- Precisely the orthogonal or unitary changes stay in the normalized locus. -/
theorem change_normalized_iff {B : Rep Q 𝕜} (hB : Normalized B) (g : Gauge Q 𝕜) :
    Normalized (change B g) ↔ IsOrthogonal g := by
  rw [normalized_iff]
  simp only [gram_covariance, (normalized_iff B).mp hB, Matrix.mul_one, IsOrthogonal]

def normalGauge (B : {B : Rep Q 𝕜 // Generated B}) : Gauge Q 𝕜 :=
  fun v => (normalizer_posDef ((generated_iff B.val).mp B.property v)).isUnit.unit

/-- All vertices can be normalized by a single change of basis. -/
theorem simultaneous_normalization (B : {B : Rep Q 𝕜 // Generated B}) :
    Normalized (change B.val (normalGauge B)) := by
  apply (normalized_iff _).mpr
  intro v
  rw [gram_covariance]
  exact normalizer_gram ((generated_iff B.val).mp B.property v)

/-- Orbit relation restricted to a subset. A change of basis need not
preserve the whole subset in order to relate two points in it. -/
def orbit (S : Rep Q 𝕜 → Prop) : Setoid {B // S B} where
  r B C := ∃ g : Gauge Q 𝕜, change B.val g = C.val
  iseqv := by
    constructor
    · exact fun B => ⟨1, change_one B.val⟩
    · rintro B C ⟨g,h⟩
      exact ⟨g⁻¹, by rw [← h, change_comp, inv_mul_cancel, change_one]⟩
    · rintro B C D ⟨g,h⟩ ⟨k,e⟩
      exact ⟨k*g, by rw [← change_comp, h, e]⟩

abbrev Models (Q : Shape V) (𝕜 : Type) [RCLike 𝕜] :=
  Quotient (orbit (fun B : Rep Q 𝕜 => Generated B))

abbrev Frames (Q : Shape V) (𝕜 : Type) [RCLike 𝕜] :=
  Quotient (orbit (fun B : Rep Q 𝕜 => Normalized B))

/-- The restricted relation on normalized tuples is exactly the relation
of belonging to the same compact-group orbit. -/
theorem frame_eq_iff (B C : {B : Rep Q 𝕜 // Normalized B}) :
    Quotient.mk (orbit (fun B : Rep Q 𝕜 => Normalized B)) B = Quotient.mk (orbit (fun B : Rep Q 𝕜 => Normalized B)) C ↔
    ∃ g : Gauge Q 𝕜, IsOrthogonal g ∧ change B.val g = C.val := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact ⟨g, (change_normalized_iff B.property g).mp (hg.symm ▸ C.property), hg⟩
  · rintro ⟨g, _, hg⟩
    exact Quotient.sound ⟨g,hg⟩

def includeFrame (B : {B : Rep Q 𝕜 // Normalized B}) :
    {B : Rep Q 𝕜 // Generated B} := ⟨B.val, normalized_generated B.val B.property⟩

def project : Frames Q 𝕜 → Models Q 𝕜 :=
  Quotient.lift (fun B => Quotient.mk (orbit (fun B : Rep Q 𝕜 => Generated B)) (includeFrame B))
    (by rintro B C ⟨g,h⟩; exact Quotient.sound ⟨g,h⟩)

/-- Every model has a normalized representative, and two such representatives
give the same model exactly when their compact-group classes agree. -/
theorem project_bijective : Function.Bijective (project (Q := Q) (𝕜 := 𝕜)) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h B =>
      induction y using Quotient.inductionOn with
      | h C =>
        intro h
        change Quotient.mk (orbit (fun B : Rep Q 𝕜 => Generated B)) (includeFrame B) =
          Quotient.mk (orbit (fun B : Rep Q 𝕜 => Generated B)) (includeFrame C) at h
        obtain ⟨g,e⟩ := Quotient.exact h
        exact Quotient.sound ⟨g,e⟩
  · intro x
    induction x using Quotient.inductionOn with
    | h B =>
      refine ⟨Quotient.mk (orbit (fun B : Rep Q 𝕜 => Normalized B)) ⟨_, simultaneous_normalization B⟩, ?_⟩
      exact Eq.symm (Quotient.sound ⟨normalGauge B, rfl⟩)

/-- The equivalence of the two orbit sets is induced by inclusion. -/
def orbitEquiv : Frames Q 𝕜 ≃ Models Q 𝕜 := Equiv.ofBijective project project_bijective

/-- A continuous family of changes of basis gives a continuous family
of representations. Both matrices of the change are supplied explicitly. -/
theorem continuous_family {X : Type} [TopologicalSpace X] {B : X → Rep Q 𝕜}
    {g : X → Gauge Q 𝕜} (hB : Continuous B)
    (hg : ∀ v, Continuous fun x => (g x v).val)
    (hi : ∀ v, Continuous fun x => ((g x v)⁻¹).val) :
    Continuous (fun x => change (B x) (g x)) := by
  apply continuous_pi
  intro v
  have h : Continuous (fun x => B x v) := (continuous_apply v).comp hB
  have he : Continuous (fun x => frame (B x) v) :=
    continuous_matrix fun i j => h.matrix_elem i (Fintype.equivFin (Column Q v) (.inl j))
  have ha (a : Fin (Q.k v)) : Continuous (fun x => arrow (B x) v a) :=
    continuous_matrix fun i j => h.matrix_elem i
      (Fintype.equivFin (Column Q v) (.inr ⟨a,j⟩))
  apply continuous_matrix
  intro i j
  simp only [change, assemble, Matrix.of_apply]
  cases (Fintype.equivFin (Column Q v)).symm j with
  | inl k => exact ((hg v).matrix_mul he).matrix_elem i k
  | inr z => exact (((hg v).matrix_mul (ha z.1)).matrix_mul (hi _)).matrix_elem i z.2

theorem continuous_change (g : Gauge Q 𝕜) : Continuous (fun B => change B g) :=
  continuous_family (g := fun _ => g) continuous_id
    (fun _ => continuous_const) (fun _ => continuous_const)

end Divergence.Orbits
