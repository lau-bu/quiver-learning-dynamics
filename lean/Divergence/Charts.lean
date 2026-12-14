import Divergence.Moduli
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Sections 5 and 7. Selecting and switching path bases.
Adapted from the basis extraction in SmoothPathGram.lean and the chart
changes in GITPathCharts.lean and FlatNetworkChart.lean, in the Lean
supplement to Jeffreys and Lau. Here the same coordinates are applied to
the row model used for training, over either ℝ or ℂ. -/
open Matrix Divergence.Paths Divergence.Orbits Divergence.Moduli
open scoped Matrix ComplexOrder
noncomputable section
namespace Divergence.Charts

variable {V : Type} {Q : Shape V} {𝕜 : Type} [RCLike 𝕜]

/-- A choice of d v path columns for each v. -/
abbrev Choice (Q : Shape V) := ∀ v, Fin (Q.d v) → Paths.Path Q v

def pivot (P : Choice Q) (B : Rep Q 𝕜) (v : V) :=
  (paths B v).submatrix id (P v)

def Good (P : Choice Q) (B : Rep Q 𝕜) : Prop := ∀ v, IsUnit (pivot P B v)

/-- A pivot at every vertex exists precisely for generated tuples. -/
theorem chart_cover (B : Rep Q 𝕜) : Generated B ↔ ∃ P : Choice Q, Good P B := by
  classical
  constructor
  · intro h
    have aux (v : V) : ∃ p : Fin (Q.d v) → Paths.Path Q v,
        IsUnit ((paths B v).submatrix id p) := by
      let c := (paths B v).col
      have hspan : Submodule.span 𝕜 (Set.range c) = ⊤ := by
        rw [show c = (paths B v).col from rfl, ← Matrix.range_mulVecLin]
        exact LinearMap.range_eq_top.mpr (h v)
      obtain ⟨κ, a, -, ha, hind⟩ := exists_linearIndependent' 𝕜 c
      let basis : Module.Basis κ 𝕜 (Fin (Q.d v) → 𝕜) :=
        Module.Basis.mk hind (by rw [ha,hspan])
      let _ : Finite κ := Module.Finite.finite_basis basis
      let _ : Fintype κ := Fintype.ofFinite κ
      have card : Fintype.card (Fin (Q.d v)) = Fintype.card κ := by
        rw [← Module.finrank_eq_card_basis basis, Module.finrank_fintype_fun_eq_card]
      let i : Fin (Q.d v) ≃ κ := Fintype.equivOfCardEq card
      refine ⟨a ∘ i, ?_⟩
      rw [← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
      exact hind.comp i i.injective
    choose P hP using aux
    exact ⟨P,hP⟩
  · rintro ⟨P,hP⟩ v
    change Function.Surjective (paths B v).mulVecLin
    rw [← LinearMap.range_eq_top,Matrix.range_mulVecLin]
    have e : LinearMap.range (pivot P B v).mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hP v))
    rw [Matrix.range_mulVecLin] at e
    apply top_unique
    rw [← e]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨P v j,rfl⟩

/-- Nonvanishing of finitely many determinants defines an open set. -/
theorem chart_open [Finite V] (P : Choice Q) : IsOpen {B : Rep Q 𝕜 | Good P B} := by
  have hopen (v : V) : IsOpen {B : Rep Q 𝕜 | IsUnit (pivot P B v)} := by
    have hc : Continuous (fun B : Rep Q 𝕜 => pivot P B v) :=
      continuous_matrix fun i j => (continuous_apply i).comp (continuous_path (P v j))
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact isOpen_ne_fun hc.matrix_det continuous_const
  exact (show {B : Rep Q 𝕜 | Good P B} = ⋂ v, {B | IsUnit (pivot P B v)} by
    ext; simp [Good]) ▸ isOpen_iInter_of_finite hopen

theorem pivot_change (P : Choice Q) (B : Rep Q 𝕜) (g : Gauge Q 𝕜) (v : V) :
    pivot P (change B g) v = (g v).val * pivot P B v := by
  unfold pivot
  rw [paths_covariance]
  rfl

/-- Use the inverse path basis at each vertex. -/
def basisChange {P : Choice Q} {B : Rep Q 𝕜} (h : Good P B) : Gauge Q 𝕜 :=
  fun v => (h v).unit⁻¹

def inChart {P : Choice Q} {B : Rep Q 𝕜} (h : Good P B) :=
  change B (basisChange h)

variable {P R : Choice Q} {B C : Rep Q 𝕜}

theorem identity_pivots (h : Good P B) (v : V) : pivot P (inChart h) v = 1 := by
  rw [inChart,pivot_change]
  exact (h v).unit.inv_val

theorem unique_pivots (g : Gauge Q 𝕜) (h : ∀ v, pivot P B v = 1)
    (h' : ∀ v, pivot P (change B g) v = 1) : g = 1 := by
  funext v
  apply Units.ext
  simpa only [pivot_change,h,Matrix.mul_one,Pi.one_apply,Units.val_one] using h' v

/-- In the special case of paths of length zero, D is the selected
framing block. The formula is D_head⁻¹ A D_tail, including both endpoints. -/
theorem arrow_coordinate (h : Good P B) (v : V) (a : Fin (Q.k v)) :
    arrow (inChart h) v a =
      (pivot P B v)⁻¹ * arrow B v a * pivot P B (Q.tail v a) := by
  unfold inChart change
  rw [arrow_assemble]
  simp only [basisChange, inv_inv, Matrix.coe_units_inv, IsUnit.unit_spec]

theorem frame_coordinate (h : Good P B) (v : V) :
    frame (inChart h) v = (pivot P B v)⁻¹ * frame B v := by
  unfold inChart change
  rw [frame_assemble]
  simp only [basisChange, Matrix.coe_units_inv, IsUnit.unit_spec]

/-- The switch is a single change of basis and hence preserves the model. -/
def transition (hP : Good P B) (hR : Good R B) : Gauge Q 𝕜 :=
  basisChange hR * (basisChange hP)⁻¹

theorem switch_chart (hP : Good P B) (hR : Good R B) :
    change (inChart hP) (transition hP hR) = inChart hR := by
  rw [inChart, transition, change_comp, mul_assoc, inv_mul_cancel, mul_one, inChart]

/-- On a triple overlap two successive chart changes equal the direct change. -/
theorem cocycle {S : Choice Q} (hP : Good P B) (hR : Good R B) (hS : Good S B) :
    transition hR hS * transition hP hR = transition hP hS := by
  simp [transition,mul_assoc]

theorem inChart_generated (h : Good P B) : Generated (inChart h) :=
  (chart_cover _).mpr ⟨P, fun v => by rw [identity_pivots]; exact isUnit_one⟩

theorem same_model (hP : Good P B) (hR : Good R B) :
    Quotient.mk (orbit (fun C : Rep Q 𝕜 => Generated C)) ⟨inChart hP, inChart_generated hP⟩ =
    Quotient.mk (orbit (fun C : Rep Q 𝕜 => Generated C)) ⟨inChart hR, inChart_generated hR⟩ :=
  Quotient.sound ⟨transition hP hR, switch_chart hP hR⟩

/-- The Euclidean chart of Section 5.2 uses external columns only. -/
def framingChoice (j : ∀ v, Fin (Q.d v) → Fin (Q.f v)) : Choice Q :=
  fun v k => .root v (j v k)

theorem framing_pivot (B : Rep Q 𝕜) (j : ∀ v, Fin (Q.d v) → Fin (Q.f v)) (v : V) :
    pivot (framingChoice (Q := Q) j) B v = (frame B v).submatrix id (j v) := rfl

/-- Changing the pivot and then restoring it recovers the original chart
representative. No update of the represented model occurs in this step. -/
theorem switch_back (hP : Good P B) (hR : Good R B) :
    change (change (inChart hP) (transition hP hR)) (transition hR hP) = inChart hP := by
  rw [switch_chart, switch_chart]

end Divergence.Charts
