import Divergence.TreeInput
import Divergence.TreeSphere
import Divergence.Collar

/-! The two steps of the generic tree theorem are connected here.
A face is parametrized by normalized frames, so η may be many-to-one.
The local flow chart at regular points and the change of time are
standard smooth geometry. No invariant set or global crossing is assumed. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Divergence.TreeFlow
open Divergence.Tree Divergence.TreeGeneric Divergence.TreeInput
open Divergence.Collar Divergence.CollarGeometry Divergence.CollarInvariant
open Divergence.CollarCrossing

variable {D G H T M E : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace T]
    [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]

/-- F has nonzero differential at every minimum on the face, witnessed
by a two-sided variation in the pivot coordinate. -/
def Regular (F : M → ℝ) (η : D → M) : Prop :=
  ∀ y, (∀ z, F (η y) ≤ F (η z)) → ∃ c : ℝ → M, c 0 = η y ∧ ContinuousAt c 0 ∧
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (F ∘ c) v 0

/-- Along the root circle, J is the reduction in squared error. The
constants b and l allow both a sum and a mean of squared errors. -/
def Circle (A : Data D G H) (U : G →L[ℝ] H) (h : H) (F : M → ℝ) (η : D → M) : Prop :=
  ∃ b l : ℝ, 0 < l ∧ ∀ y, ∃ c : ℝ → M, c 0 = η y ∧ ContinuousAt c 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), F (c t) = b - l *
      (‖Real.sqrt (1-t*t) • Tree.residual A U y + t • h‖^2 - (1-t*t)*A.penalty y)

omit [T2Space M] in
theorem regular {A : Data D G H} {U : G →L[ℝ] H} {h : H} {F : M → ℝ} {η : D → M}
    (model : Circle A U h F η) (good : (U,h) ∈ Good A) : Regular F η := by
  obtain ⟨b,l,hl,c⟩ := model
  have r (y) : F (η y) = b - l * score A U y := by
    obtain ⟨p,hp,_,eq⟩ := c y
    simpa [hp,score] using eq.self_of_nhds
  intro y hy
  obtain ⟨p,hp,hc,eq⟩ := c y
  obtain ⟨a,ha⟩ := (maximum A U).1
  have hw : wins A U y := by
    refine le_antisymm ((maximum A U).2 y) ?_
    have m := hy a
    rw [r,r,show score A U a = _ from ha] at m
    apply le_of_mul_le_mul_left _ hl
    linarith only [m]
  have dr := TreeSphere.normal (Tree.residual A U y) h (A.penalty y)
  refine ⟨p,hp,hc,_,?_,((dr.const_mul l).const_sub b).congr_of_eventuallyEq eq⟩
  simpa only [neg_ne_zero,Tree.residual] using
    neg_ne_zero.mpr (mul_ne_zero hl.ne' (mul_ne_zero two_ne_zero (good y hw)))

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ H]
    [MeasurableSpace (G →L[ℝ] H)] [BorelSpace (G →L[ℝ] H)]
    [Nontrivial H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace T] [BorelSpace T]

/-- Proposition 4(ii) for one pivot. TreeInput.pivots intersects the
sets for the finitely many pivot choices. The arguments in charts
are local consequences of smooth flows and the inverse function theorem. -/
theorem divergence (A : T → Data D G H)
    (hx : Continuous (fun p : T × D => (A p.1).x p.2))
    (hg : Continuous (fun p : T × D => (A p.1).g p.2))
    (hp : Continuous (fun p : T × D => (A p.1).penalty p.2))
    (hv : ∀ t, Variations (A t)) (rho : Measure T) [SigmaFinite rho] [rho.IsOpenPosMeasure]
    (μ : Measure (G →L[ℝ] H)) [μ.IsAddHaarMeasure] (ν : Measure H) [ν.IsAddHaarMeasure]
    (F : T × (G →L[ℝ] H) × H → M → ℝ) (η : D → M) (χ : E → M)
    (φ : T × (G →L[ℝ] H) × H → M → ℝ → M)
    (model : ∀ z, Circle (A z.1) z.2.1 z.2.2 (F z) η)
    (smooth : ∀ z, ContDiff ℝ 2 (F z ∘ χ))
    (charts : ∀ z, Regular (F z) η → ∃ B : LocalChart (F z) η,
      Coordinates B χ ∧ Nonempty (Clock B (φ z))) :
    IsOpen (allGood A) ∧ Dense (allGood A) ∧ (rho.prod (μ.prod ν)) (allGood A)ᶜ = 0 ∧
      ∀ z ∈ allGood A, ∃ B : LocalChart (F z) η, ∃ S : Set E,
        IsClosed S ∧ (interior S).Nonempty ∧
        Flow.ForwardInvariant S (fun x => -gradient (F z ∘ χ) x) ∧
        ∀ x ∈ S, Divergent (F z) χ S x ∧ Crosses B (φ z) (χ x) := by
  obtain ⟨o,d,n⟩ := generic_inputs A hx hg hp hv rho μ ν
  refine ⟨o,d,n,fun z hz => ?_⟩
  obtain ⟨B,C,⟨K⟩⟩ := charts z (regular (model z) hz)
  exact ⟨B,Collar.divergence B C K (smooth z)⟩

end Divergence.TreeFlow
