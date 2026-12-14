import Divergence.TheoremTwo
import Divergence.MeasurableFrame
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Theorem 2 with the frame and gradient constructed internally

The choice of orthonormal coordinates makes the expectation in the
stochastic assumptions a conditional expectation in a fixed Euclidean
space. The coordinates need only be measurable. The constant for the
finite-horizon bound is also chosen before the stochastic assumptions.
-/

noncomputable section
namespace Divergence.Intrinsic

open Filter Topology Finset MeasureTheory Manifold Bundle InnerProductSpace
open scoped RealInnerProductSpace ProbabilityTheory ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [FiniteDimensional ℝ E]
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
local notation "D" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "𝓡" => 𝓘(ℝ, ℝ)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- In any orthonormal frame the differential has a representing
gradient vector, by real Riesz representation. -/
theorem exists_gradient (F : M → ℝ)
    (b : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D) :
    ∃ p : M → D, ∀ (x : M) (v : TangentSpace I x),
      mfderiv I 𝓘(ℝ,ℝ) F x v = ⟪p x,b x v⟫ := by
  let d (x : M) : D →L[ℝ] ℝ :=
    (mfderiv I 𝓘(ℝ,ℝ) F x).comp (b x).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun x => (toDual ℝ D).symm (d x),fun x v => ?_⟩
  have hr : ⟪(toDual ℝ D).symm (d x),b x v⟫ = d x (b x v) :=
    toDual_symm_apply
  exact ((congrArg (fun z => mfderiv I 𝓘(ℝ,ℝ) F x z) ((b x).symm_apply_apply v)).symm.trans
    hr.symm)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]

/-- All conclusions of Theorem 2 with a measurable frame chosen on
the given manifold. The differential is paired with the Riesz gradient
in that frame, and its zeros give the intrinsic critical set. -/
theorem theorem_two (F : M → ℝ) (R : TangentBundle I M → M) (r : ℝ)
    (hr : 0 < r) (hF : ContMDiff I 𝓡 2 F)
    (h0 : ∀ x, R ⟨x,0⟩ = x)
    (hR : ∀ q : TangentBundle I M, ‖q.2‖ ≤ r → ContMDiffAt I.tangent I 2 R q)
    (hId : ∀ (x : M) (v : TangentSpace I x),
      mfderiv 𝓡 I (fun s : ℝ => R ⟨x,s • v⟩) 0 1 = v)
    (hmetric : ∀ x y : M, edist x y ≤ riemannianEDist I x y) :
    ∃ (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D) (p : M → D),
      (∀ w : D, StronglyMeasurable
        (fun x : M => (⟨x,(frame x).symm w⟩ : TangentBundle I M))) ∧
      (∀ (x : M) (v : TangentSpace I x), mfderiv I 𝓡 F x v = ⟪p x,frame x v⟫) ∧
      (∀ x : M, p x = 0 ↔ mfderiv I 𝓡 F x = 0) ∧
    ∃ L ≥ (0 : ℝ), ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ) (x : ℕ → Ω → M) (G : ℕ → Ω → D) (η : ℕ → ℝ) (B : ℝ),
      (∀ n, Measurable[ℱ n] (x n)) → (∀ n, StronglyMeasurable[ℱ (n+1)] (G n)) →
      (∀ n, μ[G n | ℱ n] =ᵐ[μ] fun ζ => p (x n ζ)) →
      0 < B → (∀ n, ∀ᵐ ζ ∂μ, ‖G n ζ‖ ≤ B) →
      (∀ n, 0 < η n * B ∧ η n * B ≤ r) →
      Tendsto (fun n => ∑ k ∈ range n, η k) atTop atTop →
      Summable (fun n => η n ^ 2) →
      (∀ n, ∀ᵐ ζ ∂μ, x (n+1) ζ = R ⟨x n ζ, (-η n) • (frame (x n ζ)).symm (G n ζ)⟩) →
      Training.Limits μ x F p ∧ Training.Estimate μ x F p η L B := by
  obtain ⟨frame, hm⟩ := MeasurableFrame.exists_measurable (M := M) (I := I)
  obtain ⟨p, hp⟩ := exists_gradient (I := I) F frame
  exact ⟨frame,p,hm,hp,TheoremTwo.critical_iff frame hp,
    TheoremTwo.sgd R r hr hF h0 hR hId hmetric frame hm hp⟩

end Divergence.Intrinsic
