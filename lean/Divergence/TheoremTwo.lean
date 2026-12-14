import Divergence.CompactSGD
import Divergence.GradientNorm
import Divergence.Riemannian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Theorem 2 on a compact Riemannian manifold

An orthonormal frame is used only to express conditional expectations
of vectors in varying tangent fibers. We specify measurability by
requiring that every fixed coordinate vector define a measurable
section. The proof of gradient norm continuity is independent of this
choice. All analytic estimates are derived from the manifold hypotheses.
-/

noncomputable section
namespace Divergence.TheoremTwo

open Filter Topology Finset MeasureTheory Manifold Bundle
open scoped RealInnerProductSpace ProbabilityTheory ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun (x : M) => TangentSpace I x)]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {F : M → ℝ} {p : M → D}
  {Ω : Type*} [mΩ : MeasurableSpace Ω]

local notation "𝓡" => 𝓘(ℝ, ℝ)

omit [IsManifold I ∞ M] in
/-- The coordinate critical set is exactly the zero locus of the differential. -/
theorem critical_iff (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D)
    (hp : ∀ (x : M) (v : TangentSpace I x), mfderiv I 𝓡 F x v = ⟪p x,frame x v⟫)
    (x : M) : p x = 0 ↔ mfderiv I 𝓡 F x = 0 := by
  constructor
  · intro hx
    ext v
    rw [hp, hx, inner_zero_left]
    rfl
  · intro hx
    have h := hp x ((frame x).symm (p x))
    rw [hx, zero_apply, LinearIsometryEquiv.apply_symm_apply] at h
    have hi : ⟪p x,p x⟫ = (0 : ℝ) := h.symm
    exact inner_self_eq_zero.mp hi

variable [FiniteDimensional ℝ D] [MeasurableSpace M]

/-- Gradient coordinates are measurable in a measurable orthonormal frame. -/
theorem coordinates_measurable
    (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D)
    (hm : ∀ w : D, StronglyMeasurable
      (fun x : M => (⟨x,(frame x).symm w⟩ : TangentBundle I M)))
    (hF : ContMDiff I 𝓡 2 F)
    (hp : ∀ (x : M) (v : TangentSpace I x), mfderiv I 𝓡 F x v = ⟪p x,frame x v⟫) :
    StronglyMeasurable p := by
  let b := stdOrthonormalBasis ℝ D
  have e : p = fun x => ∑ i, ⟪b i,p x⟫ • b i := funext (fun x => (b.sum_repr' (p x)).symm)
  rw [e]
  refine Finset.stronglyMeasurable_fun_sum _ (fun i _ => ?_)
  have hh : StronglyMeasurable (fun x => ⟪b i,p x⟫) := by
    have he : (fun x => ⟪b i,p x⟫) =
        (fun q : TangentBundle I M => (mfderiv I 𝓡 F q.1 q.2 : ℝ)) ∘
        (fun x : M => (⟨x,(frame x).symm (b i)⟩ : TangentBundle I M)) := by
      funext x
      simp only [Function.comp_apply, hp, LinearIsometryEquiv.apply_symm_apply, real_inner_comm]
    rw [he]
    exact (GradientNorm.total_derivative hF).comp_stronglyMeasurable (hm (b i))
  exact hh.smul stronglyMeasurable_const

variable [BorelSpace M] [CompactSpace M] [Nonempty M] [FiniteDimensional ℝ E]
  [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]

/-- Theorem 2. The metric comparison holds with equality for the
Riemannian distance. It also allows the distance on different components
to be finite. The last assumption in the stochastic part is the actual
retraction update at the sampled gradient. -/
theorem sgd (R : TangentBundle I M → M) (r : ℝ)
    (hr : 0 < r) (hF : ContMDiff I 𝓡 2 F)
    (h0 : ∀ x, R ⟨x,0⟩ = x)
    (hR : ∀ q : TangentBundle I M, ‖q.2‖ ≤ r → ContMDiffAt I.tangent I 2 R q)
    (hId : ∀ (x : M) (v : TangentSpace I x),
      mfderiv 𝓡 I (fun s : ℝ => R ⟨x,s • v⟩) 0 1 = v)
    (hmetric : ∀ x y : M, edist x y ≤ riemannianEDist I x y)
    (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D)
    (hm : ∀ w : D, StronglyMeasurable
      (fun x : M => (⟨x,(frame x).symm w⟩ : TangentBundle I M)))
    (hp : ∀ (x : M) (v : TangentSpace I x), mfderiv I 𝓡 F x v = ⟪p x,frame x v⟫) :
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
  let _ : CompactSpace (Riemannian.UnitDisk I M) :=
    isCompact_iff_compactSpace.mp (Disk.compact (I := I) (M := M))
  have reg := Riemannian.regular_disk hF h0 hR hmetric
  have hd (a : Riemannian.UnitDisk I M) := (Riemannian.ray_derivative hr hF h0 hR hId a).trans
    (hp a.val.1 a.val.2)
  obtain ⟨L,hL,h⟩ := CompactSGD.theorem_two (Ω := Ω)
    (fun a : Riemannian.UnitDisk I M => a.val.1)
    (fun a => frame a.val.1 a.val.2)
    (fun a t => R ⟨a.val.1,t • a.val.2⟩) F p r
    hF.continuous (coordinates_measurable frame hm hF hp)
    (GradientNorm.continuous hF frame p hp) reg hd
  refine ⟨L,hL,?_⟩
  intro μ _ ℱ x G η B hx hG hu hB hb hη hdiv hs step
  apply h μ ℱ x G η B hx hG hu hB hb hη hdiv hs
  intro n
  filter_upwards [step n, hb n] with ζ hw hg
  let u := (frame (x n ζ)).symm (G n ζ)
  have hu' : ‖(-B⁻¹) • u‖ ≤ 1 := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB),
      inv_mul_le_iff₀ hB, mul_one]
    simpa only [u, LinearIsometryEquiv.norm_map] using hg
  refine ⟨⟨⟨x n ζ, (-B⁻¹) • u⟩,hu'⟩,rfl,?_,?_⟩
  · change B • frame (x n ζ) ((-B⁻¹) • u) = -G n ζ
    have hlin : frame (x n ζ) ((-B⁻¹) • u) = (-B⁻¹) • frame (x n ζ) u :=
      (frame (x n ζ)).map_smul _ _
    rw [hlin, show frame (x n ζ) u = G n ζ from (frame (x n ζ)).apply_symm_apply _,
      smul_smul, mul_neg, mul_inv_cancel₀ hB.ne', neg_smul, one_smul]
  · change x (n+1) ζ = R ⟨x n ζ, (η n * B) • ((-B⁻¹) • u)⟩
    rw [smul_smul, mul_assoc, mul_neg, mul_inv_cancel₀ hB.ne', mul_neg_one]
    exact hw

end Divergence.TheoremTwo
