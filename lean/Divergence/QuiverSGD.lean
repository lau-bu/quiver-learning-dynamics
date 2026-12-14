import Divergence.QuiverSGDLift

/-! SGD on compact quiver models. The loss and each sample are functions
of the represented model, pulled back along the orbit projection pr.
The standard smooth structure on the product, its polar retraction and
the induced metric on the quotient are explicit geometric inputs. -/

open Filter Topology Set MeasureTheory ProbabilityTheory Manifold Bundle
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Divergence.QuiverSGD
open QuiverSGDMatrix QuiverSGDProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
    {V : Type} [Fintype V] {Q : Paths.Shape V} {𝕜 : Type} [RCLike 𝕜]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Type*} [mS : MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

local notation "𝓡" => 𝓘(ℝ,ℝ)
local notation "D" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'}
    {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold K ∞ N]
    [RiemannianBundle (fun y : N => TangentSpace K y)]
    [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace K y)]
    [FiniteDimensional ℝ E'] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [Nonempty N]

local notation "D'" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E'))

set_option maxHeartbeats 1600000 in
/-- Corollary 6. The matrix recursion with fresh draws satisfies the
almost sure conclusions of Theorem 2 on both spaces. If the critical set
of F on the quotient is finite then the represented models converge to
a single critical point, even if the limiting fiber is infinite. -/
theorem sgd (P : Product Q 𝕜 I M) (R : TangentBundle I M → M) (r : ℝ)
    (hr : 0 < r) (polar : IsPolar P R)
    (h0 : ∀ x, R ⟨x,0⟩ = x)
    (hR : ContMDiff I.tangent I 2 R)
    (hId : ∀ (x : M) (v : TangentSpace I x),
      mfderiv 𝓡 I (fun s : ℝ => R ⟨x,s • v⟩) 0 1 = v)
    (hmetric : ∀ x y : M, edist x y ≤ riemannianEDist I x y)
    (pr : M → N) (hsu : Submersion I K pr) (hpr : ContMDiff I K 2 pr)
    (F : N → ℝ) (hF : ContMDiff K 𝓡 2 F)
    (f : S → N → ℝ) (hf : ∀ u, ContMDiff I 𝓡 2 (f u ∘ pr))
    (hmf : ∀ x, Measurable (fun u => f u x))
    (hint : ∀ x, Integrable (fun u => f u x) ν)
    (hmean : ∀ x, ∫ u, f u x ∂ν = F x)
    (A : S → M → Paths.Rep Q 𝕜) (hA : ∀ u, Ambient P (f u ∘ pr) (A u))
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → S) (x : ℕ → Ω → M)
    (η : ℕ → ℝ) (B : ℝ)
    (hx₀ : Measurable[ℱ 0] (x 0)) (hξ : ∀ n, Measurable[ℱ (n+1)] (ξ n))
    (law : ∀ n, μ.map (ξ n) = ν)
    (ind : ∀ n, Indep (ℱ n) (MeasurableSpace.comap (ξ n) mS) μ)
    (hB : 0 < B) (hb : ∀ᵐ u ∂ν, ∀ (y : M) (v : TangentSpace I y),
      |@id ℝ (mfderiv I 𝓡 (f u ∘ pr) y v)| ≤ B * ‖v‖)
    (hη : ∀ n, 0 < η n * B ∧ η n * B ≤ r)
    (hdiv : Tendsto (fun n => ∑ k ∈ Finset.range n, η k) atTop atTop)
    (hs : Summable (fun n => η n ^ 2))
    (upd : ∀ n ζ, P.rows (x (n+1) ζ) =
      Update.step (P.rows (x n ζ)) (A (ξ n ζ) (x n ζ)) (η n)) :
    ∃ (b : ∀ y : M, TangentSpace I y ≃ₗᵢ[ℝ] D)
      (e : ∀ y : N, TangentSpace K y ≃ₗᵢ[ℝ] D') (p : M → D) (q : N → D'),
      (∀ (y : M) (v : TangentSpace I y), mfderiv I 𝓡 (F ∘ pr) y v = ⟪p y,b y v⟫) ∧
      (∀ (y : N) (v : TangentSpace K y), mfderiv K 𝓡 F y v = ⟪q y,e y v⟫) ∧
      (∀ y, q y = 0 ↔ mfderiv K 𝓡 F y = 0) ∧
      Training.Limits μ x (F ∘ pr) p ∧ Training.Limits μ (fun n ζ => pr (x n ζ)) F q ∧
      ({y | mfderiv K 𝓡 F y = 0}.Finite →
        ∀ᵐ ζ ∂μ, ∃ y, mfderiv K 𝓡 F y = 0 ∧ Tendsto (fun n => pr (x n ζ)) atTop (𝓝 y)) := by
  obtain ⟨b,p,hp,_,hl,hstep⟩ := QuiverSGDLift.sgd P R r hr polar h0 hR hId hmetric
    (F ∘ pr) (hF.comp hpr) (fun u => f u ∘ pr) hf (fun y => hmf (pr y))
    (fun y => hint (pr y)) (fun y => hmean (pr y)) A hA ℱ ξ x η B hx₀ hξ law ind hB hb hη
    hdiv hs upd
  obtain ⟨e,_⟩ := MeasurableFrame.exists_measurable (M := N) (I := K)
  obtain ⟨q,hq⟩ := Intrinsic.exists_gradient (I := K) F e
  have hc := TheoremTwo.critical_iff e hq
  have he := same_norm hsu (hpr.mdifferentiable (by decide))
    (hF.mdifferentiable (by decide)) b e p q hp hq
  have lim := project hpr.continuous (GradientNorm.continuous hF e q hq) he hl hstep
  refine ⟨b,e,p,q,hp,hq,hc,hl,lim,?_⟩
  intro fin
  have hfin : {y | q y = 0}.Finite := fin.subset fun y hy => (hc y).mp hy
  filter_upwards [lim] with ζ hζ
  obtain ⟨a,ha,hlim⟩ := hζ.2.2.2 hfin
  exact ⟨a,(hc a).mp ha,hlim⟩

end Divergence.QuiverSGD
