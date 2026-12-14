import Divergence.QuiverSGDMean
import Divergence.QuiverSGDFresh
import Divergence.QuiverSGDMatrix
import Divergence.QuiverSGDProjection

/-! Polar SGD on a product of normalized frames. The serial recursion
and the initial state suffice for measurability of the iterates. No
unbiasedness assumption on gradients occurs in the statement. -/

open Filter Topology Set MeasureTheory ProbabilityTheory Manifold Bundle
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Divergence.QuiverSGDLift
open QuiverSGDMatrix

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

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [Nonempty M] [FiniteDimensional ℝ E] [CompactSpace M] in
private theorem adapted_step [MeasurableSpace D] [BorelSpace D] (R : TangentBundle I M → M) (hc : Continuous R)
    (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D)
    (hm : ∀ w : D, StronglyMeasurable
      (fun x : M => (⟨x,(frame x).symm w⟩ : TangentBundle I M))) :
    Measurable (fun p : D × M => R ⟨p.2,(frame p.2).symm p.1⟩) := by
  have hr (x : M) : Continuous (fun w : D => R ⟨x,(frame x).symm w⟩) := by
    have hc' : Continuous (fun v : TangentSpace I x => (⟨x,v⟩ : TangentBundle I M)) :=
      FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x
    exact hc.comp (hc'.comp (frame x).symm.continuous)
  exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun w x => R ⟨x,(frame x).symm w⟩) hr
    (fun w => hc.comp_stronglyMeasurable (hm w))).measurable

set_option maxHeartbeats 1800000 in
/-- Product part of Corollary 6. At any step the randomness is a sample
independent of the sigma algebra containing the initialization and past
samples. The directional bound is the dual form of a gradient norm bound. -/
theorem sgd (P : Product Q 𝕜 I M) (R : TangentBundle I M → M) (r : ℝ)
    (hr : 0 < r) (polar : IsPolar P R)
    (h0 : ∀ x, R ⟨x,0⟩ = x)
    (hR : ContMDiff I.tangent I 2 R)
    (hId : ∀ (x : M) (v : TangentSpace I x),
      mfderiv 𝓡 I (fun s : ℝ => R ⟨x,s • v⟩) 0 1 = v)
    (hmetric : ∀ x y : M, edist x y ≤ riemannianEDist I x y)
    (F : M → ℝ) (hF : ContMDiff I 𝓡 2 F)
    (f : S → M → ℝ) (hf : ∀ u, ContMDiff I 𝓡 2 (f u))
    (hmf : ∀ x, Measurable (fun u => f u x))
    (hint : ∀ x, Integrable (fun u => f u x) ν)
    (hmean : ∀ x, ∫ u, f u x ∂ν = F x)
    (A : S → M → Paths.Rep Q 𝕜) (hA : ∀ u, Ambient P (f u) (A u))
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → S) (x : ℕ → Ω → M)
    (η : ℕ → ℝ) (B : ℝ)
    (hx₀ : Measurable[ℱ 0] (x 0)) (hξ : ∀ n, Measurable[ℱ (n+1)] (ξ n))
    (law : ∀ n, μ.map (ξ n) = ν)
    (ind : ∀ n, Indep (ℱ n) (MeasurableSpace.comap (ξ n) mS) μ)
    (hB : 0 < B) (hb : ∀ᵐ u ∂ν, ∀ (y : M) (v : TangentSpace I y),
      |@id ℝ (mfderiv I 𝓡 (f u) y v)| ≤ B * ‖v‖)
    (hη : ∀ n, 0 < η n * B ∧ η n * B ≤ r)
    (hdiv : Tendsto (fun n => ∑ k ∈ Finset.range n, η k) atTop atTop)
    (hs : Summable (fun n => η n ^ 2))
    (upd : ∀ n ζ, P.rows (x (n+1) ζ) =
      Update.step (P.rows (x n ζ)) (A (ξ n ζ) (x n ζ)) (η n)) :
    ∃ (frame : ∀ y : M, TangentSpace I y ≃ₗᵢ[ℝ] D) (p : M → D),
      (∀ (y : M) (v : TangentSpace I y), mfderiv I 𝓡 F y v = ⟪p y,frame y v⟫) ∧
      (∀ y, p y = 0 ↔ mfderiv I 𝓡 F y = 0) ∧
      Training.Limits μ x F p ∧
      ∀ᵐ ζ ∂μ, Tendsto (fun n => dist (x (n+1) ζ) (x n ζ)) atTop (𝓝 0) := by
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  have hreg : ∀ q : TangentBundle I M, ‖q.2‖ ≤ r → ContMDiffAt I.tangent I 2 R q :=
    fun q _ => hR q
  obtain ⟨frame,p,hm,hp,hz,_,_,applySGD⟩ :=
    Intrinsic.theorem_two (Ω := Ω) F R r hr hF h0 hreg hId hmetric
  choose g hg using fun u => Intrinsic.exists_gradient (I := I) (f u) frame
  let G := fun y u => g u y
  have hG (y : M) u (v : TangentSpace I y) : mfderiv I 𝓡 (f u) y v = ⟪G y u,frame y v⟫ :=
    hg u y v
  have bound : ∀ᵐ u ∂ν, ∀ y : M, ‖G y u‖ ≤ B := by
    filter_upwards [hb] with u hu
    intro y
    have h := hu y ((frame y).symm (G y u))
    rw [hG,id,LinearIsometryEquiv.apply_symm_apply,real_inner_self_eq_norm_sq,
      abs_of_nonneg (sq_nonneg _),LinearIsometryEquiv.norm_map] at h
    nlinarith [norm_nonneg (G y u)]
  have mg := QuiverSGDMean.measurable hr h0 hR.continuous hreg hId frame hm hf hG
    (fun y => (hmf y).stronglyMeasurable)
  have mean := QuiverSGDMean.mean hr h0 hreg hId frame hF hp hf hG
    (fun y => mg.comp_measurable (measurable_const.prodMk measurable_id)) hmean hint hB bound
  let Y := fun n ζ => G (x n ζ) (ξ n ζ)
  have st (n : ℕ) (ζ : Ω) :
      x (n+1) ζ = R ⟨x n ζ,(-η n) • (frame (x n ζ)).symm (Y n ζ)⟩ := by
    apply P.injective
    rw [upd]
    exact (update P polar (hA (ξ n ζ)) frame (x n ζ) (Y n ζ) (hG _ _) _).symm
  have my (n) (hx : Measurable[ℱ n] (x n)) : StronglyMeasurable[ℱ (n+1)] (Y n) :=
    mg.comp_measurable ((hx.mono (ℱ.mono (Nat.le_succ n)) le_rfl).prodMk (hξ n))
  have hx (n) : Measurable[ℱ n] (x n) := by
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      have ma := adapted_step R hR.continuous frame hm
      have hh := ma.comp (((measurable_const (a := -η n)).smul (my n ih).measurable).prodMk (ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl))
      change Measurable[ℱ (n+1)] (fun ζ => R ⟨x n ζ,(frame (x n ζ)).symm
        ((-η n) • Y n ζ)⟩) at hh
      simp only [LinearIsometryEquiv.map_smul] at hh
      rw [show x (n+1) = _ from funext (st n)]
      exact hh
  have fact (n : ℕ) := QuiverSGDFresh.fresh ℱ n (hx n) ((hξ n).mono (ℱ.le _) le_rfl)
    (law n) (ind n) mg bound (TheoremTwo.coordinates_measurable frame hm hF hp) mean
  have bb (n) : ∀ᵐ ζ ∂μ, ‖Y n ζ‖ ≤ B := (fact n).1
  have hh (n) := Eventually.of_forall (f := ae μ) (st n)
  refine ⟨frame,p,hp,hz,?_,?_⟩
  · exact (applySGD μ ℱ x Y η B hx (fun n => my n (hx n)) (fun n => (fact n).2)
      hB bb hη hdiv hs hh).1
  · exact QuiverSGDProjection.steps hF h0 hreg hmetric frame hB bb hη hs hh

end Divergence.QuiverSGDLift
