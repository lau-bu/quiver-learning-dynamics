import Divergence.Intrinsic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Point convergence for Morse functions on a compact manifold.
We use the coordinate Hessian, viewed as a linear map to the dual. -/

noncomputable section
namespace Divergence.Morse
open Filter Topology Set Finset MeasureTheory Manifold Bundle
open scoped RealInnerProductSpace ContDiff ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    {F : M → ℝ}
local notation "𝓡" => 𝓘(ℝ, ℝ)

/-- At each critical point the second derivative in the centered chart
is an invertible map from the coordinate space to its dual. -/
def Nondegenerate (I : ModelWithCorners ℝ E H) (F : M → ℝ) : Prop :=
  ∀ x : M, mfderiv I 𝓡 F x = 0 → ∃ A : E ≃L[ℝ] (E →L[ℝ] ℝ),
    fderiv ℝ (fderiv ℝ (F ∘ (extChartAt I x).symm)) (extChartAt I x x) =
      (A : E →L[ℝ] (E →L[ℝ] ℝ))

variable [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- Nonsingularity alone isolates each critical point, without compactness. -/
theorem isolated (hF : ContMDiff I 𝓡 2 F) (h : Nondegenerate I F)
    (x : M) (hx : mfderiv I 𝓡 F x = 0) :
    ∀ᶠ y in 𝓝 x, mfderiv I 𝓡 F y = 0 → y = x := by
  let := FiniteDimensional.complete ℝ E
  let e := extChartAt I x
  have he : ∀ᶠ u in 𝓝 (e x), ContMDiffAt 𝓘(ℝ,E) I 2 e.symm u := by
    filter_upwards [eventually_eventually_nhds.mpr (extChartAt_target_mem_nhds (I := I) x)] with u hu
    exact (contMDiffWithinAt_extChartAt_symm_target _ (mem_of_mem_nhds hu)).contMDiffAt hu
  let d := fderiv ℝ (F ∘ e.symm)
  have hdc : ContDiffAt ℝ 1 d (e x) := by
    have hs : ContDiffAt ℝ 2 (F ∘ e.symm) (e x) :=
      contMDiffAt_iff_contDiffAt.mp ((hF _).comp _ he.self_of_nhds)
    exact hs.fderiv_right (by decide)
  obtain ⟨A,hA⟩ := h x hx
  have hd : HasStrictFDerivAt d (A : E →L[ℝ] (E →L[ℝ] ℝ)) (e x) := by
    rw [← hA]
    exact hdc.hasStrictFDerivAt (by decide)
  have hz : ∀ᶠ y in 𝓝 x, mfderiv I 𝓡 F y = 0 → d (e y) = 0 := by
    filter_upwards [(continuousAt_extChartAt (I := I) x).tendsto.eventually he,
      extChartAt_source_mem_nhds (I := I) x] with y hy hy'
    intro hzy
    unfold d
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ ((hF _).mdifferentiableAt (by decide))
      (hy.mdifferentiableAt (by decide)), e.left_inv hy', hzy]
    rfl
  filter_upwards [(continuousAt_extChartAt (I := I) x).tendsto.eventually
    hd.eventually_left_inverse,hz,extChartAt_source_mem_nhds (I := I) x] with y hi hy hy'
  intro hzy
  have hh : d (e y) = d (e x) := (hy hzy).trans (hz.self_of_nhds hx).symm
  apply e.injOn hy' (mem_of_mem_nhds (extChartAt_source_mem_nhds x))
  rw [← hi,hh,hd.localInverse_apply_image]

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- On a compact manifold a Morse function has only finitely many critical points. -/
theorem critical_finite (hF : ContMDiff I 𝓡 2 F) (h : Nondegenerate I F) :
    {x | mfderiv I 𝓡 F x = 0}.Finite := by
  rcases isEmpty_or_nonempty M with h0|hne
  · exact Set.toFinite _
  obtain ⟨frame,_⟩ := MeasurableFrame.exists_measurable (M := M) (I := I)
  obtain ⟨p,hp⟩ := Intrinsic.exists_gradient (I := I) F frame
  have hc := GradientNorm.continuous hF frame p hp
  have zero (x : M) : ‖p x‖ = 0 ↔ mfderiv I 𝓡 F x = 0 :=
    norm_eq_zero.trans (TheoremTwo.critical_iff frame hp x)
  have hh : {x | ‖p x‖ = 0}.Finite := by
    apply SGD.finite_zeros_of_isolated hc
    intro x hx
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (isolated hF h x ((zero x).mp hx))
    exact ⟨δ,hδ,fun y hy hz => hball (Metric.mem_ball.mpr hy) ((zero y).mp hz)⟩
  exact hh.subset (fun x hx => (zero x).mpr hx)

variable [Nonempty M] {Ω : Type*} [mΩ : MeasurableSpace Ω]
local notation "D" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Corollary 5. The gradient coordinates are constructed before the
law and the iterates are chosen. The limit is an intrinsic critical point. -/
theorem sgd (F : M → ℝ) (R : TangentBundle I M → M) (r : ℝ)
    (hr : 0 < r) (hF : ContMDiff I 𝓡 2 F) (h : Nondegenerate I F)
    (h0 : ∀ x, R ⟨x,0⟩ = x)
    (hR : ∀ q : TangentBundle I M, ‖q.2‖ ≤ r → ContMDiffAt I.tangent I 2 R q)
    (hId : ∀ (x : M) (v : TangentSpace I x),
      mfderiv 𝓡 I (fun s : ℝ => R ⟨x,s • v⟩) 0 1 = v)
    (hmetric : ∀ x y : M, edist x y ≤ riemannianEDist I x y) :
    {x | mfderiv I 𝓡 F x = 0}.Finite ∧
    ∃ (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D) (p : M → D),
      (∀ w : D, StronglyMeasurable
        (fun x : M => (⟨x,(frame x).symm w⟩ : TangentBundle I M))) ∧
      (∀ (x : M) (v : TangentSpace I x), mfderiv I 𝓡 F x v = ⟪p x,frame x v⟫) ∧
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ℱ : Filtration ℕ mΩ) (x : ℕ → Ω → M) (G : ℕ → Ω → D) (η : ℕ → ℝ) (B : ℝ),
        (∀ n, Measurable[ℱ n] (x n)) → (∀ n, StronglyMeasurable[ℱ (n+1)] (G n)) →
        (∀ n, μ[G n | ℱ n] =ᵐ[μ] fun ζ => p (x n ζ)) →
        0 < B → (∀ n, ∀ᵐ ζ ∂μ, ‖G n ζ‖ ≤ B) →
        (∀ n, 0 < η n * B ∧ η n * B ≤ r) →
        Tendsto (fun n => ∑ k ∈ Finset.range n, η k) atTop atTop →
        Summable (fun n => η n ^ 2) →
        (∀ n, ∀ᵐ ζ ∂μ, x (n+1) ζ = R ⟨x n ζ, (-η n) • (frame (x n ζ)).symm (G n ζ)⟩) →
        ∀ᵐ ζ ∂μ, ∃ a, mfderiv I 𝓡 F a = 0 ∧ Tendsto (fun n => x n ζ) atTop (𝓝 a) := by
  have fin := critical_finite hF h
  obtain ⟨frame,p,hm,hp,hc,_,_,applySGD⟩ :=
    Intrinsic.theorem_two (Ω := Ω) F R r hr hF h0 hR hId hmetric
  refine ⟨fin,frame,p,hm,hp,?_⟩
  intro μ _ ℱ x G η B hx hG hu hB hb hη hdiv hs step
  have fp : {x | p x = 0}.Finite := fin.subset fun x hx => (hc x).mp hx
  filter_upwards [(applySGD μ ℱ x G η B hx hG hu hB hb hη hdiv hs step).1] with ζ hζ
  obtain ⟨a,ha,hlim⟩ := hζ.2.2.2 fp
  exact ⟨a,(hc a).mp ha,hlim⟩

end Divergence.Morse
