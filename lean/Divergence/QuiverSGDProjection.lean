import Divergence.Intrinsic

/-! From almost sure estimates on normalized frames to convergence of
the represented models. We project the limits directly. This avoids
choosing a smooth global section of a quotient or differentiating a
state-dependent choice of representatives. -/

open Filter Topology Set MeasureTheory Manifold Bundle
open scoped RealInnerProductSpace ContDiff ProbabilityTheory
noncomputable section
namespace Divergence.QuiverSGDProjection

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
    {D A : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
local notation "𝓡" => 𝓘(ℝ,ℝ)

section Metric

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ E' H'}
    [ChartedSpace H M] [ChartedSpace H' N]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [RiemannianBundle (fun y : N => TangentSpace K y)]

/-- The induced metric makes the adjoint of the differential of the
projection an isometric lift of tangent vectors. -/
def Submersion (I : ModelWithCorners ℝ E H) (K : ModelWithCorners ℝ E' H')
    (pr : M → N) [RiemannianBundle (fun x : M => TangentSpace I x)]
    [RiemannianBundle (fun y : N => TangentSpace K y)] : Prop :=
  ∀ x : M, ∃ lift : TangentSpace K (pr x) →ₗᵢ[ℝ] TangentSpace I x,
    ∀ u v, ⟪lift u,v⟫ = ⟪u,mfderiv I K pr x v⟫

/-- The gradient of an invariant loss is the horizontal lift of the
quotient gradient. In particular their lengths coincide. -/
theorem same_norm {pr : M → N} {F : N → ℝ} (hm : Submersion I K pr)
    (hpr : MDifferentiable I K pr) (hf : MDifferentiable K 𝓡 F)
    (b : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D)
    (e : ∀ y : N, TangentSpace K y ≃ₗᵢ[ℝ] A) (p : M → D) (q : N → A)
    (hp : ∀ (x : M) (v : TangentSpace I x), mfderiv I 𝓡 (F ∘ pr) x v = ⟪p x,b x v⟫)
    (hq : ∀ (y : N) (v : TangentSpace K y), mfderiv K 𝓡 F y v = ⟪q y,e y v⟫) (x : M) :
    ‖p x‖ = ‖q (pr x)‖ := by
  obtain ⟨lift,h⟩ := hm x
  have hg : p x = b x (lift ((e (pr x)).symm (q (pr x)))) := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨v,rfl⟩ := (b x).surjective w
    rw [← hp, mfderiv_comp_apply x (hf _) (hpr _), hq,
      LinearIsometryEquiv.inner_map_map,h]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (e (pr x)).inner_map_map ((e (pr x)).symm (q (pr x))) (mfderiv I K pr x v)
  rw [hg,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,LinearIsometryEquiv.norm_map]

end Metric

omit [InnerProductSpace ℝ D] [InnerProductSpace ℝ A] in
/-- The projected sequence approaches the quotient critical set. Finite
criticality is required only downstairs, even when all critical fibers
upstairs have positive dimension. -/
theorem project [CompactSpace M] [CompactSpace N] {pr : M → N} (hpr : Continuous pr)
    {p : M → D} {q : N → A} (hc : Continuous fun y => ‖q y‖)
    (he : ∀ x, ‖p x‖ = ‖q (pr x)‖) {F : N → ℝ} {x : ℕ → Ω → M}
    (hl : Training.Limits μ x (F ∘ pr) p)
    (hs : ∀ᵐ ζ ∂μ, Tendsto (fun n => dist (x (n+1) ζ) (x n ζ)) atTop (𝓝 0)) :
    Training.Limits μ (fun n ζ => pr (x n ζ)) F q := by
  filter_upwards [hl,hs] with ζ hζ hstep
  let y := fun n => pr (x n ζ)
  have hlim : Tendsto (fun n => ‖q (y n)‖) atTop (𝓝 0) :=
    hζ.2.1.congr fun n => he _
  have hdist : Tendsto (fun n => dist (y (n+1)) (y n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε heps
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hpr) ε heps
    filter_upwards [hstep.eventually (gt_mem_nhds hδ)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    exact h hn
  have hd := SGD.distance_to_zeros (x := y) hc hlim
  have hp := SGD.converges_to_one_zero (x := y) hc hlim hdist
  exact ⟨hζ.1,hlim,by simpa only [norm_eq_zero,y] using hd,
    by simpa only [norm_eq_zero,y] using hp⟩

section Steps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The polar steps have lengths tending to zero. We only need smoothness
near the allowed disk and a bound on the sampled gradient. -/
theorem steps {R : TangentBundle I M → M} {r B : ℝ} {F : M → ℝ}
    (hF : ContMDiff I 𝓡 2 F) (h0 : ∀ x, R ⟨x,0⟩ = x)
    (hR : ∀ q : TangentBundle I M, ‖q.2‖ ≤ r → ContMDiffAt I.tangent I 2 R q)
    (hmetric : ∀ x y : M, edist x y ≤ riemannianEDist I x y)
    (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D)
    {x : ℕ → Ω → M} {η : ℕ → ℝ} {G : ℕ → Ω → D}
    (hB : 0 < B) (hb : ∀ n, ∀ᵐ ζ ∂μ, ‖G n ζ‖ ≤ B)
    (hη : ∀ n, 0 < η n * B ∧ η n * B ≤ r)
    (hs : Summable (fun n => η n ^ 2))
    (step : ∀ n, ∀ᵐ ζ ∂μ, x (n+1) ζ = R ⟨x n ζ, (-η n) • (frame (x n ζ)).symm (G n ζ)⟩) :
    ∀ᵐ ζ ∂μ, Tendsto (fun n => dist (x (n+1) ζ) (x n ζ)) atTop (𝓝 0) := by
  let _ : CompactSpace (Riemannian.UnitDisk I M) :=
    isCompact_iff_compactSpace.mp (Disk.compact (I := I) (M := M))
  obtain ⟨_,_,C,_,est⟩ := Retraction.uniform (Riemannian.regular_disk hF h0 hR hmetric)
  have hz : Tendsto η atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds (sq_pos_of_pos he))] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_pos (pos_of_mul_pos_left (hη n).1 hB.le)]
    exact lt_of_not_ge fun hge => (not_le.mpr hn) (pow_le_pow_left₀ he.le hge 2)
  have hlim : Tendsto (fun n => C * (η n * B)) atTop (𝓝 0) := by
    simpa using (hz.mul_const B).const_mul C
  filter_upwards [ae_all_iff.mpr step, ae_all_iff.mpr hb] with ζ hd hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => dist_nonneg) (fun n => ?_)
  let u := (frame (x n ζ)).symm (G n ζ)
  have hu : ‖(-B⁻¹) • u‖ ≤ 1 := by
    rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hB),
      inv_mul_le_iff₀ hB,mul_one]
    simpa only [u,LinearIsometryEquiv.norm_map] using hg n
  have hstep := (est ⟨⟨x n ζ,(-B⁻¹) • u⟩,hu⟩ _ ⟨(hη n).1.le,(hη n).2⟩).2
  change dist (R ⟨x n ζ, (η n * B) • (-B⁻¹) • u⟩) (x n ζ) ≤ _ at hstep
  rw [smul_smul,mul_assoc,mul_neg,mul_inv_cancel₀ hB.ne',mul_neg_one] at hstep
  rw [hd]
  exact hstep

end Steps
end Divergence.QuiverSGDProjection
