import Divergence.Intrinsic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation under the expectation on a Riemannian manifold.
For a fixed tangent vector we differentiate along the retraction
curve. The uniform gradient bound is multiplied by a local bound on
the speed of this single curve. -/

open Filter Topology Set MeasureTheory Manifold Bundle
open scoped RealInnerProductSpace ContDiff ProbabilityTheory
noncomputable section
namespace Divergence.QuiverSGDMean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

local notation "𝓡" => 𝓘(ℝ,ℝ)

private theorem speed {γ : ℝ → M} (h : ContMDiffAt 𝓡 I 2 γ 0) :
    ContinuousAt (fun t => ‖mfderiv 𝓡 I γ t 1‖) 0 := by
  have h' : ContMDiffAt ((𝓡).prod 𝓡) I 2 (Function.uncurry fun _ : ℝ => γ) (0,0) :=
    h.comp (f := Prod.snd) (0,0) contMDiffAt_snd
  have hd := h'.mfderiv (fun _ : ℝ => γ) id contMDiffAt_id
    (show (0 : ℕ∞ω) + 1 ≤ 2 by decide)
  have hv : ContMDiff 𝓡 (𝓡).tangent 0
      (fun t : ℝ => (⟨t, (1:ℝ)⟩ : TangentBundle 𝓡 ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have b : ContMDiffAt 𝓡 I.tangent 0
      (fun t => (⟨γ t, mfderiv 𝓡 I γ t 1⟩ : TangentBundle I M)) 0 :=
    ContMDiffAt.clm_apply_of_inCoordinates
      (b₁ := id) (b₂ := γ)
      (E₁ := TangentSpace 𝓡) (E₂ := TangentSpace I)
      (ϕ := fun t => mfderiv 𝓡 I γ t)
      (v := fun _ => (1 : ℝ)) hd (hv 0) (h.of_le bot_le)
  exact (Disk.norm_continuous (I := I) (M := M)).continuousAt.comp
    (f := fun t => (⟨γ t, mfderiv 𝓡 I γ t 1⟩ : TangentBundle I M)) b.continuousAt

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem ray {R : TangentBundle I M → M} {r : ℝ}
    (hr : 0 < r) (hR : ∀ q : TangentBundle I M, ‖q.2‖ ≤ r → ContMDiffAt I.tangent I 2 R q)
    (x : M) (v : TangentSpace I x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ContMDiffAt 𝓡 I 2 (fun s : ℝ => R ⟨x,s • v⟩) t := by
  have sm : ContMDiff 𝓡 I.tangent 2
      (fun t : ℝ => (⟨x,t • v⟩ : TangentBundle I M)) := by
    intro t
    erw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_const,?_⟩
    let e := trivializationAt E (TangentSpace I) x
    have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hlin : (fun t : ℝ => (e (⟨x,t • v⟩ : TangentBundle I M)).2) =
        fun t : ℝ => t • (e (⟨x,v⟩ : TangentBundle I M)).2 :=
      funext fun t => (e.linear ℝ he).2 t v
    rw [hlin]
    exact contMDiffAt_id.smul contMDiffAt_const
  have c : Continuous (fun t : ℝ => ‖t • v‖) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds
    (show ‖(0:ℝ) • v‖ < r by simpa))] with t ht
  exact (hR _ (le_of_lt ht)).comp (f := fun s => (⟨x,s • v⟩ : TangentBundle I M)) t (sm t)

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
private theorem along {γ : ℝ → M} {f : M → ℝ} {t : ℝ}
    (hf : ContMDiff I 𝓡 2 f) (hγ : ContMDiffAt 𝓡 I 2 γ t) :
    HasDerivAt (fun s => f (γ s))
      (mfderiv I 𝓡 f (γ t) (mfderiv 𝓡 I γ t 1)) t := by
  have h := (contMDiffAt_iff_contDiffAt.mp ((hf _).comp t hγ)).differentiableAt (by decide)
  have hd := mfderiv_comp_apply (I' := I) t ((hf _).mdifferentiableAt (by decide))
    (hγ.mdifferentiableAt (by decide)) 1
  rw [mfderiv_eq_fderiv] at hd
  exact (show deriv (f ∘ γ) t = _ from hd) ▸ h.hasDerivAt

set_option maxHeartbeats 800000 in
/-- Differentiating the expected loss gives the expectation of the
sampled gradient. Only the sample gradients need be uniformly bounded.
No uniform bound on the second derivatives of the sampled losses enters. -/
theorem mean {R : TangentBundle I M → M} {r : ℝ}
    (hr : 0 < r) (h0 : ∀ x, R ⟨x,0⟩ = x)
    (hR : ∀ q : TangentBundle I M, ‖q.2‖ ≤ r → ContMDiffAt I.tangent I 2 R q)
    (hId : ∀ (x : M) (v : TangentSpace I x),
      mfderiv 𝓡 I (fun s : ℝ => R ⟨x,s • v⟩) 0 1 = v)
    (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D)
    {F : M → ℝ} {p : M → D} {f : S → M → ℝ} {G : M → S → D} {B : ℝ}
    (hF : ContMDiff I 𝓡 2 F)
    (hp : ∀ (x : M) (v : TangentSpace I x), mfderiv I 𝓡 F x v = ⟪p x,frame x v⟫)
    (hf : ∀ u, ContMDiff I 𝓡 2 (f u))
    (hG : ∀ (x : M) u (v : TangentSpace I x),
      mfderiv I 𝓡 (f u) x v = ⟪G x u,frame x v⟫)
    (hmeas : ∀ x, StronglyMeasurable (G x))
    (hmean : ∀ x, ∫ u, f u x ∂ν = F x)
    (hint : ∀ x, Integrable (fun u => f u x) ν)
    (hB : 0 < B) (hb : ∀ᵐ u ∂ν, ∀ y, ‖G y u‖ ≤ B) (x : M) :
    ∫ u, G x u ∂ν = p x := by
  have hi : Integrable (G x) ν := Integrable.of_bound (hmeas x).aestronglyMeasurable B
    (hb.mono fun u hu => hu x)
  apply ext_inner_left ℝ
  intro w
  let v := (frame x).symm w
  let γ := fun t : ℝ => R ⟨x,t • v⟩
  have γ0 : γ 0 = x := by simp [γ,h0]
  have hγ : ∀ᶠ t in 𝓝 (0:ℝ), ContMDiffAt 𝓡 I 2 γ t := ray hr hR x v
  let V := fun t => mfderiv 𝓡 I γ t 1
  let df := fun (t : ℝ) (u : S) => ⟪G (γ t) u,frame _ (V t)⟫
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ‖V t‖ < ‖V 0‖ + 1 :=
    (speed hγ.self_of_nhds).eventually (gt_mem_nhds (by dsimp [V]; linarith))
  have dm : AEStronglyMeasurable (df 0) ν :=
    ((hmeas _).inner stronglyMeasurable_const).aestronglyMeasurable
  have bound : ∀ᵐ u ∂ν, ∀ t ∈ {t | ContMDiffAt 𝓡 I 2 γ t ∧ ‖V t‖ < ‖V 0‖ + 1},
      ‖df t u‖ ≤ B * (‖V 0‖ + 1) := by
    filter_upwards [hb] with u hu
    intro t h
    exact (norm_inner_le_norm ..).trans (mul_le_mul (hu _) (by
      rw [LinearIsometryEquiv.norm_map]; exact h.2.le) (norm_nonneg _) hB.le)
  have diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t u => f u (γ t)) (F' := df) (hγ.and ht)
    (Eventually.of_forall fun t => (hint _).aestronglyMeasurable)
    (hint _) dm bound (integrable_const _) (Eventually.of_forall (by
      intro u t h
      have d := along (hf u) h.1
      rw [hG] at d
      exact d))
  have di : HasDerivAt (fun t => F (γ t)) (∫ u, df 0 u ∂ν) 0 := by
    simpa only [hmean] using diff.2
  have der := di.unique (along hF hγ.self_of_nhds)
  have eql : frame (γ 0) (V 0) = w := by
    unfold V γ
    rw [hId,zero_smul,h0]
    exact (frame x).apply_symm_apply w
  have dd : df 0 = fun u => ⟪w,G x u⟫ := by
    funext u
    unfold df
    rw [eql,γ0,real_inner_comm]
  rw [dd, integral_inner hi, hp] at der
  change ⟪w, ∫ u, G x u ∂ν⟫ = ⟪p (γ 0),frame (γ 0) (V 0)⟫ at der
  rw [eql,γ0,real_inner_comm w] at der
  exact der

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [FiniteDimensional ℝ D]

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private theorem scale (t : ℝ) :
    Continuous (fun q : TangentBundle I M => (⟨q.1,t • q.2⟩ : TangentBundle I M)) := by
  suffices h : ContMDiff I.tangent I.tangent 0
      (fun q : TangentBundle I M => (⟨q.1,t • q.2⟩ : TangentBundle I M)) from h.continuous
  intro p
  have h : ContMDiffAt I.tangent I.tangent 0 id p := contMDiffAt_id
  erw [contMDiffAt_totalSpace] at h ⊢
  have ht : ContMDiffAt I.tangent 𝓡 0 (fun _ : TangentBundle I M => t) p := contMDiffAt_const
  refine ⟨h.1, (ht.smul h.2).congr_of_eventuallyEq ?_⟩
  let e := trivializationAt E (TangentSpace I) p.1
  have he : e.baseSet ∈ 𝓝 p.1 := e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' p.1)
  filter_upwards [h.1.continuousAt.preimage_mem_nhds he] with z hz
  exact (e.linear ℝ hz).2 _ _

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [CompleteSpace D] in
set_option maxHeartbeats 800000 in
/-- Joint measurability of the gradient field follows from measurability
of each sampled value and smoothness in the model. Each component of
the gradient is obtained as a pointwise limit of difference quotients. -/
theorem measurable {R : TangentBundle I M → M} {r : ℝ}
    (hr : 0 < r) (h0 : ∀ x, R ⟨x,0⟩ = x) (hc : Continuous R)
    (hR : ∀ q : TangentBundle I M, ‖q.2‖ ≤ r → ContMDiffAt I.tangent I 2 R q)
    (hId : ∀ (x : M) (v : TangentSpace I x),
      mfderiv 𝓡 I (fun s : ℝ => R ⟨x,s • v⟩) 0 1 = v)
    (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D)
    (hm : ∀ w : D, StronglyMeasurable
      (fun x : M => (⟨x,(frame x).symm w⟩ : TangentBundle I M)))
    {f : S → M → ℝ} {G : M → S → D}
    (hf : ∀ u, ContMDiff I 𝓡 2 (f u))
    (hG : ∀ (x : M) u (v : TangentSpace I x),
      mfderiv I 𝓡 (f u) x v = ⟪G x u,frame x v⟫)
    (hmf : ∀ x, StronglyMeasurable (fun u => f u x)) :
    StronglyMeasurable (Function.uncurry G) := by
  have mf : StronglyMeasurable (Function.uncurry (fun x u => f u x)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun u => (hf u).continuous) hmf
  let b := stdOrthonormalBasis ℝ D
  have e : Function.uncurry G = fun p => ∑ i, ⟪b i,G p.1 p.2⟫ • b i :=
    funext (fun p => (b.sum_repr' (G p.1 p.2)).symm)
  rw [e]
  refine Finset.stronglyMeasurable_fun_sum _ (fun i _ => ?_)
  refine StronglyMeasurable.smul ?_ stronglyMeasurable_const
  let γ := fun (x : M) (s : ℝ) => R ⟨x,s • (frame x).symm (b i)⟩
  have ms (t : ℝ) : Measurable (fun x => γ x t) :=
    (hc.comp_stronglyMeasurable ((scale t).comp_stronglyMeasurable (hm (b i)))).measurable
  let q := fun (t : ℝ) (p : M × S) => (f p.2 (γ p.1 t) - f p.2 p.1) / t
  have mq (t : ℝ) : StronglyMeasurable (q t) :=
    ((mf.comp_measurable (((ms t).comp measurable_fst).prodMk measurable_snd)).sub mf).div stronglyMeasurable_const
  apply stronglyMeasurable_of_tendsto (𝓝[≠] (0 : ℝ)) mq
  apply tendsto_pi_nhds.mpr
  intro p
  have hγ : ContMDiffAt 𝓡 I 2 (γ p.1) 0 :=
    (ray hr hR p.1 ((frame p.1).symm (b i))).self_of_nhds
  have h := along (hf p.2) hγ
  have hz : γ p.1 0 = p.1 := by simp [γ,h0]
  have hd : mfderiv I 𝓡 (f p.2) (γ p.1 0) (mfderiv 𝓡 I (γ p.1) 0 1) =
      ⟪b i,G p.1 p.2⟫ := by
    unfold γ
    rw [hId,zero_smul,h0,hG,LinearIsometryEquiv.apply_symm_apply,real_inner_comm]
  rw [hd] at h
  exact h.tendsto_slope.congr (fun s => by simp only [q,slope_def_field,hz,sub_zero])

end Divergence.QuiverSGDMean
