module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Divergence.Retraction

/-!
# Smooth retractions and uniform bounds on a Riemannian manifold

The index space may be any compact part of a parameter manifold, including
the unit tangent disk. Only smoothness near the admissible parameters is
required. In particular this does not require a globally smooth extension.
-/

@[expose] public section
open Set MeasureTheory Bundle Manifold Filter
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Divergence.Riemannian

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ P H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold J 1 A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type*} [TopologicalSpace K] {I : ModelWithCorners ℝ E K}
  {M : Type*} [MetricSpace M] [ChartedSpace K M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]

local notation "𝓡" => 𝓘(ℝ, ℝ)

private theorem partial_derivative {f : A → ℝ → ℝ} {m n : ℕ∞ω} {p : A × ℝ}
    (h : ContMDiffAt (J.prod 𝓡) 𝓡 n (Function.uncurry f) p)
    (hm : m + 1 ≤ n) :
    ContMDiffAt (J.prod 𝓡) 𝓡 m (fun q : A × ℝ => deriv (f q.1) q.2) p := by
  have h' : ContMDiffAt ((J.prod 𝓡).prod 𝓡) 𝓡 n
      (Function.uncurry (fun q : A × ℝ => f q.1)) (p,p.2) :=
    h.comp (f := fun t : (A × ℝ) × ℝ => (t.1.1,t.2)) (p,p.2)
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hd := h'.mfderiv (fun q : A × ℝ => f q.1) Prod.snd contMDiffAt_snd hm
  erw [inTangentCoordinates_model_space (I := 𝓡) (I' := 𝓡)] at hd
  simp_rw [mfderiv_eq_fderiv] at hd
  simp_rw [← fderiv_apply_one_eq_deriv]
  exact hd.clm_apply contMDiffAt_const

private theorem speed_continuous {R : A → ℝ → M} {p : A × ℝ}
    (h : ContMDiffAt (J.prod 𝓡) I 2 (Function.uncurry R) p) :
    ContinuousAt (fun q : A × ℝ => ‖mfderiv 𝓡 I (R q.1) q.2 1‖) p := by
  have h' : ContMDiffAt ((J.prod 𝓡).prod 𝓡) I 2
      (Function.uncurry (fun q : A × ℝ => R q.1)) (p,p.2) :=
    h.comp (f := fun t : (A × ℝ) × ℝ => (t.1.1,t.2)) (p,p.2)
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hd := h'.mfderiv (fun q : A × ℝ => R q.1) Prod.snd contMDiffAt_snd
    (show (0 : ℕ∞ω) + 1 ≤ 2 by decide)
  have v : ContMDiff 𝓡 (𝓡).tangent 0
      (fun t : ℝ => (⟨t, (1:ℝ)⟩ : TangentBundle 𝓡 ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have vv : ContMDiffAt (J.prod 𝓡) (𝓡).tangent 0
      (fun q : A × ℝ => (⟨q.2, (1:ℝ)⟩ : TangentBundle 𝓡 ℝ)) p :=
    (v p.2).comp (f := Prod.snd) p contMDiffAt_snd
  let vel (q : A × ℝ) : TangentSpace I (R q.1 q.2) := mfderiv 𝓡 I (R q.1) q.2 1
  have b : ContMDiffAt (J.prod 𝓡) I.tangent 0
      (fun q : A × ℝ => (⟨R q.1 q.2, vel q⟩ : TangentBundle I M)) p :=
    ContMDiffAt.clm_apply_of_inCoordinates
      (b₁ := Prod.snd) (b₂ := Function.uncurry R)
      (E₁ := TangentSpace 𝓡) (E₂ := TangentSpace I)
      (ϕ := fun q : A × ℝ => mfderiv 𝓡 I (R q.1) q.2)
      (v := fun _ => (1 : ℝ)) hd vv (h.of_le bot_le)
  have b' := b.continuousAt
  have hi : ContinuousAt (fun q : A × ℝ => inner ℝ (vel q) (vel q)) p :=
    ContinuousAt.inner_bundle (b := Function.uncurry R) (E := TangentSpace I)
      (F := E) (v := vel) (w := vel) b' b'
  simp_rw [norm_eq_sqrt_real_inner]
  exact hi.sqrt


/-- A family of retraction curves smooth on a neighborhood of all
admissible parameters has the regularity used by the uniform estimates.
The parameter p may simply be the inclusion of the unit disk bundle. -/
theorem regular {α : Type*} [TopologicalSpace α]
    {p : α → A} (hp : Continuous p) {r : ℝ} {R : A → ℝ → M}
    {base : α → M} {F : M → ℝ}
    (h0 : ∀ a, R (p a) 0 = base a)
    (hR : ∀ a t, t ∈ Icc 0 r →
      ContMDiffAt (J.prod 𝓡) I 2 (Function.uncurry R) (p a,t))
    (hF : ContMDiff I 𝓡 2 F)
    (hmetric : ∀ x y : M, edist x y ≤ riemannianEDist I x y) :
    Retraction.Regular base (fun a => R (p a)) F r := by
  let u : α × ℝ → A × ℝ := fun q => (p q.1,q.2)
  have hu : Continuous u := (hp.comp continuous_fst).prodMk continuous_snd
  have hcurve (a) (t) (ht : t ∈ Icc 0 r) : ContMDiffAt 𝓡 I 2 (R (p a)) t :=
    (hR a t ht).comp (f := fun s => (p a,s)) t (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro a t ht
    exact ((hF _).comp t (hcurve a t ht)).contDiffAt
  · intro q hq
    let f : A → ℝ → ℝ := fun z t => F (R z t)
    have hf : ContMDiffAt (J.prod 𝓡) 𝓡 2 (Function.uncurry f) (u q) :=
      (hF _).comp (u q) (hR _ _ hq.2)
    have h₁ := partial_derivative (f := f) hf (m := 1) (by decide)
    have h₂ := partial_derivative (f := fun z => deriv (f z)) h₁ (m := 0) (by decide)
    exact (h₂.continuousAt.comp (f := u) hu.continuousAt).continuousWithinAt
  · refine ⟨fun q => ‖mfderiv 𝓡 I (R (p q.1)) q.2 1‖, ?_, ?_⟩
    · intro q hq
      have hc := speed_continuous (R := R) (hR q.1 q.2 hq.2)
      exact (hc.comp (f := u) hu.continuousAt).continuousWithinAt
    · intro a t ht
      have hs : ContMDiffOn 𝓡 I 1 (R (p a)) (Icc 0 t) :=
        fun s hs => ((hcurve a s ⟨hs.1, hs.2.trans ht.2⟩).of_le one_le_two).contMDiffWithinAt
      rw [dist_comm, ← edist_dist]
      refine (hmetric _ _).trans ((riemannianEDist_le_pathELength hs rfl rfl ht.1).trans_eq ?_)
      rw [pathELength_eq_lintegral_mfderiv_Icc]
      simp only [ofReal_norm]


section Disk

variable {X : Type*} [MetricSpace X] [ChartedSpace K X] [IsManifold I ∞ X]
  [RiemannianBundle (fun (x : X) => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : X) => TangentSpace I x)]

omit [RiemannianBundle (fun (x : X) => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : X) => TangentSpace I x)] in
/-- Multiplication by a variable scalar is smooth on the tangent bundle. -/
private theorem scale :
    ContMDiff (I.tangent.prod 𝓡) I.tangent 2
      (fun z : TangentBundle I X × ℝ => (⟨z.1.1, z.2 • z.1.2⟩ : TangentBundle I X)) := by
  intro p
  have h : ContMDiffAt (I.tangent.prod 𝓡) I.tangent 2
      (fun z : TangentBundle I X × ℝ => z.1) p := contMDiffAt_fst
  erw [contMDiffAt_totalSpace] at h ⊢
  refine ⟨h.1, (contMDiffAt_snd.smul h.2).congr_of_eventuallyEq ?_⟩
  let e := trivializationAt E (TangentSpace I) p.1.1
  have he : e.baseSet ∈ 𝓝 p.1.1 := e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' p.1.1)
  filter_upwards [h.1.continuousAt.preimage_mem_nhds he] with z hz
  exact (e.linear ℝ hz).2 _ _

/-- Each parameter comprises a point and a vector of norm at most one. -/
abbrev UnitDisk (I : ModelWithCorners ℝ E K) (X : Type*) [MetricSpace X]
    [ChartedSpace K X] [RiemannianBundle (fun (x : X) => TangentSpace I x)] :=
  {p : TangentBundle I X // ‖p.2‖ ≤ 1}

variable {R : TangentBundle I X → X} {F : X → ℝ} {r : ℝ}

omit [IsContinuousRiemannianBundle E (fun (x : X) => TangentSpace I x)] in
private theorem smooth_ray (hR : ∀ q : TangentBundle I X, ‖q.2‖ ≤ r →
    ContMDiffAt I.tangent I 2 R q)
    (a : UnitDisk I X) (t : ℝ) (ht : t ∈ Icc 0 r) :
    ContMDiffAt (I.tangent.prod 𝓡) I 2
      (fun z : TangentBundle I X × ℝ => R ⟨z.1.1, z.2 • z.1.2⟩) (a.val,t) := by
  apply ContMDiffAt.comp (f := fun z : TangentBundle I X × ℝ =>
    (⟨z.1.1, z.2 • z.1.2⟩ : TangentBundle I X)) (a.val,t) _ (scale _)
  apply hR
  change ‖t • a.val.2‖ ≤ r
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right ht.1 a.property).trans ht.2

/-- The geometric part of the stochastic theorem follows from the
ordinary manifold smoothness assumptions on the loss and retraction. -/
theorem regular_disk (hF : ContMDiff I 𝓡 2 F)
    (h0 : ∀ x, R ⟨x,0⟩ = x)
    (hR : ∀ q : TangentBundle I X, ‖q.2‖ ≤ r → ContMDiffAt I.tangent I 2 R q)
    (hmetric : ∀ x y : X, edist x y ≤ riemannianEDist I x y) :
    Retraction.Regular (fun a : UnitDisk I X => a.val.1)
      (fun a t => R ⟨a.val.1,t • a.val.2⟩) F r := by
  refine regular (J := I.tangent)
    (R := fun q : TangentBundle I X => fun t => R ⟨q.1,t • q.2⟩)
    continuous_subtype_val ?_ (smooth_ray hR) hF hmetric
  intro a
  simpa only [zero_smul] using h0 a.val.1

omit [IsContinuousRiemannianBundle E (fun (x : X) => TangentSpace I x)] in
/-- The usual identity derivative of a retraction along each tangent
ray gives the first derivative term in the loss expansion. -/
theorem ray_derivative (hr : 0 < r) (hF : ContMDiff I 𝓡 2 F)
    (h0 : ∀ x, R ⟨x,0⟩ = x)
    (hR : ∀ q : TangentBundle I X, ‖q.2‖ ≤ r → ContMDiffAt I.tangent I 2 R q)
    (hId : ∀ (x : X) (v : TangentSpace I x),
      mfderiv 𝓡 I (fun s : ℝ => R ⟨x,s • v⟩) 0 1 = v)
    (a : UnitDisk I X) :
    deriv (fun s : ℝ => F (R ⟨a.val.1, s • a.val.2⟩)) 0 =
      mfderiv I 𝓡 F a.val.1 a.val.2 := by
  let γ := fun s : ℝ => R ⟨a.val.1,s • a.val.2⟩
  have hγ : ContMDiffAt 𝓡 I 2 γ 0 :=
    (smooth_ray hR a 0 ⟨le_rfl, hr.le⟩).comp (f := fun s => (a.val,s)) 0
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hγ₀ : γ 0 = a.val.1 := by simp only [γ, zero_smul, h0]
  have hd := mfderiv_comp_apply_of_eq (I' := I) (x := 0)
    ((hF a.val.1).mdifferentiableAt (by decide)) (hγ.mdifferentiableAt (by decide)) hγ₀ 1
  rw [mfderiv_eq_fderiv] at hd
  exact hd.trans (congrArg (fun z => mfderiv I 𝓡 F a.val.1 z) (hId _ _))

end Disk

end Divergence.Riemannian
