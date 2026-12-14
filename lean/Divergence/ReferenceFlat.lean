import Divergence.ReferenceOrthogonal
import Divergence.ReferenceSecond

/-! Vanishing second fundamental form forces local containment in an
affine tangent plane. Compose the graph section with the sampled map.
Its Hessian is tangent by the chain rule, and killed by the linear
projection because that projection is the identity in graph coordinates.
At maximal rank these two conditions force the Hessian to vanish. -/

open Filter Topology Set Module
noncomputable section
namespace Divergence.ReferenceFlat
open ReferenceRank ReferenceFamily ReferenceSection ReferenceSecond ReferenceOrthogonal

variable {T W P : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {f : T → W} {t : T} {z : W →L[ℝ] P}

private theorem graph_hessian (ha : AnalyticAt ℝ f t)
    (rank : ∀ᶠ b in 𝓝 t, Limit (fderiv ℝ f b) (finrank ℝ P))
    (h : ∀ᶠ b in 𝓝 t, ∀ v w, Hess f b v w ∈ range (fderiv ℝ f b))
    (a : Section f t z) : ∀ᶠ p in 𝓝 (0:P), Hess (f ∘ a.l) p = 0 := by
  let F := f ∘ a.l
  let Z := fun p => z (F p - f t)
  have e : Z =ᶠ[𝓝 0] id := a.right
  have hl := a.analytic.continuousAt.tendsto
  rw [a.base] at hl
  filter_upwards [e.eventuallyEq_nhds,a.analytic.eventually_analyticAt,
    hl.eventually rank,hl.eventually h,hl.eventually ha.eventually_analyticAt]
    with p eq h1 hr h2 h3
  have h4 := h3.comp h1
  have hg := h3.differentiableAt.hasFDerivAt.comp p h1.differentiableAt.hasFDerivAt
  have he := (z.hasFDerivAt.comp p (hg.sub_const (f t))).unique
    ((hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq eq)
  have hz (w) : z (fderiv ℝ f (a.l p) (fderiv ℝ a.l p w)) = w := DFunLike.congr_fun he w
  have he' : Hess Z p = 0 := by
    rw [ReferenceSecond.congr eq]
    simpa only [zero_add,ContinuousLinearMap.id_apply] using!
      (affine (ContinuousLinearMap.id ℝ P) 0 p)
  ext v w
  change Hess (f ∘ a.l) p v w = 0
  have hv : z (Hess (f ∘ a.l) p v w) = 0 := by
    rw [← project h4 z (f t),he']
    rfl
  obtain ⟨b,hb⟩ := h2 (fderiv ℝ a.l p v) (fderiv ℝ a.l p w)
  rw [chain h1 h3,← hb,← map_add] at hv ⊢
  exact kernel hr z (fderiv ℝ a.l p) hz _ hv

theorem tangent_plane (ha : AnalyticAt ℝ f t)
    (rank : ∀ᶠ b in 𝓝 t, Limit (fderiv ℝ f b) (finrank ℝ P))
    (h : ∀ᶠ b in 𝓝 t, ∀ v w, Hess f b v w ∈ range (fderiv ℝ f b))
    (a : Section f t z) : ∀ᶠ b in 𝓝 t, f b - f t ∈ range (fderiv ℝ f t) := by
  have hf : AnalyticAt ℝ f (a.l 0) := by rw [a.base]; exact ha
  have hh := locally_affine (hf.comp a.analytic) (graph_hessian ha rank h a)
  have ht : Tendsto (fun b => z (f b - f t)) (𝓝 t) (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,map_zero] using!
      z.continuous.continuousAt.tendsto.comp (ha.continuousAt.tendsto.sub_const (f t))
  filter_upwards [a.graph,ht.eventually hh] with b hg hb
  rw [(hf.differentiableAt.hasFDerivAt.comp 0 a.analytic.differentiableAt.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,Function.comp_apply,Function.comp_apply,a.base] at hb
  exact ⟨_,hb.symm.trans (by rw [← hg])⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N r : ℕ}
    {S : Set X} {H : X × T → V N}

theorem rule [CompleteSpace X] (hr : r < N) (hm : MaxRank S H r)
    (ha : ∀ x ∈ S, ∀ t, AnalyticAt ℝ H (x,t)) :
    FlatRule S (fun x t => H (x,t)) (first H) (second H) r := by
  intro x hx a d hd
  let L := fun b => H (x,b)
  have af (b) : AnalyticAt ℝ L b := (ha _ hx b).comp (analyticAt_const.prod analyticAt_id)
  have df (b v) : fderiv ℝ L b v = first H x b v := by
    exact DFunLike.congr_fun (partial_derivative b (ha _ hx b)).fderiv v
  have rk (b) : Limit (fderiv ℝ L b) r := limit hm hx b (ha _ hx b)
  have li : LinearIndependent ℝ (fderiv ℝ L a ∘ d) := by
    rw [show ⇑(fderiv ℝ L a) = first H x a from funext (df a)]
    exact hd.self_of_nhds.1
  obtain ⟨proj⟩ := pair (rk a) li
  have rank' : ∀ᶠ b in 𝓝 a, Limit (fderiv ℝ L b) (finrank ℝ (E r)) := by
    rw [finrank_euclideanSpace_fin]
    exact Eventually.of_forall rk
  obtain ⟨sec⟩ := section_exists (af a) rank' proj.z proj.surj
  have h : ∀ᶠ b in 𝓝 a, ∀ v w, Hess L b v w ∈ range (fderiv ℝ L b) := by
    filter_upwards [hd] with b hb
    have sub : Submodule.span ℝ (range (first H x b ∘ d)) ≤
        LinearMap.range (fderiv ℝ L b).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨d i,df b _⟩
    intro v w
    rw [show Hess L b v w = second H x b v w from partial_second (ha _ hx b) v w]
    exact sub (hb.2 v w)
  let i : Fin (N-r) := ⟨0,Nat.sub_pos_of_lt hr⟩
  let l : V N →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp proj.n
  refine ⟨l,?_,?_⟩
  · obtain ⟨y,_,hy⟩ := proj.split 0 (EuclideanSpace.single i 1)
    intro he
    have hz : (proj.n y) i = 0 := DFunLike.congr_fun he y
    rw [hy] at hz
    simp [EuclideanSpace.single] at hz
  · filter_upwards [tangent_plane (af a) rank' h sec] with b hb
    apply sub_eq_zero.mp
    rw [← map_sub]
    change (proj.n (L b - L a)) i = 0
    rw [(proj.ker _).mpr hb]
    rfl

end Divergence.ReferenceFlat
