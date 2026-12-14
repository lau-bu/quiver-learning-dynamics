import Divergence.ReferenceGeneric
import Divergence.ReferenceOrthogonal
import Divergence.ReferenceDivision
import Divergence.ReferenceSecond

/-! Construction of the constant-rank data from the sampled derivative
rank. The orthogonal coordinates are chosen separately at each regular
point. No continuity of these choices is required. -/

open Set Filter Topology Module
noncomputable section
namespace Divergence.ReferenceCoordinates
open ReferenceSection ReferenceOrthogonal ReferenceRank ReferenceFamily
    ReferenceGeneric ReferenceNetwork ReferenceSecond

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {N r : ℕ} {f : T → V N} {t : T}

abbrev Split (N r : ℕ) := Splitting N (E r) (E (N-r))

/-- Local data for the sampled image. -/
structure Regular (f : T → V N) (t : T) (r : ℕ) (a : Split N r) : Prop where
  ker : ∀ y, a.n y = 0 ↔ y ∈ range (fderiv ℝ f t)
  surj : Function.Surjective (fun v => a.z (fderiv ℝ f t v))
  analytic : AnalyticAt ℝ a.Q 0
  zero : a.Q 0 = 0
  firstZero : fderiv ℝ a.Q 0 = 0
  sectionU : ∃ l : E r → T, l 0 = t ∧ ContinuousAt l 0 ∧
      ∀ᶠ v in 𝓝 (0:E r), a.z (f (l v) - f t) = v
  graph : ∀ᶠ b in 𝓝 t, a.n (f b-f t) = a.Q (a.z (f b-f t))

/-- Existence from rank alone. The lift and graph are analytic. -/
theorem regular [CompleteSpace T] (ha : AnalyticAt ℝ f t)
    (limit : ∀ᶠ b in 𝓝 t, Limit (fderiv ℝ f b) r)
    {d : Fin r → T} (li : LinearIndependent ℝ (fderiv ℝ f t ∘ d)) :
    ∃ a : Split N r, Regular f t r a := by
  obtain ⟨p⟩ := pair limit.self_of_nhds li
  have rank : ∀ᶠ b in 𝓝 t, Limit (fderiv ℝ f b) (finrank ℝ (E r)) := by
    rw [finrank_euclideanSpace_fin]
    exact limit
  obtain ⟨s⟩ := section_exists ha rank p.z p.surj
  let Q := fun v => p.n (f (s.l v)-f t)
  have hf : AnalyticAt ℝ f (s.l 0) := by rw [s.base]; exact ha
  have hq : AnalyticAt ℝ Q 0 :=
    (p.n.analyticAt _).comp ((hf.comp s.analytic).sub analyticAt_const)
  have z : fderiv ℝ Q 0 = 0 := by
    have h := p.n.hasFDerivAt.comp 0
      ((hf.differentiableAt.hasFDerivAt.comp 0 s.analytic.differentiableAt.hasFDerivAt).sub_const (f t))
    change HasFDerivAt Q _ 0 at h
    rw [h.fderiv]
    ext1 v
    simp only [ContinuousLinearMap.comp_apply,s.base,zero_apply]
    exact (p.ker _).mpr ⟨_,rfl⟩
  let a : Split N r := ⟨p.z,p.n,Q,p.split,p.norm⟩
  refine ⟨a,p.ker,p.surj,hq,?_,z,
    ⟨s.l,s.base,s.analytic.continuousAt,s.right⟩,?_⟩
  · simp [a,Q,s.base]
  · filter_upwards [s.graph] with b hb
    exact congrArg (fun y => p.n (y-f t)) hb

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {H : X × T → V N} {x : X}

/-- Rank r is expressed by the existence of r independent derivatives. -/
def Full (H : X × T → V N) (x : X) (t : T) (r : ℕ) :=
  ∃ d : Fin r → T, LinearIndependent ℝ (first H x t ∘ d)

theorem choose_at [CompleteSpace T] (hm : MaxRank S H r) (hx : x ∈ S)
    (ha : ∀ t, AnalyticAt ℝ H (x,t)) (h : Full H x t r) :
    ∃ a : Split N r, Regular (fun b => H (x,b)) t r a := by
  obtain ⟨d,li⟩ := h
  refine regular (d := d) ((ha t).comp (analyticAt_const.prod analyticAt_id))
    (Eventually.of_forall fun b => limit hm hx b (ha b)) ?_
  rw [(partial_derivative t (ha t)).fderiv]
  exact li

theorem choose_family [CompleteSpace T] (hm : MaxRank S H r)
    (ha : ∀ x ∈ S, ∀ t, AnalyticAt ℝ H (x,t)) :
    ∃ A : T → X → Split N r, ∀ t x, x ∈ S → Full H x t r →
      Regular (fun b => H (x,b)) t r (A t x) := by
  obtain ⟨x,hx,t,d,li⟩ := hm.1
  obtain ⟨a,_⟩ := choose_at hm hx (ha _ hx) (t := t) ⟨d,li⟩
  have : Nonempty (Split N r) := ⟨a⟩
  choose! A hA using fun (b : T) (y : X) (hy : y ∈ S) (h : Full H y b r) =>
    choose_at hm hy (ha _ hy) h
  exact ⟨A,hA⟩

theorem unique_rank {s : ℕ} (h : MaxRank S H r) (h' : MaxRank S H s) : r = s := by
  obtain ⟨x,hx,t,d,li⟩ := h.1
  obtain ⟨y,hy,u,e,lj⟩ := h'.1
  exact le_antisymm (h'.2 _ hx t _ d li) (h.2 _ hy u _ e lj)

section
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {g : U → X → ℝ} {x : Inputs X N} {u : U} {a : Split N r}

theorem coordinates
    (ha : AnalyticAt ℝ (sample g N) (x,u))
    (h : Regular (fun b => sample g N (x,b)) u r a) : Coordinates g x u a := by
  have hf := partial_derivative u ha
  refine ⟨?_,h.analytic.contDiffAt,h.zero,h.firstZero,?_,h.sectionU,h.graph,
    ReferenceDivision.division h.analytic h.zero⟩
  · intro y hy
    have hv := (h.ker _).mp hy
    rw [hf.fderiv] at hv
    exact hv
  · have ht : HasFDerivAt (tangent g x u a) _ u :=
      a.z.hasFDerivAt.comp u (hf.sub_const (sample g N (x,u)))
    have hs := h.surj
    rw [ht.fderiv]
    rw [hf.fderiv] at hs
    exact hs

end
end Divergence.ReferenceCoordinates
