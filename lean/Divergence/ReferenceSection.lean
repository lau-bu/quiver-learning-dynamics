import Divergence.ReferenceSubmersion
import Divergence.ReferenceFamily

/-! A local analytic graph of the sampled image over any full-rank
linear projection. At maximal rank, each fibre of that projection is
also a fibre of the entire sampled map. -/

open Filter Set Topology Module
noncomputable section
namespace Divergence.ReferenceSection

open ReferenceSubmersion ReferenceFamily ReferenceRank

variable {T P W : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def Limit (A : T →L[ℝ] W) (r : ℕ) :=
  ∀ (n : ℕ) (d : Fin n → T), LinearIndependent ℝ (A ∘ d) → n ≤ r

/-- A right inverse of zA on an r-dimensional space realizes all r
independent columns. No other derivative vector can lie outside their
span. -/
theorem kernel {A : T →L[ℝ] W} (h : Limit A (finrank ℝ P))
    (z : W →L[ℝ] P) (J : P →L[ℝ] T) (hj : ∀ p, z (A (J p)) = p)
    (v : T) (hv : z (A v) = 0) : A v = 0 := by
  let e := finBasis ℝ P
  let d := fun i => J (e i)
  have he : z.toLinearMap ∘ (A ∘ d) = e := by funext i; exact hj _
  have li : LinearIndependent ℝ (A ∘ d) :=
    LinearIndependent.of_comp z.toLinearMap (he.symm ▸ e.linearIndependent)
  have hv' : A v ∈ Submodule.span ℝ (range (A ∘ d)) := by
    by_contra no
    have eq : A ∘ (Fin.cons v d : Fin (finrank ℝ P+1) → T) =
        (Fin.cons (A v) (A ∘ d) : Fin (finrank ℝ P+1) → W) := by
      funext i
      cases i using Fin.cases <;> rfl
    exact Nat.not_succ_le_self _ (h _ _ (eq.symm ▸ li.finCons no))
  have sub : Submodule.span ℝ (range (A ∘ d)) ≤
      LinearMap.range (A.comp J).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  obtain ⟨p,hp⟩ := sub hv'
  change A (J p) = A v at hp
  have h0 : p = 0 := by rw [← hj p,hp,hv]
  simpa [h0] using hp.symm

structure Section (f : T → W) (t : T) (z : W →L[ℝ] P) where
  l : P → T
  analytic : AnalyticAt ℝ l 0
  base : l 0 = t
  right : ∀ᶠ p in 𝓝 0, z (f (l p) - f t) = p
  graph : ∀ᶠ a in 𝓝 t, f a = f (l (z (f a - f t)))

set_option maxHeartbeats 550000 in
theorem section_exists [CompleteSpace T] [CompleteSpace W] {f : T → W} {t : T} (hf : AnalyticAt ℝ f t)
    (hr : ∀ᶠ a in 𝓝 t, Limit (fderiv ℝ f a) (finrank ℝ P))
    (z : W →L[ℝ] P) (hs : Function.Surjective (fun v => z (fderiv ℝ f t v))) :
    Nonempty (Section f t z) := by
  let u := fun a => z (f a - f t)
  let A := z.comp (fderiv ℝ f t)
  have hu : AnalyticAt ℝ u t := (z.analyticAt _).comp (hf.sub analyticAt_const)
  have du : HasFDerivAt u A t := z.hasFDerivAt.comp t (hf.differentiableAt.hasFDerivAt.sub_const _)
  obtain ⟨J,hj⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hj' (p) : A (J p) = p := DFunLike.congr_fun hj p
  obtain ⟨b,l,hb,b0,hl,l0,left,eq,right⟩ := straighten hu (by simp [u]) A du J hj'
  have ht := hl.continuousAt.tendsto
  rw [l0] at ht
  have he : u ∘ l =ᶠ[𝓝 0] A := right
  have hd : ∀ᶠ x in 𝓝 (0:T), DifferentiableAt ℝ (f ∘ l) x ∧
      ∀ v, A v = 0 → fderiv ℝ (f ∘ l) x v = 0 := by
    filter_upwards [ht.eventually hr,ht.eventually hf.eventually_analyticAt,
      hl.eventually_analyticAt,he.eventuallyEq_nhds] with x h1 h2 h3 h4
    have df := h2.differentiableAt.hasFDerivAt.comp x h3.differentiableAt.hasFDerivAt
    have dg := z.hasFDerivAt.comp x (df.sub_const (f t))
    have de := dg.unique (A.hasFDerivAt.congr_of_eventuallyEq h4)
    have dv (v) : z (fderiv ℝ f (l x) (fderiv ℝ l x v)) = A v := DFunLike.congr_fun de v
    refine ⟨df.differentiableAt,fun v hv => ?_⟩
    rw [df.fderiv]
    exact kernel h1 z ((fderiv ℝ l x).comp J)
      (fun p => (dv _).trans (hj' p)) _ ((dv v).trans hv)
  refine ⟨⟨l ∘ J,?_,?_,?_,?_⟩⟩
  · exact (show AnalyticAt ℝ l (J 0) by rw [map_zero]; exact hl).comp (J.analyticAt 0)
  · simp [l0]
  · have hJ : Tendsto J (𝓝 0) (𝓝 0) := by simpa using J.continuous.continuousAt (x := 0) |>.tendsto
    filter_upwards [hJ.eventually right] with p hp
    exact hp.trans (hj' p)
  · have ht' := hb.tendsto
    rw [b0] at ht'
    filter_upwards [left,ht'.eventually (fibres A J hj' hd)] with a ha hh
    simp only [Function.comp_apply,ha,eq] at hh
    exact hh

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N r : ℕ}
    {S : Set X} {H : X × T → V N} {x : X}

theorem partial_derivative (t : T) (ha : AnalyticAt ℝ H (x,t)) :
    HasFDerivAt (fun b => H (x,b)) ((fderiv ℝ H (x,t)).comp (ContinuousLinearMap.inr ℝ X T)) t :=
  ha.differentiableAt.hasFDerivAt.comp t ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id _))

theorem limit (h : MaxRank S H r) (hx : x ∈ S)
    (t : T) (ha : AnalyticAt ℝ H (x,t)) : Limit (fderiv ℝ (fun b => H (x,b)) t) r := by
  rw [(partial_derivative t ha).fderiv]
  exact h.2 x hx t

end Divergence.ReferenceSection
