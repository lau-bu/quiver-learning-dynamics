import Divergence.ReferenceGram

/-! The curvature scalar in arbitrary orthonormal coordinates equals
a formula using just the first two derivatives and a Gram solve. The
normal graph, including its choice of bases, can vary discontinuously. -/

open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceIntrinsic
open ReferenceCoordinates ReferenceGram ReferenceOrthogonal ReferenceRank ReferenceSection
  ReferenceFamily ReferenceSecond ReferenceGeneric ReferenceRectangle

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {N r : ℕ} {f : T → V N} {t : T} {a : Split N r}

/-- The second derivative of the normal graph equals the normal
component of the Hessian of the sampled map in lifted directions. -/
theorem normal_second (hf : AnalyticAt ℝ f t) (ha : Regular f t r a) (v : T) :
    a.n (Hess f t v v) = Hess a.Q 0 (a.z (fderiv ℝ f t v)) (a.z (fderiv ℝ f t v)) := by
  let u := fun b => a.z (f b-f t)
  have h : AnalyticAt ℝ u t := (a.z.analyticAt _).comp (hf.sub analyticAt_const)
  have hu : u t = 0 := by simp [u]
  have hq : AnalyticAt ℝ a.Q (u t) := by rw [hu]; exact ha.analytic
  have du : fderiv ℝ u t = a.z.comp (fderiv ℝ f t) :=
    (a.z.hasFDerivAt.comp t (hf.differentiableAt.hasFDerivAt.sub_const (f t))).fderiv
  have e : (fun b => a.n (f b - f t)) =ᶠ[𝓝 t] a.Q ∘ u := ha.graph
  rw [← project hf a.n (f t),ReferenceSecond.congr e,chain h hq,hu,ha.firstZero,
    zero_apply,zero_add,du]
  rfl

theorem intrinsic (hf : AnalyticAt ℝ f t) (ha : Regular f t r a)
    (hr : Limit (fderiv ℝ f t) r) {J : E r →L[ℝ] T}
    (hu : IsUnit (gram (fderiv ℝ f t) J)) (y : V N) :
    let v := J (coeff (fderiv ℝ f t) J y)
    k a y = -⟪embed N (y - fderiv ℝ f t v),embed N (Hess f t v v)⟫ / 2 := by
  intro v
  have hp : a.z (fderiv ℝ f t v) = a.z y := projects ha hr hu y
  have hn : a.n (fderiv ℝ f t v) = 0 := (ha.ker _).mpr ⟨_,rfl⟩
  rw [pairing a,map_sub,map_sub,hp,hn,sub_self,sub_zero,inner_zero_left,zero_add,
    normal_second hf ha,hp]
  rfl

/-- The map solving the normal equations depends continuously on D
where the chosen frame has identity Gram operator. -/
theorem inverse_frame {X : Type*} [TopologicalSpace X] {x : X}
    {D : X → T →L[ℝ] V N} (hd : ContinuousAt D x)
    {J : E r →L[ℝ] T} (hg : gram (D x) J = 1) :
    ContinuousAt (fun p => coeff (D p) J) x ∧
    ∀ᶠ p in 𝓝 x, IsUnit (gram (D p) J) := by
  have mf : ContinuousAt (fun p => frame (D p) J) x :=
    continuousAt_const.clm_comp (hd.clm_comp continuousAt_const)
  have ma : ContinuousAt (fun p => (frame (D p) J).adjoint) x :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp mf
  have mg : ContinuousAt (fun p => gram (D p) J) x := ma.clm_comp mf
  have hi : ContinuousAt Ring.inverse (gram (D x) J) := by
    rw [hg]
    exact NormedRing.inverse_continuousAt 1
  exact ⟨(hi.comp (f := fun p => gram (D p) J) mg).clm_comp (ma.clm_comp continuousAt_const),
    mg.eventually (Units.isOpen.mem_nhds (show IsUnit (gram (D x) J) by rw [hg]; exact isUnit_one))⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : Set X} {H : X × T → V N} {x : X}

def derivative (H : X × T → V N) (x : X) (t : T) : T →L[ℝ] V N :=
  (fderiv ℝ H (x,t)).comp (ContinuousLinearMap.inr ℝ X T)

/-- A scalar expression using no moving bases or local graph maps. -/
def expression (H : X × T → V N) (t : T) (J : E r →L[ℝ] T) (p : X × V N) :=
  let D := derivative H p.1 t
  let v := J (coeff D J p.2)
  (-⟪embed N (p.2 - D v),embed N (Hess H (p.1,t) (0,v) (0,v))⟫ / 2)

omit [CompleteSpace X] in
theorem continuous_expression {J : E r →L[ℝ] T}
    (ha : AnalyticAt ℝ H (x,t)) (hg : gram (derivative H x t) J = 1) (y : V N) :
    ContinuousAt (expression H t J) (x,y) ∧
    ∀ᶠ p in 𝓝 (x,y), IsUnit (gram (derivative H p.1 t) J) := by
  let D := fun p : X × V N => derivative H p.1 t
  let v := fun p : X × V N => J (coeff (D p) J p.2)
  have cp : ContinuousAt (fun p : X × V N => (p.1,t)) (x,y) :=
    continuous_fst.continuousAt.prodMk continuousAt_const
  have h1 : ContinuousAt (fun p : X × V N => fderiv ℝ H (p.1,t)) (x,y) :=
    ha.fderiv.continuousAt.comp (f := fun p : X × V N => (p.1,t)) cp
  have h2 : ContinuousAt (fun p : X × V N => Hess H (p.1,t)) (x,y) :=
    ha.fderiv.fderiv.continuousAt.comp (f := fun p : X × V N => (p.1,t)) cp
  have hd : ContinuousAt D (x,y) := h1.clm_comp continuousAt_const
  obtain ⟨hc,hu⟩ := inverse_frame hd hg
  have hv : ContinuousAt v (x,y) :=
    J.continuous.continuousAt.comp (hc.clm_apply continuous_snd.continuousAt)
  have hv' : ContinuousAt (fun p => ((0:X),v p)) (x,y) :=
    continuousAt_const.prodMk hv
  have h3 := continuous_snd.continuousAt.sub (hd.clm_apply hv)
  have h4 := (h2.clm_apply hv').clm_apply hv'
  exact ⟨(((embed N).continuous.continuousAt.comp h3).inner
    ((embed N).continuous.continuousAt.comp h4)).neg.div_const 2,hu⟩

/-- Continuity of the curvature scalar on the maximal-rank locus,
independent of the orthogonal charts chosen there. -/
theorem continuous_k [CompleteSpace T]
    (ho : IsOpen S) (hm : MaxRank S H r)
    (ha : ∀ x ∈ S, AnalyticAt ℝ H (x,t)) (hx : x ∈ S) (ht : Full H x t r)
    (A : X → Split N r)
    (hA : ∀ x ∈ S, Full H x t r → Regular (fun b => H (x,b)) t r (A x))
    (y : V N) : ContinuousAt (fun p : X × V N => k (A p.1) p.2) (x,y) := by
  have eq (x) (hx : x ∈ S) : fderiv ℝ (fun b => H (x,b)) t = derivative H x t :=
    (partial_derivative t (ha x hx)).fderiv
  obtain ⟨J,hj⟩ := unit_frame (hA _ hx ht)
  rw [eq x hx] at hj
  obtain ⟨hc,hu⟩ := continuous_expression (ha _ hx) hj y
  apply hc.congr_of_eventuallyEq
  filter_upwards [hu,continuous_fst.continuousAt.preimage_mem_nhds (ho.mem_nhds hx)]
    with p hp h
  obtain ⟨d,hd⟩ := ReferenceGram.independent hp
  have hr := hA _ h ⟨d,hd⟩
  have hf : AnalyticAt ℝ (fun b => H (p.1,b)) t :=
    (ha _ h).comp (analyticAt_const.prod analyticAt_id)
  have he := intrinsic hf hr (limit hm h t (ha _ h)) (J := J) (by rw [eq _ h]; exact hp) p.2
  dsimp only at he
  rw [eq _ h,partial_second (ha _ h)] at he
  exact he

end Divergence.ReferenceIntrinsic
