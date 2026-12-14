import Divergence.BoolQAngular
import Divergence.BoolQField

/-! First arrival at the missing face for the compact BoolQ model.
The angular equations apply only on the open positive chart. The
limiting signs on the face are obtained from the finite-interval
corridor and continuity of the normalized root. -/

open Filter Topology Set Real
noncomputable section
namespace Divergence.BoolQAngularCross
open BoolQPath BoolQAngular

variable (c : Arc) {θ s w α β d : ℝ → ℝ}

/-- The compact ODE at a single time within the positive chart. -/
def solves (θ s w : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt θ (s t * factor c (θ t) (s t) (w t)) t ∧
  HasDerivAt s (ds c (θ t) (s t) (w t)) t ∧
  HasDerivAt w (dw c (θ t) (s t) (w t)) t

private theorem continuous_factor (cb : Continuous c.b) {t : ℝ} (h : solves c θ s w t) :
    ContinuousAt (fun t => factor c (θ t) (s t) (w t)) t := by
  obtain ⟨dθ,ds₀,dw₀⟩ := h
  have a := dθ.continuousAt
  have b := ds₀.continuousAt
  have e := dw₀.continuousAt
  have tr : Continuous (fun u : ℝ => dk c u) := by
    unfold dk
    fun_prop
  have tr' : Continuous (fun u : ℝ => dg c u) := by
    unfold dg
    fun_prop
  exact ((((cb.continuousAt.comp a).mul b).add ((tr.continuousAt.comp a).mul e)).sub
    (tr'.continuousAt.comp a)).div (continuousAt_const.mul
      ((continuousAt_const.add (continuousAt_const.mul (b.pow 2))).add (e.pow 2)))
    (by dsimp; positivity)

/-- The corridor persists up to every time strictly before first contact.
Only the equations valid on that half-open interval are used. -/
theorem before (cb : Continuous c.b) {T : ℝ}
    (h0 : corridor left right (θ 0) (s 0) (w 0))
    (flow : ∀ t ∈ Ico 0 T, solves c θ s w t) :
    ∀ t ∈ Ico 0 T, corridor left right (θ t) (s t) (w t) := by
  let Y := fun t => (θ t,s t,w t)
  let K : Set (ℝ × ℝ × ℝ) := {p | corridor left right p.1 p.2.1 p.2.2}
  have x : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
  have y : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := by fun_prop
  have u : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := by fun_prop
  have hc : IsClosed K := (isClosed_le continuous_const x).inter
    ((isClosed_le x continuous_const).inter ((isClosed_le continuous_const y).inter
    ((isClosed_le continuous_const u).inter
      (isClosed_le continuous_const (y.add (continuous_const.mul u))))))
  intro b hb
  have cy : ContinuousOn Y (Icc 0 b) := by
    intro t ht
    obtain ⟨a,v,g⟩ := flow t ⟨ht.1,ht.2.trans_lt hb.2⟩
    exact (a.continuousAt.prodMk (v.continuousAt.prodMk g.continuousAt)).continuousWithinAt
  refine Inward.stay (P := fun t => Y t ∈ K) h0
    (cy.preimage_isClosed_of_isClosed isClosed_Icc hc) ?_ b (right_mem_Icc.mpr hb.1)
  intro t ht h
  obtain ⟨fl,fr,ls,sum,ww,_⟩ := faces c (θ := θ t) (s := s t) (w := w t) h
  obtain ⟨ll,rr,ss,wl,sl⟩ := (show corridor left right (θ t) (s t) (w t) from h)
  have sol := flow t ⟨ht.1,ht.2.le.trans_lt hb.2⟩
  have cf := continuous_factor c cb sol
  obtain ⟨_,ds,dw⟩ := sol
  have hs := Inward.nonneg ds ss ls
  have hw := Inward.nonneg (dw.sub_const 0.715) (sub_nonneg.mpr wl) (by
    intro e
    change w t - 0.715 = 0 at e
    linarith [ww (by linarith)])
  have hm := Inward.nonneg ((ds.fun_add (dw.const_mul 0.46)).sub_const 1.01)
    (sub_nonneg.mpr sl) (fun e => sum (sub_eq_zero.mp e))
  have hder : ∀ᶠ p in 𝓝[≥] t, HasDerivAt θ (s p * factor c (θ p) (s p) (w p)) p := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (ht.2.le.trans_lt hb.2))] with p hp ht'
    exact (flow p ⟨ht.1.trans hp,ht'⟩).1
  have hl := BoolQ.factored (f := fun p => θ p - left)
    (hder.mono fun _ e => e.sub_const left) (sub_nonneg.mpr ll) hs
    (fun e => fl (sub_eq_zero.mp e)) cf
  have hu := BoolQ.factored (f := fun p => right - θ p) (k := fun p => -factor c (θ p) (s p) (w p))
    (hder.mono fun p e => by rw [mul_neg]; exact e.const_sub right) (sub_nonneg.mpr rr)
    hs (fun e => neg_pos.mpr (fr (sub_eq_zero.mp e).symm)) cf.neg
  filter_upwards [hl,hu,hs,hw,hm] with p a b c d e
  exact ⟨sub_nonneg.mp a,sub_nonneg.mp b,c,sub_nonneg.mp d,sub_nonneg.mp e⟩

/-- Continuity of the original variables at contact preserves the arc
and both signs without requiring the ratios to be bounded. -/
theorem limiting {T : ℝ} (hT : 0 < T)
    (ct : ContinuousAt θ T) (ca : ContinuousAt α T) (cb : ContinuousAt β T)
    (pos : ∀ t ∈ Ico 0 T, 0 < d t)
    (inward : ∀ t ∈ Ico 0 T, corridor left right (θ t) (α t/d t) (β t/d t)) :
    θ T ∈ Icc left right ∧ 0 ≤ α T ∧ 0 ≤ β T := by
  have h : ∀ᶠ u in 𝓝[<] T, θ u ∈ Icc left right ∧ 0 ≤ α u ∧ 0 < β u := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)]
      with u hu hp
    have he : u ∈ Ico 0 T := ⟨(show 0 < u from hp).le,hu⟩
    obtain ⟨l,r,a,b,_⟩ := inward u he
    have p := pos u he
    exact ⟨⟨l,r⟩,by simpa only [zero_mul] using (le_div_iff₀ p).mp a,
      by linarith [(le_div_iff₀ p).mp b]⟩
  exact ⟨isClosed_Icc.mem_of_tendsto (ct.tendsto.mono_left nhdsWithin_le_nhds)
    (h.mono fun _ q => q.1),
    ge_of_tendsto (ca.tendsto.mono_left nhdsWithin_le_nhds) (h.mono fun _ q => q.2.1),
    ge_of_tendsto (cb.tendsto.mono_left nhdsWithin_le_nhds) (h.mono fun _ q => q.2.2.le)⟩

/-- Arrival at zero from nonnegative values is incompatible with a
strictly positive derivative there. -/
private theorem last_coordinate {t v : ℝ} (ht : 0 < t)
    (h : ∀ u ∈ Ico 0 t, 0 ≤ β u) (hb : 0 ≤ β t)
    (hv : 0 < v) (hd : β t = 0 → HasDerivAt β v t) : 0 < β t := by
  apply hb.lt_of_ne
  intro he
  have der := ((hd he.symm).tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).eventually
    (lt_mem_nhds hv)
  obtain ⟨u,h1,h2,h3⟩ := (der.and ((show ∀ᶠ u in 𝓝[<] t, u < t from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)))).exists
  change 0 < slope β t u at h1
  rw [slope_def_field,← he,sub_zero] at h1
  exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos
    (h u ⟨(show 0 < u from h3).le,h2⟩) (sub_nonpos.mpr h2.le))) h1

/-- Start 16 and its checkpoint both satisfy the input predicate
BoolQ.init. The ODE for the ratios is used only while d is positive.
At first contact only the unit constraint and the two actual components
of the spherical field are needed. In particular, the arc, the signs of
the root coordinates and the direction of crossing are conclusions. -/
theorem crosses {z a w₀ : ℝ} (h : BoolQ.init z a w₀)
    (cb : Continuous c.b)
    (ct : Continuous θ) (ca : Continuous α) (cp : Continuous β) (cd : Continuous d)
    (h0 : 0 < d 0)
    (hθ : θ 0 = arctan z) (hs : α 0 / d 0 = a * √(1+z^2)) (hw : β 0 / d 0 = w₀)
    (flow : ∀ t, 0 ≤ t → 0 < d t → solves c θ (fun u => α u / d u) (fun u => β u / d u) t)
    (unit : ∀ t, α t ^ 2 + β t ^ 2 + d t ^ 2 = 1)
    (normal : ∀ t > 0, d t = 0 →
      HasDerivAt d (-(g c (θ t) * α t + c.h * β t) / 2) t)
    (side : ∀ t > 0, d t = 0 → β t = 0 → α t = 1 →
      HasDerivAt β (k c (θ t) / 2) t) :
    ∃ t > 0, d t = 0 ∧ (∀ u ∈ Ico 0 t, 0 < d u) ∧
      θ t ∈ Icc left right ∧ 0 ≤ α t ∧ 0 < β t ∧
      (∃ v < 0, HasDerivAt d v t) ∧ ∀ᶠ u in 𝓝[>] t, d u < 0 := by
  let s := fun u => α u / d u
  let w := fun u => β u / d u
  have start : corridor left right (θ 0) (s 0) (w 0) := by
    unfold s w
    rw [hθ,hs,hw]
    exact initial h
  have chart (pos : ∀ t, 0 ≤ t → 0 < d t) : Nonempty (Angular left right θ s w) :=
    path c cb (fun t ht => flow t ht (pos t ht))
  have arrival (t : ℝ) (ht : 0 < t) (early : ∀ u ∈ Ico 0 t, 0 < d u) (e : d t = 0) :
      θ t ∈ Icc left right ∧ 0 ≤ α t ∧ 0 < β t ∧ ∃ v < 0, HasDerivAt d v t := by
    have inside := before c cb start (T := t) (fun u hu => flow u hu.1 (early u hu))
    obtain ⟨arc,ha,hb⟩ := limiting ht ct.continuousAt ca.continuousAt cp.continuousAt early inside
    have eq : α t ^ 2 + β t ^ 2 = 1 := by simpa [e] using unit t
    obtain ⟨hk,hg,_⟩ := bounds c arc
    have neg := BoolQField.crossing_sign ha hb eq hg (show 0 < c.h by linarith [c.hh.1]) rfl
    refine ⟨arc,ha,?_,_,neg,normal t ht e⟩
    apply last_coordinate ht _ hb (by linarith : 0 < k c (θ t) / 2)
    · intro zero
      exact side t ht e zero (by nlinarith)
    · intro u hu
      have hu' : 0.715 ≤ β u / d u := (inside u hu).2.2.2.1
      linarith [(le_div_iff₀ (early u hu)).mp hu',early u hu]
  obtain ⟨t,ht,e,early,cross⟩ := BoolQPath.crosses cd h0 start chart
    (fun t ht early e => (arrival t ht early e).2.2.2)
  obtain ⟨a,b,p,v⟩ := arrival t ht early e
  exact ⟨t,ht,e,early,a,b,p,v,cross⟩

end Divergence.BoolQAngularCross
