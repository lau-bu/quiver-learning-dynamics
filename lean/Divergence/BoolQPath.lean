import Divergence.BoolQ
import Divergence.Root

/-! The compact and Euclidean continuations for BoolQ. The velocity
bounds are the separate interval and algebraic inputs in Appendix A. -/
open Set Filter Topology
noncomputable section
namespace Divergence.BoolQPath

def corridor (l r θ s w : ℝ) : Prop :=
  l ≤ θ ∧ θ ≤ r ∧ 0 ≤ s ∧ 0.715 ≤ w ∧ 1.01 ≤ s + 0.46*w

/-- Until the face is reached, s = α/d and w = β/d. The common factor
s in the angular field matters at the two corners with s = 0. -/
structure Angular (l r : ℝ) (θ s w : ℝ → ℝ) where
  f : ℝ → ℝ
  ds : ℝ → ℝ
  dw : ℝ → ℝ
  derivs : ∀ t, 0 ≤ t → ContinuousAt f t ∧ HasDerivAt θ (s t * f t) t ∧
      HasDerivAt s (ds t) t ∧ HasDerivAt w (dw t) t
  faces : ∀ t, 0 ≤ t → corridor l r (θ t) (s t) (w t) →
    (θ t = l → 0 < f t) ∧ (θ t = r → f t < 0) ∧
    (s t = 0 → 0 < ds t) ∧
    (s t + 0.46*w t = 1.01 → 0 < ds t + 0.46*dw t) ∧
    (w t ≤ 1 → 0.016 ≤ 2*dw t) ∧
    (1 ≤ w t → 0.268*w t + 0.47*(w t^2-1) ≤ 2*dw t)

variable {l r : ℝ} {θ s w : ℝ → ℝ}

/-- Pointwise inequalities from the compact field make the corridor
invariant on every time interval in the chart. -/
theorem stays (q : Angular l r θ s w) (h0 : corridor l r (θ 0) (s 0) (w 0)) :
    ∀ t, 0 ≤ t → corridor l r (θ t) (s t) (w t) := by
  let Y := fun t => (θ t,s t,w t)
  let K : Set (ℝ × ℝ × ℝ) := {p | corridor l r p.1 p.2.1 p.2.2}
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
    obtain ⟨_,a,v,g⟩ := q.derivs t ht.1
    exact (a.continuousAt.prodMk (v.continuousAt.prodMk g.continuousAt)).continuousWithinAt
  refine Inward.stay (P := fun t => Y t ∈ K) h0
    (cy.preimage_isClosed_of_isClosed isClosed_Icc hc) ?_ b (right_mem_Icc.mpr hb)
  intro t ht h
  obtain ⟨fl,fr,ls,sum,ww,_⟩ := q.faces t ht.1 h
  obtain ⟨ll,rr,ss,wl,sl⟩ := (show corridor l r (θ t) (s t) (w t) from h)
  obtain ⟨cf,_,ds,dw⟩ := q.derivs t ht.1
  have hs := Inward.nonneg ds ss ls
  have hw := Inward.nonneg (dw.sub_const 0.715) (sub_nonneg.mpr wl) (by
    intro e
    change w t - 0.715 = 0 at e
    linarith [ww (by linarith)])
  have hm := Inward.nonneg ((ds.fun_add (dw.const_mul 0.46)).sub_const 1.01)
    (sub_nonneg.mpr sl) (fun e => sum (sub_eq_zero.mp e))
  have hder : ∀ᶠ p in 𝓝[≥] t, HasDerivAt θ (s p * q.f p) p := by
    filter_upwards [self_mem_nhdsWithin] with p hp using (q.derivs p (ht.1.trans hp)).2.1
  have hl := BoolQ.factored (f := fun p => θ p - l)
    (hder.mono fun _ e => e.sub_const l) (sub_nonneg.mpr ll) hs
    (fun e => fl (sub_eq_zero.mp e)) cf
  have hu := BoolQ.factored (f := fun p => r - θ p) (k := fun p => -q.f p)
    (hder.mono fun p e => by rw [mul_neg]; exact e.const_sub r) (sub_nonneg.mpr rr)
    hs (fun e => neg_pos.mpr (fr (sub_eq_zero.mp e).symm)) cf.neg
  filter_upwards [hl,hu,hs,hw,hm] with p a b c d e
  exact ⟨sub_nonneg.mp a,sub_nonneg.mp b,c,sub_nonneg.mp d,sub_nonneg.mp e⟩

/-- A positive chart cannot contain the full compact path. The lower
bound before w=1 gives a time bound of 40, and the reciprocal estimate
then rules out eight more time units. -/
theorem finite_chart (q : Angular l r θ s w) (h0 : corridor l r (θ 0) (s 0) (w 0)) :
    False := by
  have h := stays q h0
  have gt (t : ℝ) (ht : 0 ≤ t) : 0.008 ≤ q.dw t := by
    rcases le_total (w t) 1 with he|he
    · linarith [(q.faces t ht (h t ht)).2.2.2.2.1 he]
    · nlinarith [(q.faces t ht (h t ht)).2.2.2.2.2 he]
  apply Geometry.boolq_chart_time w q.dw 40
  intro t ht
  have h40 := ht.1
  have hp : 0 ≤ t := by linarith
  have bound := Inward.advance hp (fun u hu => (q.derivs u hu.1).2.2.2)
    (fun u hu => gt u hu.1)
  have hw : 1 ≤ w t := by linarith [h0.2.2.2.1]
  exact ⟨hw,(q.derivs t hp).2.2.2,(q.faces t hp (h t hp)).2.2.2.2.2 hw⟩

/-- At a first arrival with negative normal velocity the trajectory
continues across the face. -/
theorem crosses {d : ℝ → ℝ} (hd : Continuous d) (h0 : 0 < d 0)
    (initial : corridor l r (θ 0) (s 0) (w 0))
    (chart : (∀ t, 0 ≤ t → 0 < d t) → Nonempty (Angular l r θ s w))
    (normal : ∀ t > 0, (∀ u ∈ Ico 0 t, 0 < d u) → d t = 0 →
      ∃ v < 0, HasDerivAt d v t) :
    ∃ t > 0, d t = 0 ∧ (∀ u ∈ Ico 0 t, 0 < d u) ∧ ∀ᶠ u in 𝓝[>] t, d u < 0 := by
  have h : ¬ ∀ t, 0 ≤ t → 0 < d t :=
    fun he => (chart he).elim fun q => finite_chart q initial
  push Not at h
  obtain ⟨T,hT,hne⟩ := h
  let Z := Icc 0 T ∩ {t | d t ≤ 0}
  have cl : IsCompact Z := isCompact_Icc.inter_right (isClosed_le hd continuous_const)
  obtain ⟨t,ht,htmin⟩ := cl.exists_isMinOn ⟨T,right_mem_Icc.mpr hT,hne⟩ continuous_id.continuousOn
  have early (u) (hu : u ∈ Ico 0 t) : 0 < d u := by
    by_contra! hu'
    exact hu.2.not_ge (htmin (show u ∈ Z from ⟨⟨hu.1,hu.2.le.trans ht.1.2⟩,hu'⟩))
  have ht0 : 0 < t := ht.1.1.lt_of_ne (by rintro rfl; exact h0.not_ge ht.2)
  have eq : d t = 0 := by
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' ht0.le hd.continuousOn ⟨ht.2,h0.le⟩
    have heq : u = t := le_antisymm hu.2 (htmin (show u ∈ Z from
      ⟨⟨hu.1,hu.2.trans ht.1.2⟩,he.le⟩))
    exact heq ▸ he
  obtain ⟨v,hv,der⟩ := normal t ht0 early eq
  refine ⟨t,ht0,eq,early,?_⟩
  filter_upwards [Inward.increase der.neg (neg_pos.mpr hv)] with u hu
  simpa [eq] using hu

end Divergence.BoolQPath
