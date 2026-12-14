import Divergence.Inward
import Divergence.Geometry

/-! The two regions in the BoolQ reconstruction. The analytic proof
takes the face inequalities of Appendix A as certificate inputs.
The checkpoint coordinates are exact binary64 values, encoded by
their integer numerator and power-of-two denominator. -/

open Set Filter Topology
noncomputable section
namespace Divergence.BoolQ

def box (z a w : ℝ) : Prop :=
  0.09 ≤ z ∧ z ≤ 0.70 ∧ 0.740 - 0.700*z ≤ a ∧ a ≤ 0.640 + 0.750*z ∧
    0.665 + 0.480*z ≤ w ∧ w ≤ 0.610 + 2.200*z

def tail (z a w : ℝ) : Prop := 0.70 ≤ z ∧ 0 ≤ a ∧ 1 ≤ w

def init (z a w : ℝ) : Prop :=
  0.09 < z ∧ 0 < a ∧ 0.715 < w ∧ 1.01 < a + 0.46*w

theorem recorded :
    (let z : ℝ := 1718481744673501/18014398509481984
     let a : ℝ := 1533319597989313/2251799813685248
     let w : ℝ := 6448872013598217/9007199254740992
     box z a w ∧ init z a w) ∧
    (let z : ℝ := 1250835146489039/281474976710656
     let a : ℝ := 2162628076653577/1125899906842624
     let w : ℝ := 5191295049013661/562949953421312
     tail z a w ∧ init z a w) := by
  norm_num [box,init,tail]

/-- A possibly tangent boundary with velocity equal to a nonnegative
factor times a strictly positive continuous coefficient. -/
theorem factored {f g k : ℝ → ℝ} {t : ℝ}
    (der : ∀ᶠ s in 𝓝[≥] t, HasDerivAt f (g s * k s) s)
    (h : 0 ≤ f t) (hg : ∀ᶠ s in 𝓝[≥] t, 0 ≤ g s)
    (hk : f t = 0 → 0 < k t) (hc : ContinuousAt k t) :
    ∀ᶠ s in 𝓝[≥] t, 0 ≤ f s := by
  rcases h.eq_or_lt with he|he
  · have hp : ∀ᶠ s in 𝓝[≥] t, 0 < k s :=
      hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds (hk he.symm))
    obtain ⟨b,hb,hall⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (der.and (hg.and hp))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with s hs hs'
    have sub : Icc t s ⊆ Icc t b := Icc_subset_Icc_right (le_of_lt hs')
    have q := Inward.advance (d := fun x => g x * k x) (f := f) (c := 0)
      (show t ≤ s from hs) (fun x hx => (hall (sub hx)).1)
      (fun x hx => mul_nonneg (hall (sub hx)).2.1 (hall (sub hx)).2.2.le)
    linarith
  · exact ((mem_of_mem_nhdsWithin self_mem_Ici der).continuousAt.continuousWithinAt.tendsto.eventually
      (lt_mem_nhds he)).mono fun _ h' => le_of_lt h'

variable {z a w : ℝ → ℝ}

structure Certificate (z a w : ℝ → ℝ) where
  dz : ℝ → ℝ
  da : ℝ → ℝ
  dw : ℝ → ℝ
  factor : ℝ → ℝ
  c : ℝ
  pos : 0 < c
  derivs : ∀ t, 0 ≤ t → HasDerivAt z (dz t) t ∧ HasDerivAt a (da t) t ∧ HasDerivAt w (dw t) t
  onBox : ∀ t, 0 ≤ t → box (z t) (a t) (w t) →
    c ≤ dz t ∧
    (a t = 0.740 - 0.700*z t → 0 < da t + 0.700*dz t) ∧
    (a t = 0.640 + 0.750*z t → 0 < 0.750*dz t - da t) ∧
    (w t = 0.665 + 0.480*z t → 0 < dw t - 0.480*dz t) ∧
    (w t = 0.610 + 2.200*z t → 0 < 2.200*dz t - dw t)
  near : ∀ t, 0 ≤ t → ContinuousAt factor t ∧ dz t = a t * factor t
  onTail : ∀ t, 0 ≤ t → tail (z t) (a t) (w t) →
    (a t = 0 → 0 < da t) ∧ (w t = 1 → 0 < dw t) ∧ (z t = 0.70 → 0 < factor t)

private theorem local_tail (q : Certificate z a w) {t : ℝ} (ht : 0 ≤ t)
    (h : tail (z t) (a t) (w t)) :
    ∀ᶠ s in 𝓝[≥] t, tail (z s) (a s) (w s) := by
  obtain ⟨_,ad,wd⟩ := q.derivs t ht
  obtain ⟨u,v,r⟩ := q.onTail t ht h
  have ha := Inward.nonneg ad h.2.1 u
  have hw := Inward.nonneg (wd.sub_const 1) (sub_nonneg.mpr h.2.2)
    (fun he => v (sub_eq_zero.mp he))
  have hz : ∀ᶠ s in 𝓝[≥] t, 0 ≤ z s - 0.70 := by
    refine factored (f := fun x => z x - 0.70) ?_ (sub_nonneg.mpr h.1) ha
      (fun he => r (sub_eq_zero.mp he)) (q.near t ht).1
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hh := ht.trans (show t ≤ s from hs)
    rw [← (q.near s hh).2]
    exact (q.derivs s hh).1.sub_const _
  filter_upwards [hz,ha,hw] with s zs as' ws using
    ⟨sub_nonneg.mp zs,as',sub_nonneg.mp ws⟩

private theorem local_union (q : Certificate z a w) {t : ℝ} (ht : 0 ≤ t)
    (h : box (z t) (a t) (w t) ∨ tail (z t) (a t) (w t)) :
    ∀ᶠ s in 𝓝[≥] t, box (z s) (a s) (w s) ∨ tail (z s) (a s) (w s) := by
  by_cases hT : tail (z t) (a t) (w t)
  · exact (local_tail q ht hT).mono fun _ hh => Or.inr hh
  have b := h.resolve_right hT
  obtain ⟨zl,zu,al,au,wl,wu⟩ := (show box _ _ _ from b)
  have lt : z t < 0.70 := zu.lt_of_ne fun eq => hT ⟨eq.ge,by linarith,by linarith⟩
  obtain ⟨zd,ad,wd⟩ := q.derivs t ht
  obtain ⟨e,e1,e2,e3,e4⟩ := q.onBox t ht ⟨zl,zu,al,au,wl,wu⟩
  have z1 := Inward.nonneg (zd.sub_const 0.09) (sub_nonneg.mpr zl) (fun _ => q.pos.trans_le e)
  have z2 := zd.continuousAt.continuousWithinAt (s := Ici t) |>.tendsto.eventually (gt_mem_nhds lt)
  have a1 := Inward.nonneg (ad.fun_sub ((zd.const_mul 0.700).const_sub 0.740))
    (sub_nonneg.mpr al) (fun he => by simpa using e1 (sub_eq_zero.mp he))
  have a2 := Inward.nonneg (((zd.const_mul 0.750).const_add 0.640).fun_sub ad)
    (sub_nonneg.mpr au) (fun he => e2 (sub_eq_zero.mp he).symm)
  have w1 := Inward.nonneg (wd.fun_sub ((zd.const_mul 0.480).const_add 0.665))
    (sub_nonneg.mpr wl) (fun he => e3 (sub_eq_zero.mp he))
  have w2 := Inward.nonneg (((zd.const_mul 2.200).const_add 0.610).fun_sub wd)
    (sub_nonneg.mpr wu) (fun he => e4 (sub_eq_zero.mp he).symm)
  filter_upwards [z1,z2,a1,a2,w1,w2] with s i j k l m n
  exact Or.inl ⟨sub_nonneg.mp i,le_of_lt j,sub_nonneg.mp k,sub_nonneg.mp l,
    sub_nonneg.mp m,sub_nonneg.mp n⟩

/-- Invariance of the union, entry in finite time, and invariance of T. -/
theorem entry (q : Certificate z a w)
    (start : box (z 0) (a 0) (w 0) ∨ tail (z 0) (a 0) (w 0)) :
    (∀ t, 0 ≤ t → box (z t) (a t) (w t) ∨ tail (z t) (a t) (w t)) ∧
    ∃ s ≥ (0:ℝ), ∀ t ≥ s, tail (z t) (a t) (w t) := by
  let f := fun s => (z s,a s,w s)
  let T := {p : ℝ × ℝ × ℝ | tail p.1 p.2.1 p.2.2}
  let B := {p : ℝ × ℝ × ℝ | box p.1 p.2.1 p.2.2}
  have x : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
  have y : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := by fun_prop
  have u : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := by fun_prop
  have ct : IsClosed T := (isClosed_le continuous_const x).inter
    ((isClosed_le continuous_const y).inter (isClosed_le continuous_const u))
  have cb : IsClosed B := (isClosed_le continuous_const x).inter
    ((isClosed_le x continuous_const).inter
    ((isClosed_le (continuous_const.sub (continuous_const.mul x)) y).inter
    ((isClosed_le y (continuous_const.add (continuous_const.mul x))).inter
    ((isClosed_le (continuous_const.add (continuous_const.mul x)) u).inter
      (isClosed_le u (continuous_const.add (continuous_const.mul x)))))))
  have cf (s t : ℝ) (hs : 0 ≤ s) : ContinuousOn f (Icc s t) := by
    intro r hr
    obtain ⟨h1,h2,h3⟩ := q.derivs r (hs.trans hr.1)
    exact (h1.continuousAt.prodMk (h2.continuousAt.prodMk h3.continuousAt)).continuousWithinAt
  have stay (t) (ht : 0 ≤ t) : f t ∈ B ∪ T :=
    Inward.stay (P := fun x => f x ∈ B ∪ T) start
      ((cf 0 t le_rfl).preimage_isClosed_of_isClosed isClosed_Icc (cb.union ct))
      (fun _ h => local_union q h.1) t (right_mem_Icc.mpr ht)
  refine ⟨stay,?_⟩
  have enter : ∃ s ≥ 0, f s ∈ T := by
    by_contra! no
    let b := (1 + |z 0|) / q.c
    have cp := q.pos
    have hb : 0 ≤ b := by unfold b; positivity
    have hb' (r) (hr : 0 ≤ r) : box (z r) (a r) (w r) :=
      (stay r hr).resolve_right (no r hr)
    have adv := Inward.advance hb (fun x hx => (q.derivs x hx.1).1)
      (fun x hx => (q.onBox x hx.1 (hb' x hx.1)).1)
    have eq : q.c * b = 1 + |z 0| := mul_div_cancel₀ _ cp.ne'
    linarith [(hb' b hb).2.1,neg_le_abs (z 0)]
  obtain ⟨s,hs,hh⟩ := enter
  refine ⟨s,hs,fun t ht => ?_⟩
  exact Inward.stay (P := fun x => f x ∈ T) hh
    ((cf s t hs).preimage_isClosed_of_isClosed isClosed_Icc ct)
    (fun _ h => local_tail q (hs.trans h.1)) t (right_mem_Icc.mpr ht)

end Divergence.BoolQ
