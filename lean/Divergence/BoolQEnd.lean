import Divergence.BoolQPath

/-! The signs for the compact closure of the second region T and
the Euclidean conclusion from either part of the invariant region. -/
open Set Filter Topology
noncomputable section
namespace Divergence.BoolQEnd
open Divergence.BoolQ

/-- Homogeneous form of the normal velocity, valid at d = 0 as well. -/
structure Signs (d β D B : ℝ) : Prop where
  values : ∃ α k g h p q : ℝ,
    0 ≤ d ∧ d ≤ β ∧ 0 ≤ α ∧ α^2 + β^2 + d^2 = 1 ∧
    0.33 ≤ k ∧ 0.19 ≤ g ∧ 0.47 ≤ h ∧ -0.358 ≤ p ∧ 0.26 ≤ q ∧
    -2*D = d*(p*α^2 + q*β^2 + 2*k*α*β) + (g*α+h*β)*(α^2+β^2-d^2) ∧
    (d = 0 → β = 0 → B = k/2)

theorem normal {d β D B : ℝ} (s : Signs d β D B) :
    D < 0 ∧ (d = 0 → D ≤ -0.095) ∧ (d = 0 → β = 0 → 0 < B) := by
  obtain ⟨a,k,g,h,p,q,hd,hb,ha,u,hk,hg,hh,hp,hq,e,b⟩ := s.values
  have hh' : 0 ≤ β := hd.trans hb
  have n (h0 : d = 0) : D ≤ -0.095 := by
    subst d
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at u
    rw [u] at e
    linarith [Geometry.boolq_normal a β g h ha hh' u hg hh]
  refine ⟨?_,n,fun z y => by rw [b z y]; linarith⟩
  rcases hd.eq_or_lt with he|he
  · linarith [n he.symm]
  have m : 0.47*d ≤ g*a+h*β := by nlinarith
  have ge : a^2 ≤ a^2+β^2-d^2 := by nlinarith
  have v := mul_le_mul m ge (sq_nonneg _) (by linarith)
  have i : -0.358*a^2 + 0.26*β^2 ≤ p*a^2+q*β^2+2*k*a*β := by
    linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg a),
      mul_le_mul_of_nonneg_right hq (sq_nonneg β),
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2*k) ha) hh']
  have pos : 0 < d*β^2 := mul_pos he (sq_pos_of_pos (he.trans_le hb))
  linarith only [pos,v,e,mul_le_mul_of_nonneg_left i hd,mul_nonneg hd (sq_nonneg a)]

/-- d⁻¹ is bounded by 1 plus the squared Euclidean norm. -/
theorem lower (z a w d : ℝ) (hd : 0 < d)
    (unit : d^2*(1+a^2*(1+z^2)+w^2) = 1) :
    1 ≤ (1+(z^2+a^2+w^2))*d ∧ d^2*(a^2+w^2) ≤ 1 := by
  have la : 1+a^2*(1+z^2)+w^2 ≤ (1+(z^2+a^2+w^2))^2 := by
    nlinarith [sq_nonneg (z^2+a^2+w^2),sq_nonneg (z^2-a^2),sq_nonneg (z^2+a^2-w^2),
      mul_nonneg (sq_nonneg z) (sq_nonneg w),mul_nonneg (sq_nonneg a) (sq_nonneg w)]
  have le : 1 ≤ ((1+(z^2+a^2+w^2))*d)^2 := by
    rw [mul_pow, mul_comm _ (d^2)]
    exact unit.ge.trans (mul_le_mul_of_nonneg_left la (sq_nonneg d))
  refine ⟨?_,?_⟩
  · nlinarith only [le,show 0 < (1+(z^2+a^2+w^2))*d by positivity]
  · rw [← unit]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg z)]

/-- The map P agrees with the normalized lift once the flow is in T.
The sublinear estimate is the energy estimate Prediction.norm_sq_sublinear.
D and B are the negative gradient components in the d and β directions. -/
theorem divergence {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {z a w : ℝ → ℝ} (q : Certificate z a w)
    (start : box (z 0) (a 0) (w 0) ∨ tail (z 0) (a 0) (w 0))
    (P : ℝ → K) (d β D B : K → ℝ)
    (cd : Continuous d) (cb : Continuous β) (cD : Continuous D) (cB : Continuous B)
    (signs : ∀ x, Signs (d x) (β x) (D x) (B x))
    (sub : Tendsto (fun t => (z t^2+a t^2+w t^2)/t) atTop (𝓝 0))
    (lift : ∀ t ≥ 0, tail (z t) (a t) (w t) →
      0 < d (P t) ∧ d (P t)^2*(1 + a t^2*(1+z t^2)+w t^2) = 1 ∧
      β (P t) = d (P t)*w t ∧ HasDerivAt w (d (P t)*B (P t)) t ∧
      HasDerivAt (fun r => a r^2 + w r^2) (-2*d (P t)*D (P t)) t) :
    (∀ t, 0 ≤ t → box (z t) (a t) (w t) ∨ tail (z t) (a t) (w t)) ∧
    (∃ s ≥ (0:ℝ), ∀ t ≥ s, tail (z t) (a t) (w t)) ∧
    Tendsto (fun t => -w t) atTop atBot ∧ Tendsto (fun t => d (P t)) atTop (𝓝 0) ∧
    ∀ x, MapClusterPt x atTop P → D x ≤ -0.095 := by
  obtain ⟨reg,late⟩ := entry q start
  refine ⟨reg,late,?_⟩
  obtain ⟨s,hs,stay⟩ := late
  have h : ∀ᶠ t in atTop, (1/2)/t ≤ d (P t) ∧ d (P t)^2*(a t^2+w t^2) ≤ 1 ∧
      HasDerivAt (fun r => a r^2+w r^2) (-2*d (P t)*D (P t)) t ∧ 0 ≤ w t ∧
      β (P t) = d (P t)*w t ∧ HasDerivAt w (d (P t)*B (P t)) t := by
    filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop s,
      sub.eventually (gt_mem_nhds zero_lt_one)] with t ht ht' lim
    have ht0 := hs.trans ht'
    obtain ⟨pos,u,b,der,dv⟩ := lift t ht0 (stay t ht')
    obtain ⟨low,up⟩ := lower _ _ _ _ pos u
    refine ⟨?_,up,dv,zero_le_one.trans (stay t ht').2.2,b,der⟩
    have hp := zero_lt_one.trans ht
    rw [div_le_iff₀ hp]
    have m : z t^2+a t^2+w t^2 < t := by simpa using (div_lt_iff₀ hp).mp lim
    linarith [mul_le_mul_of_nonneg_right (by linarith : 1+(z t^2+a t^2+w t^2) ≤ 2*t) pos.le]
  have hd := (Root.face (by norm_num : (0:ℝ) < 1/2) cD (fun x => (normal (signs x)).1)
    (p := P) (d := d) (V := fun t => a t^2+w t^2)
    (h.mono fun _ v => ⟨v.1,v.2.1,v.2.2.1⟩)).2
  have hw := Root.signed (by norm_num : (0:ℝ) < 1/2) cd cb cB
    (fun x => (normal (signs x)).2.2) hd (w := w) (h.mono fun _ v => ⟨v.1,v.2.2.2⟩)
  refine ⟨tendsto_neg_atTop_atBot.comp hw,hd,?_⟩
  intro x hx
  apply (normal (signs x)).2.1
  let : (𝓝 x ⊓ map P atTop).NeBot := hx
  have m : Tendsto d (map P atTop) (𝓝 0) := by rw [tendsto_map'_iff]; exact hd
  exact tendsto_nhds_unique (cd.continuousAt.tendsto.mono_left inf_le_left)
    (m.mono_left inf_le_right)

end Divergence.BoolQEnd
