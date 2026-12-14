import Divergence.ReferenceDynamics

/-! Dynamics of the fixed-reference network. In addition to the local
estimates in Chart, a section lifts the signed ray (s,z₀) to finite weights.
The same section supplies starts on one side and better finite values on
the other. No assumption about an orbit is needed. -/

open Filter Topology Set
noncomputable section
namespace Divergence.Reference
open ReferenceDynamics ReferenceControl
variable {E P Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup Y]
    {L w : E → ℝ} {F : E → Y} {fit : Y} {m κ : ℝ}
    (a : Chart L w F fit m κ P)

/-- Values of the graph and its z-gradient on the signed ray through
the projected target. Only the loss needs a derivative across s = 0. -/
structure Ray where
  x : ℝ → E
  f : ℝ → ℝ
  base : f 0 = m
  slope : HasDerivAt f κ 0
  equal : ∀ᶠ t in 𝓝[≠] (0:ℝ), w (x t) = t⁻¹ ∧ L (x t) = f t
  hD : Tendsto (fun t => a.D (x t)) (𝓝[>] 0) (𝓝 0)
  hz : Tendsto (fun t => a.z (x t)) (𝓝[>] 0) (𝓝 a.z₀)
  hp : Tendsto (fun t => a.p (x t)) (𝓝[>] 0) (𝓝 0)

variable (r : Ray a)

include r in
theorem improve : ∃ y, L y < m := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.1 r.slope).1
  obtain ⟨t,ht,he,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin).and
    ((r.equal.filter_mono (nhdsLT_le_nhdsNE _)).and (hs.eventually_const_lt a.hκ))).exists
  use r.x t
  rw [he.2]
  rw [slope_def_field,r.base,sub_zero] at h
  exact sub_neg.mp ((div_pos_iff.mp h).resolve_left (fun hp => ht.not_ge hp.2.le)).1

include r in
theorem reference [ProperSpace E] :
    (∃ y, L y < m) ∧
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, ∃ θ : ℝ → E,
      θ 0 = x ∧ (∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t) ∧
      Tendsto (fun t => L (θ t)) atTop (𝓝 m) ∧
      Tendsto (fun t => F (θ t)) atTop (𝓝 fit) ∧
      Tendsto (fun t => |w (θ t)| / (3*κ*t)^((1:ℝ)/3)) atTop (𝓝 1) := by
  let s := fun x => (w x)⁻¹
  obtain ⟨k,hk,j,hj,ε,he,hfall⟩ := decreasing (L := L) (D := a.D) (s := s) (p := a.p) a.hc a.hC
  let W := max a.W ε⁻¹
  have hW : 0 < W := a.hW.trans_le (le_max_left _ _)
  let U := box w a.D a.z a.z₀ a.R W a.δ
  let B := ReferenceControl.guard a.D s a.p k j
  have inc : U ⊆ box w a.D a.z a.z₀ a.R a.W a.δ :=
    fun _ hx => ⟨hx.1,(le_max_left _ _).trans hx.2.1,hx.2.2⟩
  have cl : IsClosed U := (isClosed_le a.cD continuous_const).inter
    ((isClosed_le continuous_const a.cw).inter
      (isClosed_le (a.cz.sub continuous_const).norm continuous_const))
  have sp (x) (hx : x ∈ U) : 0 < w x := hW.trans_le hx.2.1
  have fall : ReferenceTrap.Falling L B U := by
    refine hfall U fun x hx => ⟨inv_pos.mpr (sp x hx),?_,a.control _ (inc hx)⟩
    exact (inv_le_comm₀ (sp x hx) he).mpr ((le_max_right _ _).trans hx.2.1)
  have cb : ContinuousOn B U := by
    have cs : ContinuousOn s U := a.cw.continuousOn.inv₀ fun x hx => (sp x hx).ne'
    exact (a.cD.continuousOn.add (continuousOn_const.mul
      (cs.mul (a.cp.mono inc).norm))).add (continuousOn_const.mul cs)
  let A := m + min (a.c * W⁻¹ / 2) (a.δ^2 / 4)
  have hA : m < A := lt_add_of_pos_right _ (lt_min
    (half_pos (mul_pos a.hc (inv_pos.mpr hW))) (div_pos (sq_pos_of_pos a.hδ) (by norm_num)))
  have inside (x) (hx : x ∈ U) (hl : L x ≤ A) (hb : B x ≤ a.R/2) : x ∈ interior U := by
    have hs := inv_pos.mpr (sp x hx)
    have dh : a.D x < a.R := by
      unfold B ReferenceControl.guard s at hb
      linarith only [hb,mul_pos hj hs,mul_nonneg hk.le (mul_nonneg hs.le (norm_nonneg (a.p x))),a.hR]
    have h := a.gap _ (inc hx)
    have wh : W < w x := by
      apply lt_of_le_of_ne hx.2.1
      intro eq
      rw [← eq] at h
      unfold A at hl
      linarith only [hl,h,min_le_left (a.c * W⁻¹ / 2) (a.δ^2 / 4),
        mul_pos a.hc (inv_pos.mpr hW),sq_nonneg ‖a.z x - a.z₀‖]
    have zh : ‖a.z x - a.z₀‖ < a.δ := by
      by_contra! le
      unfold A at hl
      linarith only [hl,h,mul_pos a.hc hs,min_le_right (a.c * W⁻¹ / 2) (a.δ^2 / 4),
        pow_le_pow_left₀ a.hδ.le le 2,sq_pos_of_pos a.hδ]
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [a.cD.continuousAt.eventually (gt_mem_nhds dh),
      a.cw.continuousAt.eventually (lt_mem_nhds wh),
      (a.cz.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds zh)] with y hy hw hz
    exact ⟨hy.le,hw.le,hz.le⟩
  let S := U ∩ {x | L x ≤ A} ∩ {x | B x ≤ a.R/2}
  refine ⟨improve a r,interior S,isOpen_interior,?_,?_⟩
  · have hw : Tendsto (fun t => w (r.x t)) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.congr' ((r.equal.filter_mono (nhdsGT_le_nhdsNE _)).mono
        fun _ h => h.1.symm)
    have hs : Tendsto (fun t => s (r.x t)) (𝓝[>] 0) (𝓝 0) := hw.inv_tendsto_atTop
    have hb : Tendsto (fun t => B (r.x t)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [B,ReferenceControl.guard,norm_zero,mul_zero,add_zero] using
        (r.hD.add ((hs.mul r.hp.norm).const_mul k)).add (hs.const_mul j)
    have hl : Tendsto (fun t => L (r.x t)) (𝓝[>] 0) (𝓝 m) := by
      have hy := r.slope.continuousAt.tendsto
      rw [r.base] at hy
      exact (hy.mono_left nhdsWithin_le_nhds).congr'
        ((r.equal.filter_mono (nhdsGT_le_nhdsNE _)).mono fun _ h => h.2.symm)
    have hz : Tendsto (fun t => ‖a.z (r.x t) - a.z₀‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self,norm_zero] using (r.hz.sub_const a.z₀).norm
    obtain ⟨t,hd,hw',hz',hl',hb'⟩ := ((r.hD.eventually_lt_const a.hR).and
      ((hw.eventually (eventually_ge_atTop W)).and ((hz.eventually_lt_const a.hδ).and
      ((hl.eventually_lt_const hA).and (hb.eventually_lt_const (half_pos a.hR)))))).exists
    have hx : r.x t ∈ U := ⟨hd.le,hw',hz'.le⟩
    have hu := mem_interior_iff_mem_nhds.mp (inside _ hx hl'.le hb'.le)
    refine ⟨r.x t,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hu,a.loss.continuous.continuousAt.eventually (gt_mem_nhds hl'),
      (cb.continuousAt hu).eventually (gt_mem_nhds hb')] with y hy h1 h2
    exact ⟨⟨hy,h1.le⟩,h2.le⟩
  · intro x hx
    have hp : x ∈ S := interior_subset hx
    obtain ⟨θ,init,sol,stay,div⟩ := ReferenceTrap.solution cl a.loss cb fall
      (fun _ hu => lower a _ (inc hu)) inside hp.1.1 hp.1.2 hp.2
    exact ⟨θ,init,sol,limits a θ sol (fun _ h => inc (stay _ h)) div⟩

end Divergence.Reference
