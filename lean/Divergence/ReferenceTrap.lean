import Divergence.Barrier

/-! Trapping a gradient flow with a nonsmooth auxiliary function.
A differentiable lower support along a path suffices, even at a zero
of the vector whose norm occurs in the auxiliary function. -/

open Filter Topology Set
noncomputable section
namespace Divergence.ReferenceTrap

/-- On any interval, continuous functions with a strictly decreasing
smooth lower support at each point cannot exceed the initial value. -/
theorem supported {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Icc a b, ∃ g : ℝ → ℝ, ∃ d < (0:ℝ), g t = f t ∧
      (∀ u ∈ Icc a b, g u ≤ f u) ∧ HasDerivAt g d t) :
    f b ≤ f a := by
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  rcases ht.1.eq_or_lt with he|hlt
  · exact he.symm ▸ (show f b ≤ f t from hmax (right_mem_Icc.mpr hab))
  obtain ⟨g,d,hd,he,hg,der⟩ := h t ht
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.1 der).1
  obtain ⟨u,hu,neg⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT hlt)).and
    (hs.eventually_lt_const hd)).exists
  have hu' : u ∈ Icc a b := ⟨hu.1.le,hu.2.le.trans ht.2⟩
  have le : g u ≤ g t := (hg u hu').trans ((hmax hu').trans_eq he.symm)
  rw [slope_def_field] at neg
  exact False.elim (neg.not_ge (div_nonneg_of_nonpos (sub_nonpos.2 le) (sub_nonpos.2 hu.2.le)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A support inequality used before exit from the parameter chart. -/
def Falling (L F : E → ℝ) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ G : E → ℝ, ∃ d < (0:ℝ), G x = F x ∧ (∀ y ∈ U, G y ≤ F y) ∧
    Barrier.along L G x d

theorem solution [ProperSpace E] {L F : E → ℝ} {U : Set E} {a b c : ℝ}
    (cl : IsClosed U) (loss : ContDiff ℝ 2 L) (cont : ContinuousOn F U)
    (fall : Falling L F U) (low : ∀ x ∈ U, c ≤ L x)
    (inside : ∀ x ∈ U, L x ≤ a → F x ≤ b → x ∈ interior U)
    {p : E} (hp : p ∈ U) (h0 : L p ≤ a) (h1 : F p ≤ b) :
    ∃ θ : ℝ → E, θ 0 = p ∧ (∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t) ∧
      (∀ t, 0 ≤ t → θ t ∈ U) ∧ Tendsto (fun t => ‖θ t‖) atTop atTop := by
  let S := U ∩ {x | L x ≤ a} ∩ {x | F x ≤ b}
  have closed : IsClosed S := (cont.mono inter_subset_left).preimage_isClosed_of_isClosed
    (cl.inter (isClosed_le loss.continuous continuous_const)) isClosed_Iic
  have inv : Flow.ForwardInvariant S (fun x => -gradient L x) := by
    intro θ T hT hi sol
    have hc : ContinuousOn θ (Icc 0 T) :=
      fun t ht => (sol t ht).continuousAt.continuousWithinAt
    have cls : IsClosed (θ ⁻¹' S ∩ Icc 0 T) := by
      rw [inter_comm]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc closed
    refine cls.Icc_subset_of_forall_exists_gt hi ?_ (right_mem_Icc.mpr hT)
    intro t ht y hy
    have ht' := sol t ⟨ht.2.1,ht.2.2.le⟩
    have hs : θ t ∈ S := ht.1
    have hu := mem_interior_iff_mem_nhds.mp (inside _ hs.1.1 hs.1.2 hs.2)
    have hh := ht'.continuousAt.preimage_mem_nhds hu
    obtain ⟨s,hts,hB⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
      (mem_nhdsWithin_of_mem_nhds (inter_mem hh (inter_mem (gt_mem_nhds ht.2.2) (gt_mem_nhds hy))))
    have maps : MapsTo θ (Icc t s) U := fun r hr => (hB hr).1
    have stop := hB (right_mem_Icc.mpr hts.le)
    have sub : Icc t s ⊆ Icc 0 T := fun r hr => ⟨ht.2.1.trans hr.1,(hB hr).2.1.le⟩
    have le : F (θ s) ≤ F (θ t) := by
      refine supported hts.le (cont.comp (hc.mono sub) maps) ?_
      intro r hr
      obtain ⟨G,d,hd,eq,sg,der⟩ := fall _ (maps hr)
      exact ⟨G ∘ θ,d,hd,eq,fun u hu => sg _ (maps hu),der θ r rfl (sol r (sub hr))⟩
    have le' : L (θ s) ≤ a :=
      Flow.sublevel_forward_invariant (loss.differentiable (by decide)) a θ s
        (ht.2.1.trans hts.le) hi.1.2 (fun r hr => sol r ⟨hr.1,hr.2.trans stop.2.1.le⟩)
    exact ⟨s,⟨⟨stop.1,le'⟩,le.trans hs.2⟩,hts,stop.2.2.le⟩
  have nc (x) (hx : x ∈ S) : gradient L x ≠ 0 := by
    intro hz
    obtain ⟨G,d,hd,_,_,der⟩ := fall _ hx.1.1
    have g := der (fun _ => x) 0 rfl (by rw [hz,neg_zero]; exact hasDerivAt_const _ _)
    exact hd.ne (g.unique (hasDerivAt_const _ _))
  obtain ⟨θ,init,sol,stay,div,_⟩ := Flow.global_divergence loss closed inv
    ⟨c,fun x hx => low _ hx.1.1⟩ nc (x := p) ⟨⟨hp,h0⟩,h1⟩
  exact ⟨θ,init,sol,fun t ht => (stay t ht).1.1,div⟩

end Divergence.ReferenceTrap
