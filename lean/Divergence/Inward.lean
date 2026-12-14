import Divergence.Barrier
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

/-! Local one-sided inequalities along solutions. The arguments use
actual right neighborhoods, including at intersections of faces. -/
open Set Filter Topology
noncomputable section
namespace Divergence.Inward

theorem right (P : ℝ → Prop) (t : ℝ) (ht : P t) (he : ∀ᶠ s in 𝓝[>] t, P s) :
    ∀ᶠ s in 𝓝[≥] t, P s := by
  obtain ⟨U,hU,h⟩ := eventually_nhdsWithin_iff.mp he |>.exists_mem
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with s hs hts
  rcases (show t ≤ s from hts).eq_or_lt with rfl|hl
  · exact ht
  · exact h s hs hl

theorem increase {f : ℝ → ℝ} {t v : ℝ} (hd : HasDerivAt f v t) (hv : 0 < v) :
    ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have h := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually (lt_mem_nhds hv)
  filter_upwards [h,self_mem_nhdsWithin] with s hs hst
  change 0 < slope f t s at hs
  rw [slope_def_field] at hs
  simpa using (lt_div_iff₀ (sub_pos.mpr (show t < s from hst))).mp hs

theorem nonneg {f : ℝ → ℝ} {t v : ℝ} (hd : HasDerivAt f v t)
    (ht : 0 ≤ f t) (hv : f t = 0 → 0 < v) : ∀ᶠ s in 𝓝[≥] t, 0 ≤ f s := by
  rcases ht.eq_or_lt with h|h
  · exact right _ _ ht ((increase hd (hv h.symm)).mono fun _ h' => ht.trans h'.le)
  · exact (hd.continuousAt.continuousWithinAt.tendsto.eventually (lt_mem_nhds h)).mono
      fun _ h' => le_of_lt h'

theorem stay {a b : ℝ} {P : ℝ → Prop}
    (ha : P a) (hc : IsClosed (Icc a b ∩ {s | P s}))
    (step : ∀ t ∈ Ico a b, P t → ∀ᶠ s in 𝓝[≥] t, P s) :
    ∀ t ∈ Icc a b, P t := by
  rw [inter_comm] at hc
  suffices Icc a b ⊆ {s | P s} from fun _ h => this h
  apply hc.Icc_subset_of_forall_exists_gt ha
  intro x hx y hy
  obtain ⟨s,hs,h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    ((step x hx.2 hx.1).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)))
  have he := h (right_mem_Icc.mpr hs.le)
  exact ⟨s,he.1,hs,he.2.le⟩

theorem advance {f d : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc a b, c ≤ d t) : f a + c * (b-a) ≤ f b := by
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f d h
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  have hv := hd t (Ioo_subset_Icc_self ht)
  rw [eq] at hv
  linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hv]

/-- A positive derivative of size c/t below every fixed threshold
forces divergence, even if the estimate holds only on late tails. -/
theorem log_growth {f d : ℝ → ℝ}
    (drift : ∀ M > 0, ∃ c > 0, ∀ᶠ t : ℝ in atTop,
      HasDerivAt f (d t) t ∧ (f t ≤ M → c / t ≤ d t)) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  let M := max 1 m
  obtain ⟨c,hc,h⟩ := drift M (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨a,ha⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  have ex : ∃ s ≥ a, M ≤ f s := by
    by_contra! hlow
    have hlim := Real.tendsto_log_atTop.const_mul_atTop hc
    obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop a).and
      (hlim.eventually (eventually_gt_atTop (M - f a + c * Real.log a)))).exists
    have hmono : f a - c * Real.log a + 0 * (b-a) ≤ f b - c * Real.log b := by
      refine advance (f := fun s => f s - c * Real.log s)
        (d := fun s => d s - c / s) hb ?_ ?_
      · intro s hs
        have hlog := (Real.hasDerivAt_log (ha s hs.1).2.ne').const_mul c
        simpa only [div_eq_mul_inv] using (ha s hs.1).1.1.fun_sub hlog
      · exact fun s hs => sub_nonneg.mpr ((ha s hs.1).1.2 (hlow s hs.1).le)
    linarith [hlow b hb]
  obtain ⟨s,hs,hms⟩ := ex
  filter_upwards [eventually_ge_atTop s] with b hb
  have cc : ContinuousOn f (Icc s b) :=
    fun t ht => (ha t (hs.trans ht.1)).1.1.continuousAt.continuousWithinAt
  apply (le_max_right 1 m).trans
  refine stay (P := fun t => M ≤ f t) hms
    (cc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := M))) ?_
    b (right_mem_Icc.mpr hb)
  intro t ht hmt
  obtain ⟨⟨hd,hbound⟩,ht0⟩ := ha t (hs.trans ht.1)
  have h' := nonneg (hd.sub_const M) (sub_nonneg.mpr hmt)
    (fun he => (div_pos hc ht0).trans_le (hbound (sub_nonpos.mp he.le)))
  exact h'.mono fun _ hh => sub_nonneg.mp hh

end Divergence.Inward
