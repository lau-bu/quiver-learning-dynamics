import Divergence.Flow

/-! Global continuation for autonomous vector fields. The local existence
and joining arguments of Divergence.Flow are adapted to arbitrary real Banach
spaces. A finite segment can continue whenever, on each bounded time
interval, all possible endpoints lie in a compact set up to translations
preserving the field. This covers both bounded motion and periodic lifts. -/

open Set Filter Topology
noncomputable section
namespace Divergence.GlobalODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {θ : ℝ → E} {s t : ℝ} {x : E} {v : E → E}

/-- A solution segment with ordinary derivatives at both endpoints. -/
def Sol (v : E → E) (x : E) (t : ℝ) (α : ℝ → E) : Prop :=
  α 0 = x ∧ ∀ r ∈ Icc 0 t, HasDerivAt α (v (α r)) r

omit [CompleteSpace E] in
private theorem Sol.restrict {v : E → E} {x : E} (h : Sol v x t θ) (hle : s ≤ t) :
    Sol v x s θ :=
  ⟨h.1, fun r hr => h.2 r ⟨hr.1, hr.2.trans hle⟩⟩

private theorem uniform_local {v : E → E} (hv : ContDiff ℝ 1 v) {K : Set E} (hK : IsCompact K) :
    ∃ a > (0 : ℝ), ∀ x ∈ K, ∃ α, Sol v x a α := by
  apply hK.induction_on (p := fun U => ∃ a > (0 : ℝ), ∀ x ∈ U, ∃ α, Sol v x a α)
  · exact ⟨1, zero_lt_one, fun _ h => False.elim h⟩
  · rintro _ _ h ⟨a, ha, ha'⟩
    exact ⟨a, ha, fun x hx => ha' x (h hx)⟩
  · rintro _ _ ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨min a b, lt_min ha hb, fun x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨α, hα⟩ := ha' x hx
      exact ⟨α, hα.restrict (min_le_left _ _)⟩
    · obtain ⟨α, hα⟩ := hb' x hx
      exact ⟨α, hα.restrict (min_le_right _ _)⟩
  · intro x _
    obtain ⟨r, hr, a, ha, H⟩ :=
      (hv.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨Metric.closedBall x r, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ hr),
      a / 2, half_pos ha, fun y hy => ?_⟩
    obtain ⟨α, he, hd⟩ := H y hy
    exact ⟨α, he, fun z hz => hd z ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩

omit [CompleteSpace E] in
private theorem Sol.append {v : E → E} {x : E} {α : ℝ → E}
    (h : Sol v x s θ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hα : Sol v (θ s) t α) :
    ∃ β, Sol v x (s + t) β := by
  let f := fun r => α (r - s)
  have hfs : f s = θ s := by simpa [f] using hα.1
  have hf (r) (hr : r ∈ Icc s (s + t)) : HasDerivAt f (v (f r)) r :=
    HasDerivAt.comp_sub_const r s (hα.2 _ ⟨sub_nonneg.mpr hr.1, by linarith [hr.2]⟩)
  let β := fun r => if r ≤ s then θ r else f r
  have hl : ∀ r ∈ Iic s, β r = θ r := fun _ hr => if_pos hr
  have hr : ∀ r ∈ Ici s, β r = f r := by
    intro r hr
    rcases (show s ≤ r from hr).eq_or_lt with rfl | hsr
    · exact (hl _ self_mem_Iic).trans hfs.symm
    · exact if_neg (not_le.mpr hsr)
  refine ⟨β, (hl 0 hs).trans h.1, fun r hrt => ?_⟩
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · rw [hl r hlt.le]
    exact (h.2 r ⟨hrt.1, hlt.le⟩).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iic_mem_nhds hlt) hl)
  · have hleft : HasDerivWithinAt β (v (β r)) (Iic r) r := by
      rw [hl r self_mem_Iic]
      exact (h.2 r ⟨hs, le_rfl⟩).hasDerivWithinAt.congr hl (hl r self_mem_Iic)
    have hright : HasDerivWithinAt β (v (β r)) (Ici r) r := by
      rw [hr r self_mem_Ici]
      exact (hf r ⟨le_rfl, le_add_of_nonneg_right ht⟩).hasDerivWithinAt.congr hr (hr r self_mem_Ici)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rw [hr r hgt.le]
    exact (hf r ⟨hgt.le, hrt.2⟩).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ici_mem_nhds hgt) hr)

omit [CompleteSpace E] in
theorem Sol.unique {v : E → E} (hv : ContDiff ℝ 1 v)
    {x : E} {α : ℝ → E} (h : Sol v x t θ) (hα : Sol v x t α) :
    EqOn θ α (Icc 0 t) := by
  have hc : ContinuousOn θ (Icc 0 t) := fun r hr => (h.2 r hr).continuousAt.continuousWithinAt
  have hc' : ContinuousOn α (Icc 0 t) := fun r hr => (hα.2 r hr).continuousAt.continuousWithinAt
  let K := (θ '' Icc 0 t) ∪ (α '' Icc 0 t)
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn hc')
  obtain ⟨k, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    hv.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => v) (s := fun _ => K)
    (fun _ _ => hLip) hc
    (fun r hr => (h.2 r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr => Or.inl ⟨r, Ico_subset_Icc_self hr, rfl⟩) hc'
    (fun r hr => (hα.2 r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr => Or.inr ⟨r, Ico_subset_Icc_self hr, rfl⟩) (h.1.trans hα.1.symm)


/-- A compact set K represents the possible endpoints if each can be
translated into K by a period of the vector field. -/
def Covered (v : E → E) (K : Set E) (x : E) : Prop :=
  ∃ p, x - p ∈ K ∧ ∀ y, v (y + p) = v y

/-- The uniform local existence time on K works for all its translates
by periods, irrespective of how the translate is chosen. -/
theorem local_time (hv : ContDiff ℝ 1 v) {K : Set E} (hk : IsCompact K) :
    ∃ a > (0 : ℝ), ∀ u, Covered v K u → ∃ θ, Sol v u a θ := by
  obtain ⟨a,ha,h⟩ := uniform_local hv hk
  refine ⟨a,ha,?_⟩
  rintro u ⟨p,hp,per⟩
  obtain ⟨θ,hθ,dθ⟩ := h _ hp
  refine ⟨fun t => θ t + p,by simp only [hθ,sub_add_cancel],?_⟩
  intro t ht
  rw [per]
  exact (dθ t ht).add_const p

/-- The endpoint bound may depend on the finite horizon T. -/
def BoundedModulo (v : E → E) (x : E) : Prop :=
  ∀ T ≥ (0:ℝ), ∃ K : Set E, IsCompact K ∧
    ∀ s ∈ Icc 0 T, ∀ θ, Sol v x s θ → Covered v K (θ s)

theorem finite (hv : ContDiff ℝ 1 v) (bound : BoundedModulo v x)
    (ht : 0 ≤ t) : ∃ θ, Sol v x t θ := by
  obtain ⟨K,hK,b⟩ := bound t ht
  obtain ⟨a,ha,step⟩ := local_time hv hK
  have start : ∃ θ, Sol v x 0 θ := by
    obtain ⟨δ,hδ,h'⟩ := uniform_local hv (isCompact_singleton (x := x))
    obtain ⟨γ,hγ⟩ := h' x (mem_singleton _)
    exact ⟨γ,hγ.restrict hδ.le⟩
  have reach (n : ℕ) : ∃ θ, Sol v x (min (n*a) t) θ := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul,min_eq_left ht] using start
    | succ n ih =>
      obtain ⟨θ,hθ⟩ := ih
      have hs : min (n*a) t ∈ Icc (0:ℝ) t :=
        ⟨le_min (mul_nonneg (Nat.cast_nonneg n) ha.le) ht,min_le_right _ _⟩
      obtain ⟨γ,hγ⟩ := step _ (b _ hs θ hθ)
      obtain ⟨α,hα⟩ := hθ.append hs.1 ha.le hγ
      refine ⟨α,hα.restrict ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,← min_add_add_right]
      exact min_le_min le_rfl (le_add_of_nonneg_right ha.le)
  obtain ⟨n,hn⟩ := exists_nat_gt (t/a)
  simpa only [min_eq_right ((div_lt_iff₀ ha).mp hn).le] using reach n

/-- The forward solution is defined for all nonnegative times and agrees
with every other solution from x on each common closed time interval. -/
theorem forward (hv : ContDiff ℝ 1 v) (bound : BoundedModulo v x) :
    ∃ θ : ℝ → E, θ 0 = x ∧ (∀ t ≥ (0:ℝ), HasDerivAt θ (v (θ t)) t) ∧
      ∀ (α : ℝ → E) (T : ℝ), Sol v x T α → EqOn θ α (Icc 0 T) := by
  have hex (t : ℝ) : ∃ α, Sol v x (max t 0 + 1) α :=
    finite hv bound (by linarith [le_max_right t 0])
  choose α hα using hex
  let θ := fun r => α (max r 0) r
  have h0 : θ 0 = x := (hα _).1
  have hEq (r : ℝ) (hr : 0 ≤ r) : θ =ᶠ[𝓝 r] α r := by
    have hm : ∀ᶠ z in 𝓝 r, r = 0 ∨ 0 ≤ z := by
      rcases hr.eq_or_lt with he | hp
      · exact Filter.Eventually.of_forall (fun _ => Or.inl he.symm)
      · exact Filter.eventually_of_mem (Ici_mem_nhds hp) (fun z hz => Or.inr hz)
    filter_upwards [Iio_mem_nhds (lt_add_one r), hm] with z hz hm
    by_cases h : 0 ≤ z
    · have hzz : z ≤ max (max z 0) 0 + 1 := by
        linarith [le_max_left z 0, le_max_left (max z 0) 0]
      have hzr : z ≤ max r 0 + 1 := by
        linarith [le_max_left r 0, show z < r + 1 from hz]
      exact Sol.unique hv ((hα (max z 0)).restrict hzz) ((hα r).restrict hzr) (show z ∈ Icc (0 : ℝ) z from ⟨h, le_rfl⟩)
    · have hr0 := hm.resolve_right h
      simp only [θ, max_eq_right (not_le.mp h).le, hr0]
  have hθ : ∀ r, 0 ≤ r → HasDerivAt θ (v (θ r)) r := by
    intro r hr
    rw [(hEq r hr).eq_of_nhds]
    exact ((hα r).2 _ ⟨hr, by linarith [le_max_left r 0]⟩).congr_of_eventuallyEq (hEq r hr)
  exact ⟨θ,h0,hθ,fun _ T other =>
    Sol.unique hv (t := T) ⟨h0,fun r hr => hθ r hr.1⟩ other⟩

end Divergence.GlobalODE
