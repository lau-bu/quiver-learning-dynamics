import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global existence and divergence of Euclidean gradient flow

This proves Theorem 1(i). For the displacement estimate apply the scalar
mean value theorem to the function
`r ↦ p² L(θ(r)) + 2 p ⟪d, θ(r)⟫`, where `p = t - s` and `d = θ(t) - θ(s)`.
Its derivative is bounded above by `‖d‖²`. The resulting estimate bounds
every trajectory on a prescribed finite time interval. Picard–Lindelöf
gives a uniform local existence time on the resulting closed ball.
For divergence, once the remaining energy drop is small, a return to
a fixed ball would force a point with arbitrarily small gradient on
a slightly larger ball.
-/

open Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.Flow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L : E → ℝ} {g : E → E} {θ : ℝ → E} {S : Set E} {s t : ℝ}

/-- Energy identity along a Euclidean gradient flow. -/
theorem energy_derivative (hL : HasGradientAt L (g (θ t)) (θ t))
    (hθ : HasDerivAt θ (-g (θ t)) t) :
    HasDerivAt (fun r => L (θ r)) (-(‖g (θ t)‖ ^ 2)) t := by
  simpa only [Function.comp_def, map_neg, InnerProductSpace.toDual_apply_apply,
    real_inner_self_eq_norm_sq] using hL.hasFDerivAt.comp_hasDerivAt t hθ

/-- On each solution interval, the squared displacement is bounded by the elapsed
time times the energy drop. This also controls solutions near finite endpoints. -/
theorem displacement_sq_le (hL : ∀ x, HasGradientAt L (g x) x) (hst : s ≤ t)
    (hθ : ∀ r ∈ Icc s t, HasDerivAt θ (-g (θ r)) r) :
    ‖θ t - θ s‖ ^ 2 ≤ (t - s) * (L (θ s) - L (θ t)) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  let p := t - s
  let d := θ t - θ s
  have hp : 0 < p := sub_pos.mpr hst
  let F := fun r => p ^ 2 * L (θ r) + (2 * p) * ⟪d, θ r⟫
  let D := fun r => p ^ 2 * (-(‖g (θ r)‖ ^ 2)) + (2 * p) * ⟪d, -g (θ r)⟫
  have hd : ∀ r ∈ Icc s t, HasDerivAt F (D r) r := by
    intro r hr
    have hi := (hasDerivAt_const r d).inner ℝ (hθ r hr)
    simp only [inner_zero_left, add_zero] at hi
    exact ((energy_derivative (hL _) (hθ r hr)).const_mul (p ^ 2)).add
      (hi.const_mul (2 * p))
  have hc : ContinuousOn F (Icc s t) :=
    fun r hr => (hd r hr).continuousAt.continuousWithinAt
  obtain ⟨c, _, h⟩ := exists_hasDerivAt_eq_slope F D hst hc
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  have hb : D c ≤ ‖d‖ ^ 2 := by
    have hinner := real_inner_le_norm d (-g (θ c))
    rw [norm_neg] at hinner
    dsimp only [D]
    linarith only [mul_le_mul_of_nonneg_left hinner hp.le,
      sq_nonneg (p * ‖g (θ c)‖ - ‖d‖)]
  rw [h] at hb
  have hbound : F t - F s ≤ ‖d‖ ^ 2 * p := (div_le_iff₀ hp).mp hb
  have hi : ⟪d, θ t⟫ - ⟪d, θ s⟫ = ‖d‖ ^ 2 := by
    rw [← inner_sub_right]
    exact real_inner_self_eq_norm_sq d
  change ‖d‖ ^ 2 ≤ p * (L (θ s) - L (θ t))
  apply le_of_mul_le_mul_left _ hp
  dsimp only [F] at hbound
  linarith only [hbound, congrArg (fun a : ℝ => p * a) hi]

/-- Divergence in Theorem 1(i), for any global trajectory in the indicated set.
Only continuity of the gradient is needed once the trajectory is given. -/
theorem norm_tendsto_atTop [ProperSpace E]
    (hL : ∀ x, HasGradientAt L (g x) x) (hg : Continuous g)
    (hS : IsClosed S) (hb : ∃ b, ∀ x ∈ S, b ≤ L x) (hn : ∀ x ∈ S, g x ≠ 0)
    (hθ : ∀ r, 0 ≤ r → HasDerivAt θ (-g (θ r)) r)
    (hs : ∀ r, 0 ≤ r → θ r ∈ S) :
    Tendsto (fun r => ‖θ r‖) atTop atTop := by
  obtain ⟨b, hb⟩ := hb
  have drop : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      ‖θ t - θ s‖ ^ 2 ≤ (t - s) * (L (θ s) - L (θ t)) :=
    fun h0 hst => displacement_sq_le hL hst (fun r hr => hθ r (h0.trans hr.1))
  have hmono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → L (θ t) ≤ L (θ s) := by
    intro s t h0 hst
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    have hp := (sq_nonneg _).trans (drop h0 hst.le)
    by_contra! hlt
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (sub_pos.mpr hst) (sub_neg.mpr hlt))
  refine tendsto_atTop.2 (fun R => ?_)
  let B := Metric.closedBall (0 : E) (max (R + 1) ‖θ 0‖) ∩ S
  have hB : IsCompact B := (isCompact_closedBall _ _).inter_right hS
  have hmem : θ 0 ∈ B := by
    refine ⟨?_, hs 0 le_rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right _ _
  obtain ⟨x, hx, hmin⟩ := hB.exists_isMinOn ⟨θ 0, hmem⟩ (hg.norm.pow 2).continuousOn
  let δ := min 1 (‖g x‖ ^ 2)
  have hδ : 0 < δ := lt_min zero_lt_one (pow_pos (norm_pos_iff.mpr (hn x hx.2)) _)
  let A := (fun r => L (θ r)) '' Ici (0 : ℝ)
  have hA : A.Nonempty := ⟨_, 0, self_mem_Ici, rfl⟩
  have hba : BddBelow A := by
    refine ⟨b, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hb _ (hs r hr)
  obtain ⟨_, ⟨T, hT, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt hA (lt_add_of_pos_right (sInf A) hδ)
  refine eventually_atTop.2 ⟨T, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans hT ht
  have hsmall : ∀ r, 0 ≤ r → L (θ t) - L (θ r) < δ := by
    intro r hr
    have hlow : sInf A ≤ L (θ r) := csInf_le hba ⟨r, hr, rfl⟩
    have hnear' : L (θ T) < sInf A + δ := hnear
    linarith only [hnear', hlow, hmono hT ht]
  by_contra! htR
  have he : ∀ r ∈ Icc t (t + 1),
      HasDerivAt (fun u => L (θ u)) (-(‖g (θ r)‖ ^ 2)) r :=
    fun r hr => energy_derivative (hL _) (hθ _ (ht0.trans hr.1))
  obtain ⟨c, hc, hmean⟩ := exists_hasDerivAt_eq_slope (fun u => L (θ u))
    (fun u => -(‖g (θ u)‖ ^ 2)) (lt_add_one t)
    (fun r hr => (he r hr).continuousAt.continuousWithinAt)
    (fun r hr => he r (Ioo_subset_Icc_self hr))
  have hc0 := ht0.trans hc.1.le
  have hdist : ‖θ c - θ t‖ ^ 2 < 1 := by
    apply lt_of_le_of_lt (drop ht0 hc.1.le)
    have hp : c - t ≤ 1 := by linarith only [hc.2]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (sub_nonneg.mpr (hmono ht0 hc.1.le)) hp)
      ((hsmall _ hc0).trans_le (min_le_left _ _))
  have hcmem : θ c ∈ B := by
    refine ⟨?_, hs c hc0⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_trans _ (le_max_left _ _)
    have : ‖θ c - θ t‖ < 1 := by nlinarith only [hdist]
    have htri := norm_add_le (θ c - θ t) (θ t)
    rw [sub_add_cancel] at htri
    linarith only [this, htR, htri]
  have hgrad : ‖g x‖ ^ 2 ≤ ‖g (θ c)‖ ^ 2 := hmin hcmem
  rw [add_sub_cancel_left, div_one] at hmean
  have hl := (hsmall (t+1) (ht0.trans (lt_add_one _).le)).trans_le (min_le_right _ _)
  linarith only [hgrad, hmean, hl]

private def Sol (v : E → E) (x : E) (t : ℝ) (α : ℝ → E) : Prop :=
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
private theorem Sol.unique {v : E → E} (hv : ContDiff ℝ 1 v)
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

/-- Forward invariance means that every finite solution segment starting
in the set stays there for all its nonnegative times. -/
def ForwardInvariant (S : Set E) (v : E → E) : Prop :=
  ∀ (α : ℝ → E) (T : ℝ), 0 ≤ T → α 0 ∈ S →
    (∀ r ∈ Icc 0 T, HasDerivAt α (v (α r)) r) → α T ∈ S

private theorem finite_horizon [ProperSpace E]
    (hL : ∀ x, HasGradientAt L (g x) x) (hv : ContDiff ℝ 1 (fun x => -g x))
    (hinv : ForwardInvariant S (fun x => -g x)) (hb : ∃ b, ∀ x ∈ S, b ≤ L x)
    {x : E} (hx : x ∈ S) {T : ℝ} (hT : 0 ≤ T) :
    ∃ α, Sol (fun x => -g x) x T α := by
  obtain ⟨b, hb⟩ := hb
  let B := T * (L x - b)
  let K := Metric.closedBall x (B + 1)
  have hB : 0 ≤ B := mul_nonneg hT (sub_nonneg.mpr (hb x hx))
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨a, ha, H⟩ := uniform_local hv hK
  have hxK : x ∈ K := Metric.mem_closedBall_self (by linarith)
  have havail (n : ℕ) : ∃ α, Sol (fun x => -g x) x (min (n * a) T) α := by
    induction n with
    | zero =>
      obtain ⟨α, hα⟩ := H x hxK
      exact ⟨α, hα.restrict (le_trans (min_le_left _ _) (by simpa using ha.le))⟩
    | succ n ih =>
      obtain ⟨α, hα⟩ := ih
      let s := min ((n : ℝ) * a) T
      have hs : 0 ≤ s := le_min (mul_nonneg (Nat.cast_nonneg _) ha.le) hT
      have hle : s ≤ T := min_le_right _ _
      have hm : α s ∈ S := hinv α s hs (hα.1.symm ▸ hx) hα.2
      have hd : ‖α s - x‖ ^ 2 ≤ s * (L x - L (α s)) := by
        simpa only [hα.1, sub_zero] using displacement_sq_le hL hs hα.2
      have hd' : ‖α s - x‖ ^ 2 ≤ B :=
        hd.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_left (hb _ hm) _) hs).trans
          (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (hb x hx))))
      have hmem : α s ∈ K := by
        change α s ∈ Metric.closedBall x (B + 1)
        rw [Metric.mem_closedBall, dist_eq_norm]
        nlinarith only [hd', sq_nonneg (‖α s - x‖ - 1)]
      obtain ⟨β, hβ⟩ := H (α s) hmem
      obtain ⟨γ, hγ⟩ := hα.append hs ha.le hβ
      refine ⟨γ, hγ.restrict ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← min_add_add_right]
      exact min_le_min le_rfl (le_add_of_nonneg_right ha.le)
  obtain ⟨n, hn⟩ := exists_nat_gt (T / a)
  have ht := (div_lt_iff₀ ha).mp hn
  simpa only [min_eq_right ht.le] using havail n

/-- Global existence and divergence in Theorem 1(i). Every finite solution segment
from the prescribed starting point agrees with the resulting global trajectory.
The proper-space hypothesis holds for finite-dimensional Euclidean spaces. -/
theorem global_divergence [ProperSpace E] (hL : ContDiff ℝ 2 L)
    (hS : IsClosed S) (hinv : ForwardInvariant S (fun x => -gradient L x))
    (hb : ∃ b, ∀ x ∈ S, b ≤ L x) (hn : ∀ x ∈ S, gradient L x ≠ 0)
    {x : E} (hx : x ∈ S) :
    ∃ θ : ℝ → E, θ 0 = x ∧
      (∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t) ∧
      (∀ t, 0 ≤ t → θ t ∈ S) ∧ Tendsto (fun t => ‖θ t‖) atTop atTop ∧
      ∀ (α : ℝ → E) (T : ℝ), α 0 = x →
        (∀ r ∈ Icc 0 T, HasDerivAt α (-gradient L (α r)) r) → EqOn θ α (Icc 0 T) := by
  have hd : ∀ y, HasGradientAt L (gradient L y) y :=
    fun y => (hL.differentiable (by decide) y).hasGradientAt
  have hg : ContDiff ℝ 1 (gradient L) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hL.fderiv_right (by decide))
  let v := fun y => -gradient L y
  have hv : ContDiff ℝ 1 v := hg.neg
  have hex (t : ℝ) : ∃ α, Sol v x (max t 0 + 1) α :=
    finite_horizon hd hv hinv hb hx (by linarith [le_max_right t 0])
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
  have hs : ∀ r, 0 ≤ r → θ r ∈ S :=
    fun r hr => hinv θ r hr (h0.symm ▸ hx) (fun z hz => hθ z hz.1)
  refine ⟨θ, h0, hθ, hs, norm_tendsto_atTop hd hg.continuous hS hb hn hθ hs, ?_⟩
  intro β T hβ hβ'
  exact Sol.unique hv (t := T) ⟨h0, fun r hr => hθ _ hr.1⟩ ⟨hβ, hβ'⟩


/-- The gradient flow of a differentiable function stays in every closed sublevel
set in which it starts. This statement holds on every finite solution interval. -/
theorem sublevel_forward_invariant (hL : Differentiable ℝ L) (a : ℝ) :
    ForwardInvariant {x | L x ≤ a} (fun x => -gradient L x) := by
  intro θ T hT hx hθ
  rcases hT.eq_or_lt with rfl | hT
  · exact hx
  have hdrop := displacement_sq_le (fun x => (hL x).hasGradientAt) hT.le hθ
  have hle : L (θ T) ≤ L (θ 0) := by
    by_contra! hlt
    exact (not_lt_of_ge ((sq_nonneg _).trans hdrop))
      (mul_neg_of_pos_of_neg (sub_pos.mpr hT) (sub_neg.mpr hlt))
  exact hle.trans hx

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- To put the infimum below the critical-value threshold, it suffices to
approach a lower loss along a sequence of finite parameters. In Corollary 10
the sequence approximates the optimal subspace inside the given chart. -/
theorem inf_lt_of_approximants (hb : BddBelow (range L)) {a b : ℝ}
    {X : ℕ → E} (hl : Tendsto (fun n => L (X n)) atTop (𝓝 a)) (hab : a < b) :
    sInf (range L) < b := by
  obtain ⟨n, hn⟩ := (hl.eventually (Iio_mem_nhds hab)).exists
  exact lt_of_le_of_lt (csInf_le hb (mem_range_self (f := L) (X n))) hn

/-- The sublevel criterion in Corollary 10. If the infimum lies below a lower
bound for all critical values, the strict sublevel is nonempty and open.
Every start in it gives a global solution, unique on each finite interval,
whose norm tends to infinity. -/
theorem sublevel_divergence [ProperSpace E] (hL : ContDiff ℝ 2 L)
    (hb : BddBelow (range L)) {b : ℝ} (hgap : sInf (range L) < b)
    (hcrit : ∀ x, gradient L x = 0 → b ≤ L x) :
    {x | L x < b}.Nonempty ∧ IsOpen {x | L x < b} ∧
      ∀ x, L x < b → ∃ θ : ℝ → E, θ 0 = x ∧
        (∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t) ∧
        (∀ t, 0 ≤ t → L (θ t) ≤ L x) ∧ Tendsto (fun t => ‖θ t‖) atTop atTop ∧
        ∀ (α : ℝ → E) (T : ℝ), α 0 = x →
          (∀ r ∈ Icc 0 T, HasDerivAt α (-gradient L (α r)) r) → EqOn θ α (Icc 0 T) := by
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (range_nonempty L) hgap
  refine ⟨⟨y, hy⟩, isOpen_lt hL.continuous continuous_const, fun x hx => ?_⟩
  have hclosed : IsClosed {z | L z ≤ L x} := isClosed_le hL.continuous continuous_const
  apply global_divergence hL hclosed
    (sublevel_forward_invariant (hL.differentiable (by decide)) (L x))
  · exact ⟨sInf (range L), fun z _ => csInf_le hb (mem_range_self z)⟩
  · intro z hz hzero
    exact (not_le_of_gt hx) ((hcrit z hzero).trans hz)
  · exact le_refl (L x)

end Divergence.Flow
