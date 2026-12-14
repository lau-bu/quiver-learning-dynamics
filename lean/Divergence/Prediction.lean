import Divergence.Flow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The prediction limit in Theorem 1(ii)

The energy identity controls the displacement on every tail. A scalar
mean value argument applied to the sum of the unit growth functional
and a multiple of the negative loss gives convergence of the loss along the full
trajectory, without needing an extraction of times.
-/

open Set Filter Topology
noncomputable section
namespace Divergence.Prediction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L : E → ℝ} {g : E → E} {θ : ℝ → E} {b : ℝ}

/-- A Euclidean gradient flow whose loss stays bounded below satisfies
‖θ(t)‖²/t → 0. No boundedness assumption on the weights is used. -/
theorem norm_sq_sublinear
    (hL : ∀ x, HasGradientAt L (g x) x)
    (hθ : ∀ t, 0 ≤ t → HasDerivAt θ (-g (θ t)) t)
    (hb : ∀ t, 0 ≤ t → b ≤ L (θ t)) :
    Tendsto (fun t => ‖θ t‖ ^ 2 / t) atTop (𝓝 0) := by
  let A := (fun t => L (θ t)) '' Ici (0 : ℝ)
  have hA : A.Nonempty := ⟨_, 0, self_mem_Ici, rfl⟩
  have hba : BddBelow A := by
    refine ⟨b, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hb _ ht
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨_, ⟨s, hs, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt hA
    (lt_add_of_pos_right (sInf A) (show 0 < ε / 4 by positivity))
  change L (θ s) < sInf A + ε/4 at hnear
  change 0 ≤ s at hs
  have hsmall := (tendsto_id (x := atTop)).const_div_atTop (‖θ s‖ ^ 2)
  filter_upwards [eventually_gt_atTop s,
    hsmall.eventually_lt_const (show 0 < ε/4 by positivity)] with t ht hconst
  have ht0 := hs.trans_lt ht
  have hconst' := (div_lt_iff₀ ht0).1 (show ‖θ s‖ ^ 2 / t < ε/4 from hconst)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ ht0]
  have hlow : sInf A ≤ L (θ t) := csInf_le hba ⟨t, ht0.le, rfl⟩
  have hdrop := Flow.displacement_sq_le hL ht.le
    (fun r hr => hθ r (hs.trans hr.1))
  have hd : ‖θ t - θ s‖ ^ 2 ≤ (t-s) * (ε/4) :=
    hdrop.trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 ht.le))
  have htri : ‖θ t‖ ≤ ‖θ t - θ s‖ + ‖θ s‖ := by
    simpa using norm_add_le (θ t - θ s) (θ s)
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) htri 2
  linarith only [hsquare, hd, sq_nonneg (‖θ t - θ s‖ - ‖θ s‖), hconst',mul_nonneg hs he.le]

/-- In the regression application P is half the sum of wⱼ²−zⱼ²,
q is the sum of wⱼ zⱼ² and b is the best affine loss. The last
hypothesis is the pointwise estimate from the regression expansion. -/
theorem prediction_limit {P Pd q : ℝ → ℝ} {c C : ℝ}
    (hL : ∀ x, HasGradientAt L (g x) x)
    (hθ : ∀ t, 0 ≤ t → HasDerivAt θ (-g (θ t)) t)
    (hc : 0 < c) (hC : 0 < C)
    (hP : ∀ t, 0 ≤ t → P t ≤ ‖θ t‖ ^ 2)
    (hPd : ∀ t, 0 ≤ t → HasDerivAt P (Pd t) t)
    (hgrowth : ∀ t, 0 ≤ t → c * q t ≤ Pd t)
    (hq : ∀ t, 0 ≤ t → 0 ≤ q t)
    (hgap : ∀ t, 0 ≤ t → c * q t ≤ L (θ t) - b)
    (hest : ∀ t, 0 ≤ t → (L (θ t) - b)^2 ≤ C * (q t + ‖g (θ t)‖^2)) :
    Tendsto (fun t => L (θ t)) atTop (𝓝 b) ∧ Tendsto q atTop (𝓝 0) := by
  have hb (t : ℝ) (ht : 0 ≤ t) : b ≤ L (θ t) :=
    sub_nonneg.1 ((mul_nonneg hc.le (hq t ht)).trans (hgap t ht))
  let F := fun t => P t / c - L (θ t)
  let D := fun t => Pd t / c + ‖g (θ t)‖^2
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (D t) t := by
    simpa only [sub_neg_eq_add] using ((hPd t ht).div_const c).fun_sub
      (Flow.energy_derivative (hL _) (hθ t ht))
  have hlim : Tendsto (fun t => C * (‖θ t‖ ^ 2 / t / c - (b + F 0) / t))
      atTop (𝓝 0) := by
    simpa using (((norm_sq_sublinear hL hθ hb).div_const c).sub
      ((tendsto_id (x := atTop)).const_div_atTop (b + F 0))).const_mul C
  have hbound (t : ℝ) (ht : 0 < t) :
      (L (θ t) - b)^2 ≤ C * (‖θ t‖ ^ 2 / t / c - (b + F 0) / t) := by
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope F D ht
      (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt)
      (fun r hr => hd r hr.1.le)
    have hdrop := Flow.displacement_sq_le hL hs.2.le
      (fun r hr => hθ r (hs.1.le.trans hr.1))
    have hmono : L (θ t) ≤ L (θ s) := by
      by_contra! hlt
      exact (not_lt_of_ge ((sq_nonneg _).trans hdrop))
        (mul_neg_of_pos_of_neg (sub_pos.mpr hs.2) (sub_neg.mpr hlt))
    refine (pow_le_pow_left₀ (sub_nonneg.2 (hb t ht.le)) (sub_le_sub_right hmono b) 2).trans ?_
    refine (hest s hs.1.le).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have hq' : q s ≤ Pd s / c :=
      (le_div_iff₀ hc).2 (by rw [mul_comm]; exact hgrowth s hs.1.le)
    refine (show q s + ‖g (θ s)‖ ^ 2 ≤ D s from add_le_add_left hq' _).trans ?_
    rw [hslope,sub_zero, div_right_comm (‖θ t‖ ^ 2), ← sub_div]
    exact div_le_div_of_nonneg_right (by
      change P t / c - L (θ t) - F 0 ≤ _
      linarith only [div_le_div_of_nonneg_right (hP t ht.le) hc.le,hb t ht.le]) ht.le
  have loss : Tendsto (fun t => L (θ t)) atTop (𝓝 b) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const
      (sq_pos_of_pos he)] with t ht hsmall
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 (hb t ht.le))]
    exact lt_of_pow_lt_pow_left₀ 2 he.le ((hbound t ht).trans_lt hsmall)
  refine ⟨loss, ?_⟩
  have hlim' : Tendsto (fun t => (L (θ t) - b) / c) atTop (𝓝 0) := by
    simpa using (loss.sub_const b).div_const c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' ?_ ?_
  · exact (eventually_ge_atTop 0).mono hq
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (le_div_iff₀ hc).2 (by rw [mul_comm]; exact hgap t ht)

/-- The loss gap controls prediction error relative to the fitted values. -/
theorem fitted_values {V : Type*} [NormedAddCommGroup V] {f : ℝ → V} {fit : V}
    {loss : ℝ → ℝ} (hl : Tendsto loss atTop (𝓝 b))
    (hgap : ∀ᶠ t in atTop, ‖f t - fit‖ ^ 2 / 2 ≤ loss t - b) :
    Tendsto f atTop (𝓝 fit) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hgap, hl.eventually_lt_const (lt_add_of_pos_right b
    (show 0 < ε ^ 2 / 2 by positivity))] with t hg ht
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 he.le (by linarith)

end Divergence.Prediction
