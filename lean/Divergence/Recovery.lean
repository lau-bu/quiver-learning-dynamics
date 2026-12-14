import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Recovery of the affine coefficients and the total unit strength
from the conserved quantity and the two loss-gap bounds. -/

open Filter Topology
noncomputable section
namespace Divergence.Recovery

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {α : Type*} {l : Filter α}

private theorem varying (β : U) (hβ : β ≠ 0) {I₀ K : ℝ} (hp : 0 < I₀)
    {u : α → U} {T I Δ : α → ℝ}
    (hI : Tendsto I l (𝓝 I₀)) (hΔ : Tendsto Δ l (𝓝 0))
    (hpT : ∀ᶠ a in l, 0 ≤ T a)
    (hu : ∀ᶠ a in l, |‖u a‖ ^ 2 - I a| ≤ K * Δ a)
    (hv : ∀ᶠ a in l, ‖T a • u a - β‖ ^ 2 ≤ K * Δ a) :
    Tendsto T l (𝓝 (‖β‖ / Real.sqrt I₀)) ∧
      Tendsto u l (𝓝 ((Real.sqrt I₀ / ‖β‖) • β)) := by
  have hz : Tendsto (fun a => K * Δ a) l (𝓝 0) := by
    simpa using hΔ.const_mul K
  have he : Tendsto (fun a => ‖u a‖ ^ 2 - I a) l (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hu) hz
  have hs : Tendsto (fun a => ‖u a‖) l (𝓝 (Real.sqrt I₀)) := by
    simpa only [sub_add_cancel, zero_add, Real.sqrt_sq (norm_nonneg _)] using (he.add hI).sqrt
  have hv' : Tendsto (fun a => T a • u a) l (𝓝 β) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz' := squeeze_zero' (Eventually.of_forall fun a => sq_nonneg ‖T a • u a - β‖) hv hz
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hz'.sqrt
  have hT : Tendsto T l (𝓝 (‖β‖ / Real.sqrt I₀)) := by
    have hs0 : 0 < Real.sqrt I₀ := Real.sqrt_pos.mpr hp
    refine (hv'.norm.div hs hs0.ne').congr' ?_
    filter_upwards [hpT, hs.eventually (lt_mem_nhds hs0)] with a ha hna
    change ‖T a • u a‖ / ‖u a‖ = T a
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_div_cancel_right₀ _ hna.ne']
  refine ⟨hT, ?_⟩
  have hpos := div_pos (norm_pos_iff.mpr hβ) (Real.sqrt_pos.mpr hp)
  rw [← inv_div]
  refine ((hT.inv₀ hpos.ne').smul hv').congr' ?_
  filter_upwards [hT.eventually (lt_mem_nhds hpos)] with a ha
  exact inv_smul_smul₀ ha.ne' (u a)

/-- The conserved value I fixes the individual limits of T and u. -/
theorem limits (β : U) (hβ : β ≠ 0) {I K : ℝ} (hI : 0 < I)
    {u : α → U} {T Δ : α → ℝ} (hΔ : Tendsto Δ l (𝓝 0))
    (hpT : ∀ᶠ a in l, 0 ≤ T a)
    (hu : ∀ᶠ a in l, |‖u a‖ ^ 2 - I| ≤ K * Δ a)
    (hv : ∀ᶠ a in l, ‖T a • u a - β‖ ^ 2 ≤ K * Δ a) :
    Tendsto T l (𝓝 (‖β‖ / Real.sqrt I)) ∧
      Tendsto u l (𝓝 ((Real.sqrt I / ‖β‖) • β)) :=
  varying β hβ hI tendsto_const_nhds hΔ hpT hu hv

/-- The same argument uniformly keeps the two variables strictly
inside prescribed bounds for sufficiently small initial loss gap. -/
theorem trap (β : U) (hβ : β ≠ 0) {d K : ℝ} (hd : 0 < d) (_hK : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : U) (T I Δ : ℝ), 0 ≤ T → 0 ≤ Δ → Δ ≤ δ →
      |I - ‖β‖ ^ 2| ≤ δ → |‖u‖ ^ 2 - I| ≤ K * Δ → ‖T • u - β‖ ^ 2 ≤ K * Δ →
      |T - 1| < d ∧ ‖u - β‖ < d := by
  by_contra! bad
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u T I Δ hT hΔ0 hΔ hI hu hv hbad using fun n => bad (ε n) (by unfold ε; positivity)
  have hlim : Tendsto I atTop (𝓝 (‖β‖ ^ 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hI) he
  have hB := norm_pos_iff.mpr hβ
  obtain ⟨ht, hw⟩ := varying β hβ (sq_pos_of_pos hB) hlim (squeeze_zero hΔ0 hΔ he)
    (Eventually.of_forall hT) (Eventually.of_forall hu) (Eventually.of_forall hv)
  rw [Real.sqrt_sq hB.le, div_self hB.ne'] at ht hw
  rw [one_smul] at hw
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.mp ht d hd).and
    (Metric.tendsto_nhds.mp hw d hd)).exists
  rw [Real.dist_eq] at hn
  rw [dist_eq_norm] at hn'
  exact (not_le.mpr hn') (hbad n hn)

end Divergence.Recovery
