import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 8. Coordinate divergence on paths that stay in the region,
and error probabilities for testing the signed gradient. -/
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace Divergence.Drift

/-- Pathwise form of Proposition 7. Here M is the accumulated signed noise,
not the noise of an individual update. -/
theorem diverges_on_path (w η a M : ℕ → ℝ) (c l : ℝ)
    (hc : 0 < c) (hη : ∀ k, 0 < η k)
    (hsum : Tendsto (fun n => ∑ k ∈ Finset.range n, η k) atTop atTop)
    (hw : ∀ n, 0 ≤ w n) (ha : ∀ n, c / (1 + w n ^ 2) ≤ a n)
    (heq : ∀ n, w n = w 0 + (∑ k ∈ Finset.range n, η k * a k) + M n)
    (hM : Tendsto M atTop (𝓝 l)) : Tendsto w atTop atTop := by
  let D (n : ℕ) := ∑ k ∈ Finset.range n, η k * a k
  have hD : Monotone D := by
    apply monotone_nat_of_le_succ
    intro n
    have han : 0 < a n := lt_of_lt_of_le (by positivity) (ha n)
    unfold D
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (hη n).le han.le)
  have unbounded : ∀ B : ℝ, ∃ n, B < D n := by
    intro B
    by_contra! h
    obtain ⟨K, hK⟩ := hM.bddAbove_range
    let U := w 0 + B + K
    have upper (n : ℕ) : w n ≤ U := by
      have hmn : M n ≤ K := hK (Set.mem_range_self n)
      exact (heq n).le.trans (add_le_add (add_le_add le_rfl (h n)) hmn)
    let r := c / (1 + U ^ 2)
    have hr : 0 < r := by unfold r; positivity
    have lower (n : ℕ) : r ≤ a n := by
      apply le_trans _ (ha n)
      exact div_le_div_of_nonneg_left hc.le (by positivity)
        (add_le_add le_rfl (pow_le_pow_left₀ (hw n) (upper n) 2))
    obtain ⟨n, hn⟩ := (hsum.eventually (eventually_gt_atTop (B / r))).exists
    have big : B < (∑ k ∈ Finset.range n, η k) * r := (div_lt_iff₀ hr).mp hn
    rw [Finset.sum_mul] at big
    exact (not_lt_of_ge (h n)) (lt_of_lt_of_le big
      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (lower k) (hη k).le))
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨N, hN⟩ := unbounded (b - w 0 - (l - 1))
  filter_upwards [eventually_ge_atTop N, hM.eventually (Ioi_mem_nhds (show l - 1 < l by linarith))]
    with n hn hm
  have hd := hN.trans_le (hD hn)
  change l - 1 < M n at hm
  change b ≤ w n
  have e : w n = w 0 + D n + M n := heq n
  linarith

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Proposition 7 after constructing the stopped martingale. E is the
event of never leaving S. The uniform L¹ bound is an explicit input. -/
theorem ae_diverges_on_nonexit {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ} {R : ℝ≥0}
    (hm : Martingale M ℱ μ) (hb : ∀ n, eLpNorm (M n) 1 μ ≤ R)
    (E : Set Ω) (w a : Ω → ℕ → ℝ) (η : ℕ → ℝ) (c : ℝ)
    (hc : 0 < c) (hη : ∀ k, 0 < η k)
    (hsum : Tendsto (fun n => ∑ k ∈ Finset.range n, η k) atTop atTop)
    (hw : ∀ ω ∈ E, ∀ n, 0 ≤ w ω n)
    (ha : ∀ ω ∈ E, ∀ n, c / (1 + w ω n ^ 2) ≤ a ω n)
    (heq : ∀ ω ∈ E, ∀ n,
      w ω n = w ω 0 + (∑ k ∈ Finset.range n, η k * a ω k) + M n ω) :
    ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (w ω) atTop atTop := by
  filter_upwards [hm.submartingale.exists_ae_tendsto_of_bdd hb] with ω hω
  obtain ⟨l, hl⟩ := hω
  intro hE
  exact diverges_on_path _ _ _ _ c l hc hη hsum (hw ω hE) (ha ω hE) (heq ω hE) hl

/-- A fixed check in Proposition 8, in units of the sum of the centered
draws. Dividing both sides of the tested inequality by n gives the
confidence radius in the paper. -/
theorem one_check (X : ℕ → Ω → ℝ) (B α : ℝ) (n : ℕ)
    (hB : 0 < B) (hα : 0 < α) (hα1 : α ≤ 1) (hn : 0 < n)
    (hm : ∀ i < n, AEMeasurable (X i) μ)
    (hr : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-B) B)
    (hi : iIndepFun (fun i ω => X i ω - ∫ x, X i x ∂μ) μ) :
    μ.real {ω | (n : ℝ) * (B * Real.sqrt (2 * Real.log (1 / α) / n)) ≤
      ∑ i ∈ Finset.range n, (X i ω - ∫ x, X i x ∂μ)} ≤ α := by
  have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((le_div_iff₀ hα).2 (by simpa using hα1))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let r := (n : ℝ) * (B * Real.sqrt (2 * Real.log (1 / α) / n))
  have hsub := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hi (n := n)
    (c := (‖B - -B‖₊ / 2) ^ 2)
    (fun i hi' => hasSubgaussianMGF_of_mem_Icc (hm i hi') (hr i hi'))
    (show 0 ≤ r by unfold r; positivity)
  apply hsub.trans
  have he : ((↑((‖B - -B‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) = B ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < B - -B)]
    ring
  rw [he]
  have hex : -r ^ 2 / (2 * n * B ^ 2) = Real.log α := by
    unfold r
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (1 / α) / n),
      one_div, Real.log_inv]
    field_simp
  rw [hex, Real.exp_log hα]

omit [IsProbabilityMeasure μ] in
/-- The countable error budget. 'bad k' includes the event that check k
was actually performed. No independence between checks is required. -/
theorem simultaneous (bad : ℕ → Set Ω) (α : ℕ → ℝ≥0∞) (δ : ℝ≥0∞)
    (hk : ∀ k, μ (bad k) ≤ α k) (hδ : ∑' k, α k ≤ δ) :
    μ (⋃ k, bad k) ≤ δ :=
  (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hk).trans hδ)

open scoped ProbabilityTheory

/-- Mean-zero adapted increments with summable second moments yield an
L¹-bounded martingale of partial sums. The cross term has integral zero
by conditioning on the past. -/
theorem noise_martingale {ℱ : Filtration ℕ m} (D : ℕ → Ω → ℝ) (e : ℕ → ℝ)
    (had : ∀ n, StronglyMeasurable[ℱ (n+1)] (D n))
    (hlp : ∀ n, MemLp (D n) 2 μ)
    (hz : ∀ n, μ[D n | ℱ n] =ᵐ[μ] 0)
    (he : ∀ n, (∫ ω, (D n ω)^2 ∂μ) ≤ e n)
    (hen : ∀ n, 0 ≤ e n) (hs : Summable e) :
    let M := fun n => ∑ j ∈ Finset.range n, D j
    Martingale M ℱ μ ∧ ∃ R : ℝ≥0, ∀ n, eLpNorm (M n) 1 μ ≤ R := by
  intro M
  have hadd (n : ℕ) : M (n+1) = M n + D n := Finset.sum_range_succ _ _
  have hM : StronglyAdapted ℱ M := by
    intro n
    exact Finset.stronglyMeasurable_sum _ fun j hj =>
      (had j).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
  have h2 (n : ℕ) : MemLp (M n) 2 μ := by
    induction n with
    | zero => simp [M]
    | succ n ih => rw [hadd]; exact ih.add (hlp n)
  have hi (n : ℕ) := (h2 n).integrable (by norm_num)
  constructor
  · apply martingale_of_condExp_sub_eq_zero_nat hM hi
    intro n
    rw [hadd, add_sub_cancel_left]
    exact hz n
  have second (n : ℕ) : (∫ ω, (M n ω)^2 ∂μ) ≤ ∑ j ∈ Finset.range n, e j := by
    induction n with
    | zero => simp [M]
    | succ n ih =>
      have prod := (h2 n).integrable_mul (hlp n)
      have hzero : (∫ ω, (M n * D n) ω ∂μ) = 0 := by
        rw [← integral_condExp (ℱ.le n)]
        have hz' : μ[M n * D n | ℱ n] =ᵐ[μ] 0 := by
          filter_upwards [condExp_mul_of_stronglyMeasurable_left (hM n) prod
            ((hlp n).integrable (by norm_num)), hz n] with ω hmul hzero
          rw [hmul, Pi.mul_apply, hzero, Pi.zero_apply, mul_zero]
        rw [integral_congr_ae hz']
        simp
      have id : (fun ω => (M (n+1) ω)^2) =
          fun ω => ((M n ω)^2 + (D n ω)^2) + 2 * (M n * D n) ω := by
        funext ω
        simp only [hadd, Pi.add_apply, Pi.mul_apply]
        ring
      have hsq : Integrable (fun ω => (M n ω)^2 + (D n ω)^2) μ :=
        (h2 n).integrable_sq.add (hlp n).integrable_sq
      rw [id, integral_add hsq
        (prod.const_mul 2), integral_add (h2 n).integrable_sq (hlp n).integrable_sq,
        integral_const_mul, hzero, mul_zero, add_zero, Finset.sum_range_succ]
      exact add_le_add ih (he n)
  refine ⟨(1 + ∑' j, e j).toNNReal, fun n => ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
  have hb : (∫ ω, ‖M n ω‖ ∂μ) ≤ 1 + ∑' j, e j := by
    have hh := integral_mono (hi n).norm ((integrable_const (1 : ℝ)).add (h2 n).integrable_sq)
      (fun ω => show ‖M n ω‖ ≤ 1 + (M n ω)^2 by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (M n ω - 1), sq_nonneg (M n ω + 1)])
    rw [integral_add' (integrable_const _) (h2 n).integrable_sq] at hh
    have hle := (second n).trans (hs.sum_le_tsum _ (fun j _ => hen j))
    simp at hh
    exact hh.trans (add_le_add le_rfl hle)
  exact ENNReal.ofReal_le_ofReal hb

/-- Proposition 7 in signed coordinates. Z n is the signed noise at
step n+1, set to zero on and after exit. E is the nonexit event. The
coordinate recursion is needed only there. -/
theorem coordinate_sgd {ℱ : Filtration ℕ m} (E : Set Ω) (Z : ℕ → Ω → ℝ)
    (w a : Ω → ℕ → ℝ) (η : ℕ → ℝ) (c v : ℝ) (hc : 0 < c) (hv : 0 ≤ v)
    (hη : ∀ k, 0 < η k)
    (hsum : Tendsto (fun n => ∑ k ∈ Finset.range n, η k) atTop atTop)
    (hsq : Summable (fun k => η k ^ 2))
    (had : ∀ n, StronglyMeasurable[ℱ (n+1)] (Z n))
    (hlp : ∀ n, MemLp (Z n) 2 μ)
    (hz : ∀ n, μ[Z n | ℱ n] =ᵐ[μ] 0)
    (hv' : ∀ n, ∀ᵐ ω ∂μ, (μ[fun x => (Z n x)^2 | ℱ n]) ω ≤ v)
    (hw : ∀ ω ∈ E, ∀ n, 0 ≤ w ω n)
    (ha : ∀ ω ∈ E, ∀ n, c / (1 + w ω n ^ 2) ≤ a ω n)
    (hstep : ∀ ω ∈ E, ∀ n, w ω (n+1) = w ω n + η n * (a ω n + Z n ω)) :
    ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (w ω) atTop atTop := by
  let D (n : ℕ) := (fun _ : Ω => η n) * Z n
  have hD (n : ℕ) : MemLp (D n) 2 μ := (hlp n).const_mul _
  have hmean (n : ℕ) : μ[D n | ℱ n] =ᵐ[μ] 0 := by
    have hcst : StronglyMeasurable[ℱ n] (fun _ : Ω => η n) := stronglyMeasurable_const
    have hp := condExp_mul_of_stronglyMeasurable_left
      hcst ((hD n).integrable (by norm_num))
      ((hlp n).integrable (by norm_num))
    filter_upwards [hp, hz n] with ω he he'
    rw [he, Pi.mul_apply, he', Pi.zero_apply, mul_zero]
  have hvar (n : ℕ) : (∫ ω, (D n ω)^2 ∂μ) ≤ v * η n ^ 2 := by
    have he := integral_mono_ae integrable_condExp (integrable_const v) (hv' n)
    rw [integral_condExp (ℱ.le n)] at he
    simp only [D, Pi.mul_apply, mul_pow, integral_const_mul]
    rw [mul_comm v]
    exact mul_le_mul_of_nonneg_left (by simpa using he) (sq_nonneg _)
  obtain ⟨hm, R, hb⟩ := noise_martingale (ℱ := ℱ) D (fun n => v * η n ^ 2)
    (fun n => stronglyMeasurable_const.mul (had n)) hD hmean hvar
    (fun n => mul_nonneg hv (sq_nonneg _)) (hsq.mul_left v)
  refine ae_diverges_on_nonexit hm hb E w a η c hc hη hsum hw ha ?_
  intro ω hω n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hstep ω hω n, ih, Finset.sum_range_succ, Finset.sum_range_succ, Pi.add_apply]
    simp only [D, Pi.mul_apply]
    ring

/-- For independent draws with common mean d, bound the probability
that the reported lower bound exceeds d. Includes the case B = 0. -/
theorem lower_confidence (X : ℕ → Ω → ℝ) (d B α : ℝ) (n : ℕ)
    (hB : 0 ≤ B) (hα : 0 < α) (hα1 : α ≤ 1) (hn : 0 < n)
    (hm : ∀ i < n, AEMeasurable (X i) μ)
    (hr : ∀ i < n, ∀ ω, X i ω ∈ Set.Icc (-B) B)
    (hd : ∀ i < n, (∫ x, X i x ∂μ) = d)
    (hi : iIndepFun (fun i ω => X i ω - ∫ x, X i x ∂μ) μ) :
    μ.real {ω | d < (∑ i ∈ Finset.range n, X i ω) / n -
        B * Real.sqrt (2 * Real.log (1 / α) / n)} ≤ α := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rcases hB.eq_or_lt with he | hp
  · subst B
    have h0 (i : ℕ) (h : i < n) : X i = fun _ => 0 := by
      funext ω
      exact le_antisymm (hr i h ω).2 (by simpa using (hr i h ω).1)
    have hd0 := hd 0 hn
    rw [h0 0 hn, integral_zero] at hd0
    have hs (ω : Ω) : (∑ i ∈ Finset.range n, X i ω) = 0 :=
      Finset.sum_eq_zero fun i h => congrFun (h0 i (Finset.mem_range.mp h)) ω
    simp [hs, ← hd0, hα.le]
  refine (measureReal_mono ?_).trans (one_check X B α n hp hα hα1 hn hm
    (fun i h => Eventually.of_forall (hr i h)) hi)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hs : (∑ i ∈ Finset.range n, ∫ x, X i x ∂μ) = n * d := by
    rw [Finset.sum_congr rfl (fun i h => hd i (Finset.mem_range.mp h))]
    simp
  rw [Finset.sum_sub_distrib, hs]
  have h := (lt_div_iff₀ hn').mp (lt_sub_iff_add_lt.mp hω)
  linarith

/-- Error control for an adaptive sequence. The input hLaw represents the
conditional law of each check by the probability space of its fresh draws.
The first alternative permits a skipped check. The tower identity relates
the conditional risk to the probability on the original history space. -/
theorem adaptive_confidence {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') [IsProbabilityMeasure ν] (bad : ℕ → Set Ω)
    (risk : ℕ → Ω → ℝ) (α : ℕ → ℝ) (δ : ℝ≥0∞)
    (hα : ∀ k, 0 < α k) (h1 : ∀ k, α k ≤ 1)
    (hδ : (∑' k, ENNReal.ofReal (α k)) ≤ δ)
    (hint : ∀ k, Integrable (risk k) μ)
    (htower : ∀ k, μ.real (bad k) = ∫ ω, risk k ω ∂μ)
    (hLaw : ∀ k, ∀ᵐ ω ∂μ, risk k ω = 0 ∨
      ∃ (X : ℕ → Ω' → ℝ) (d B : ℝ) (n : ℕ), 0 ≤ B ∧ 0 < n ∧
        (∀ i < n, AEMeasurable (X i) ν) ∧
        (∀ i < n, ∀ u, X i u ∈ Set.Icc (-B) B) ∧
        (∀ i < n, (∫ u, X i u ∂ν) = d) ∧
        iIndepFun (fun i u => X i u - ∫ y, X i y ∂ν) ν ∧
        risk k ω = ν.real {u | d < (∑ i ∈ Finset.range n, X i u) / n -
          B * Real.sqrt (2 * Real.log (1 / α k) / n)}) :
    μ (⋃ k, bad k) ≤ δ := by
  refine simultaneous bad _ δ ?_ hδ
  intro k
  have hle : ∀ᵐ ω ∂μ, risk k ω ≤ α k := by
    filter_upwards [hLaw k] with ω h
    rcases h with h | ⟨X,d,B,n,hB,hn,hm,hr,hd,hi,h⟩
    · exact h.le.trans (hα k).le
    · rw [h]
      exact lower_confidence X d B (α k) n hB (hα k) (h1 k) hn hm hr hd hi
  have hbound : μ.real (bad k) ≤ α k := by
    rw [htower k]
    simpa using integral_mono_ae (hint k) (integrable_const (α k)) hle
  simpa [Measure.real, measure_ne_top] using ENNReal.ofReal_le_ofReal hbound

end Divergence.Drift
