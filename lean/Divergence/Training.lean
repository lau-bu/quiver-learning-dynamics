import Divergence.SGD
import Mathlib.Tactic.FieldSimp

/-! Theorem 2 in measurable orthonormal coordinates. Only the norm of the
gradient has to be continuous across changes of coordinates. -/

noncomputable section
namespace Divergence.Training
open Filter Topology Finset MeasureTheory
open scoped RealInnerProductSpace ProbabilityTheory

variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- A continuous nonnegative function on a compact space vanishes along
a path with steps bounded by Kη if its squared values have finite η-weighted
sum. A small cone below g at each putative limit point replaces a Lipschitz
hypothesis on g. -/
theorem continuous_gradient (g : M → ℝ) (x : ℕ → M) (η : ℕ → ℝ) (K : ℝ)
    (hg : Continuous g) (hp : ∀ y, 0 ≤ g y)
    (hη : ∀ n, 0 ≤ η n) (hK : 0 ≤ K)
    (hdiv : Tendsto (fun n => ∑ k ∈ range n, η k) atTop atTop)
    (hfin : Summable (fun n => η n * g (x n) ^ 2))
    (jump : ∀ n, dist (x (n+1)) (x n) ≤ K * η n) :
    Tendsto (fun n => g (x n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra h
  have freq : ∃ᶠ n in atTop, x n ∈ {y | ε ≤ dist (g y) 0} := by
    simpa only [Filter.Frequently, Set.mem_ofPred_eq, not_le] using h
  obtain ⟨a, ha, φ, hφ, hx⟩ :=
    (isClosed_le continuous_const (hg.dist (continuous_const (y := (0 : ℝ))))).isCompact.tendsto_subseq' freq
  change ε ≤ dist (g a) 0 at ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp a)] at ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt.preimage_mem_nhds (lt_mem_nhds (show ε / 2 < g a by linarith)))
  let c := ε / 2 / r
  have hc : 0 < c := by unfold c; positivity
  have cr : c * r = ε / 2 := div_mul_cancel₀ _ hr.ne'
  let f : M → ℝ := fun y => max 0 (ε / 2 - c * dist y a)
  have hf : Continuous f := continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))
  have hlo (y) : 0 ≤ f y := le_max_left _ _
  have hle (y) : f y ≤ g y := by
    refine max_le (hp y) ?_
    by_cases hy : dist y a < r
    · have : ε / 2 < g y := hball (Metric.mem_ball.mpr hy)
      linarith [mul_nonneg hc.le (dist_nonneg (x := y) (y := a))]
    · linarith [hp y, mul_le_mul_of_nonneg_left (not_lt.mp hy) hc.le]
  have lim : Tendsto (fun n => f (x n)) atTop (𝓝 0) := by
    refine SGD.gradient_tends_to_zero η _ (c * K) hη (fun _ => hlo _) (by positivity) hdiv
      (Summable.of_nonneg_of_le (fun n => mul_nonneg (hη n) (sq_nonneg _))
        (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlo _) (hle _) 2) (hη n)) hfin) ?_
    intro n
    rw [sub_le_iff_le_add]
    have hl : ε / 2 - c * dist (x (n+1)) a ≤ f (x (n+1)) := le_max_right _ _
    refine max_le (by linarith [hlo (x (n+1)), mul_nonneg (mul_nonneg hc.le hK) (hη n)]) ?_
    linarith [mul_le_mul_of_nonneg_left (jump n) hc.le,
      mul_le_mul_of_nonneg_left (dist_triangle (x (n+1)) (x n) a) hc.le]
  have ha0 : f a = 0 := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hx)
    (lim.comp hφ.tendsto_atTop)
  have : ε / 2 - c * dist a a ≤ f a := le_max_right _ _
  rw [dist_self, mul_zero] at this
  linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Simultaneous almost sure conclusions. We write the critical set in
terms of a zero gradient, independent of the chosen orthonormal coordinates. -/
def Limits (μ : Measure Ω) (x : ℕ → Ω → M) (F : M → ℝ) (p : M → E) : Prop :=
  ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n => F (x n ω)) atTop (𝓝 l)) ∧
    Tendsto (fun n => ‖p (x n ω)‖) atTop (𝓝 0) ∧
    Tendsto (fun n => Metric.infDist (x n ω) {y | p y = 0}) atTop (𝓝 0) ∧
    ({y | p y = 0}.Finite → ∃ a, p a = 0 ∧ Tendsto (fun n => x n ω) atTop (𝓝 a))

/-- The weighted estimate with the minimum attained at a. -/
def Estimate (μ : Measure Ω) (x : ℕ → Ω → M) (F : M → ℝ) (p : M → E)
    (η : ℕ → ℝ) (L B : ℝ) : Prop :=
  ∃ a : M, (∀ y, F a ≤ F y) ∧ ∀ T : ℕ,
    (∑ k ∈ range T, η k * ∫ ω, ‖p (x k ω)‖ ^ 2 ∂μ) / (∑ k ∈ range T, η k) ≤
    ((∫ ω, F (x 0 ω) ∂μ) - F a + (L * B ^ 2 / 2) * ∑ k ∈ range T, η k ^ 2) /
      (∑ k ∈ range T, η k)

variable [MeasurableSpace M] [BorelSpace M]

private theorem integrable_compact {x : Ω → M} {f : M → ℝ}
    (hx : Measurable x) (hf : Continuous f) : Integrable (fun ω => f (x ω)) μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.stronglyMeasurable.comp_measurable hx).aestronglyMeasurable
    C (Eventually.of_forall fun _ => hC _ (Set.mem_univ _))


/-- From a pathwise Taylor estimate and a step bound to both conclusions.
The noise is a bounded vector, conditionally unbiased in an orthonormal
frame chosen at the current iterate. We derive all scalar integrability,
adaptedness, and conditional descent assertions here. -/
theorem from_steps [Nonempty M] (F : M → ℝ) (p : M → E)
    (hF : Continuous F) (hp : StronglyMeasurable p) (hg : Continuous fun y => ‖p y‖)
    (x : ℕ → Ω → M) (G : ℕ → Ω → E) (η : ℕ → ℝ) (L K B : ℝ)
    (hx : ∀ n, Measurable[ℱ n] (x n)) (hG : ∀ n, StronglyMeasurable[ℱ (n+1)] (G n))
    (hu : ∀ n, μ[G n | ℱ n] =ᵐ[μ] fun ω => p (x n ω))
    (hB : 0 < B) (hb : ∀ n, ∀ᵐ ω ∂μ, ‖G n ω‖ ≤ B)
    (hη : ∀ n, 0 < η n)
    (hdiv : Tendsto (fun n => ∑ k ∈ range n, η k) atTop atTop)
    (hs : Summable (fun n => η n ^ 2))
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ht : ∀ n, ∀ᵐ ω ∂μ, F (x (n+1) ω) ≤ F (x n ω) -
      η n * ⟪p (x n ω), G n ω⟫ + (L * B ^ 2 / 2) * η n ^ 2)
    (hj : ∀ n, ∀ᵐ ω ∂μ, dist (x (n+1) ω) (x n ω) ≤ K * η n) :
    Limits μ x F p ∧ Estimate μ x F p η L B := by
  let c := L * B ^ 2 / 2
  let g := fun y => ‖p y‖
  let V := fun n ω => g (x n ω) ^ 2
  let D := fun n ω => ⟪p (x n ω), G n ω⟫
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  have hm (y : M) : F a ≤ F y := ha (Set.mem_univ y)
  have mx (n) : Measurable (x n) := (hx n).mono (ℱ.le n) le_rfl
  have af : StronglyAdapted ℱ (fun n ω => F (x n ω)) :=
    fun n => hF.stronglyMeasurable.comp_measurable (hx n)
  have ap : StronglyAdapted ℱ (fun n ω => p (x n ω)) :=
    fun n => hp.comp_measurable (hx n)
  have av : StronglyAdapted ℱ V := fun n => (ap n).norm.pow 2
  have iF (n) : Integrable (fun ω => F (x n ω)) μ := integrable_compact (mx n) hF
  have iV (n) : Integrable (V n) μ := integrable_compact (mx n) (hg.pow 2)
  have mg (n) : StronglyMeasurable (G n) := (hG n).mono (ℱ.le _)
  have iG (n) : Integrable (G n) μ :=
    Integrable.of_bound (mg n).aestronglyMeasurable B (hb n)
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have iD (n) : Integrable (D n) μ := by
    refine Integrable.of_bound (((ap n).mono (ℱ.le n)).inner (mg n)).aestronglyMeasurable
      (A * B) ?_
    filter_upwards [hb n] with ω hw
    have ha' : ‖p (x n ω)‖ ≤ A := by simpa using hA (x n ω) (Set.mem_univ _)
    exact (norm_inner_le_norm ..).trans (mul_le_mul ha' hw (norm_nonneg _) ((norm_nonneg _).trans ha'))
  have unb := SGD.unbiased_inner_product _ _ ap iG iD hu
  have step := SGD.conditional_descent_of_taylor _ D V η c af iF iD unb ht
  refine ⟨?_,a,hm,SGD.expected_finite_time_bound _ V η c (F a) iF iV hη
    (fun _ _ => hm _) step⟩
  have seq := SGD.conditional_descent _ (fun n ω => η n * V n ω)
    (fun n => c * η n ^ 2) (F a) af
    (fun n => stronglyMeasurable_const.mul (av n)) iF (fun n => (iV n).const_mul _)
    (fun _ _ => hm _) (fun n _ => mul_nonneg (hη n).le (sq_nonneg _))
    (fun n => mul_nonneg (by unfold c; positivity) (sq_nonneg _)) (hs.mul_left c) step
  have e0 : Tendsto η atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds (sq_pos_of_pos he))] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hη n)]
    exact lt_of_not_ge fun hge => (not_le.mpr hn) (pow_le_pow_left₀ he.le hge 2)
  filter_upwards [seq, ae_all_iff.mpr hj] with ω hω hjump
  have hv := continuous_gradient g (fun n => x n ω) η K hg (fun _ => norm_nonneg _)
    (fun n => (hη n).le) hK hdiv hω.2 hjump
  have dz := SGD.distance_to_zeros (x := fun n => x n ω) hg hv
  have hd : Tendsto (fun n => dist (x (n+1) ω) (x n ω)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using e0.const_mul K : Tendsto (fun n => K * η n) atTop (𝓝 0))
      (fun _ => dist_nonneg) hjump
  have one := SGD.converges_to_one_zero (x := fun n => x n ω) hg hv hd
  exact ⟨hω.1,hv,by simpa only [norm_eq_zero] using dz,by simpa only [norm_eq_zero] using one⟩

end Divergence.Training
