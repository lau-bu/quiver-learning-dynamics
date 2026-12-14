module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Stochastic descent on compact spaces

Given the scalar Taylor inequality, conditional unbiasedness and the
step estimates of Theorem 2, we prove conditional descent and its
consequences for the loss, the gradient norm and the iterates.
-/

@[expose] public section

open Filter Topology Finset

noncomputable section
namespace Divergence.SGD

/-- Summed expected one-step descent, in the notation of Theorem 2.
Here u n is expected loss, v n the expected squared gradient norm and
c the coefficient of the quadratic error. -/
theorem finite_time_bound (η u v : ℕ → ℝ) (c m : ℝ)
    (hη : ∀ k, 0 < η k) (hmin : ∀ n, m ≤ u n)
    (step : ∀ n, u (n+1) ≤ u n - η n * v n + c * η n ^ 2)
    (N : ℕ) :
    (∑ k ∈ range N, η k * v k) / (∑ k ∈ range N, η k) ≤
    (u 0 - m + c * ∑ k ∈ range N, η k ^ 2) / (∑ k ∈ range N, η k) := by
  have H (n : ℕ) : (∑ k ∈ range n, η k * v k) + u n ≤
      u 0 + c * ∑ k ∈ range n, η k ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, mul_add]
      linarith [step n]
  exact div_le_div_of_nonneg_right (by linarith [H N, hmin N])
    (sum_nonneg fun k _ => (hη k).le)

/-- A discrete version of the argument that a gradient of finite weighted
energy tends to zero. Only downward jumps need control. The proof tracks
the cube of the gradient norm plus accumulated weighted energy. -/
theorem gradient_tends_to_zero (η h : ℕ → ℝ) (K : ℝ)
    (hη : ∀ k, 0 ≤ η k) (hh : ∀ k, 0 ≤ h k) (hK : 0 ≤ K)
    (hdiv : Tendsto (fun n => ∑ k ∈ range n, η k) atTop atTop)
    (hfin : Summable (fun k => η k * h k ^ 2))
    (hdrop : ∀ k, h k - h (k+1) ≤ K * η k) :
    Tendsto h atTop (𝓝 0) := by
  let E (n : ℕ) := ∑ k ∈ range n, η k * h k ^ 2
  let S := ∑' k, η k * h k ^ 2
  have e_le (n : ℕ) : E n ≤ S :=
    hfin.sum_le_tsum _ fun k _ => mul_nonneg (hη k) (sq_nonneg _)
  have e_lim : Tendsto E atTop (𝓝 S) := hfin.hasSum.tendsto_sum_nat
  have e_succ (n : ℕ) : E (n+1) = E n + η n * h n ^ 2 := sum_range_succ _ _
  have mono : Monotone (fun n => h n ^ 3 + 3 * K * E n) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [e_succ]
    have hpos : 0 ≤ 2 * h n + h (n+1) := by linarith [hh n, hh (n+1)]
    linarith only [mul_nonneg (sq_nonneg (h n - h (n+1))) hpos,
      mul_le_mul_of_nonneg_right (hdrop n) (sq_nonneg (h n))]
  have small (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ m ≥ n, h m < δ := by
    by_contra! hlarge
    have lower (m : ℕ) (hm : n ≤ m) :
        ((∑ k ∈ range m, η k) - (∑ k ∈ range n, η k)) * δ ^ 2 ≤ E m := by
      induction m, hm using Nat.le_induction with
      | base =>
        rw [sub_self, zero_mul]
        exact sum_nonneg fun k _ => mul_nonneg (hη k) (sq_nonneg _)
      | succ i hi ih =>
        rw [e_succ, sum_range_succ]
        linarith only [ih, mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hδ.le (hlarge i hi) 2) (hη i)]
    obtain ⟨m, hm, hsum⟩ := ((eventually_ge_atTop n).and
      (hdiv.eventually (eventually_gt_atTop (S / δ ^ 2 + ∑ k ∈ range n, η k)))).exists
    have bad := (div_lt_iff₀ (pow_pos hδ 2)).mp (lt_sub_iff_add_lt.mpr hsum)
    exact (not_lt.mpr ((lower m hm).trans (e_le m))) bad
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := pow_pos hε 3
  have tail : ∀ᶠ n in atTop, 3 * K * S - ε ^ 3 / 2 < 3 * K * E n :=
    (e_lim.const_mul (3 * K)).eventually (lt_mem_nhds (by linarith))
  filter_upwards [tail] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh n)]
  obtain ⟨m, hm, hsmall⟩ := small n (ε / 2) (by positivity)
  by_contra! hbig
  have hmono : h n ^ 3 + 3 * K * E n ≤ h m ^ 3 + 3 * K * E m := mono hm
  linarith only [hn, hmono, hp, pow_le_pow_left₀ hε.le hbig 3,
    pow_le_pow_left₀ (hh m) hsmall.le 3,
    mul_le_mul_of_nonneg_left (e_le m) (show 0 ≤ 3 * K by positivity)]

section Compact
variable {M : Type*} [MetricSpace M] [CompactSpace M]
  {x : ℕ → M} {g : M → ℝ}

/-- On a compact metric space, if g is continuous and g(xₙ) tends to zero,
then each open neighborhood of the zero set contains the entire tail. -/
theorem eventually_near_zeros (hg : Continuous g)
    (hv : Tendsto (fun n => g (x n)) atTop (𝓝 0))
    {U : Set M} (hU : IsOpen U) (hc : ∀ y, g y = 0 → y ∈ U) :
    ∀ᶠ n in atTop, x n ∈ U := by
  by_contra h
  have freq : ∃ᶠ n in atTop, x n ∈ Uᶜ := by
    simpa only [Filter.Frequently, Set.mem_compl_iff, not_not] using h
  obtain ⟨a, ha, φ, hφ, hx⟩ := hU.isClosed_compl.isCompact.tendsto_subseq' freq
  have ha0 : g a = 0 := tendsto_nhds_unique
    (hg.continuousAt.tendsto.comp hx) (hv.comp hφ.tendsto_atTop)
  exact ha (hc a ha0)

/-- Vanishing gradient norm implies convergence in distance to its zero set. -/
theorem distance_to_zeros (hg : Continuous g)
    (hv : Tendsto (fun n => g (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => Metric.infDist (x n) {y | g y = 0}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Z := {y | g y = 0}
  refine eventually_near_zeros hg hv
    (U := (fun y => Metric.infDist y Z) ⁻¹' Metric.ball 0 ε)
    (Metric.isOpen_ball.preimage (Metric.continuous_infDist_pt Z)) ?_
  intro y hy
  exact Metric.mem_ball.mpr (by
    change dist (Metric.infDist y Z) 0 < ε
    rw [Metric.infDist_zero_of_mem (show y ∈ Z from hy), dist_self]
    exact hε)

/-- With vanishing steps and finitely many zeros, the sequence converges
to one zero. For the paper, g is the norm of the gradient. -/
theorem converges_to_one_zero (hg : Continuous g)
    (hv : Tendsto (fun n => g (x n)) atTop (𝓝 0))
    (hstep : Tendsto (fun n => dist (x (n+1)) (x n)) atTop (𝓝 0))
    (hf : {y | g y = 0}.Finite) :
    ∃ a, g a = 0 ∧ Tendsto x atTop (𝓝 a) := by
  obtain ⟨a, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq x
  have ha : g a = 0 := tendsto_nhds_unique
    (hg.continuousAt.tendsto.comp hx) (hv.comp hφ.tendsto_atTop)
  refine ⟨a, ha, Metric.tendsto_nhds.mpr ?_⟩
  let C : Set M := {y | g y = 0} \ {a}
  have hC : IsOpen Cᶜ := (hf.sdiff (t := {a})).isClosed.isOpen_compl
  obtain ⟨R, hR, hsep⟩ := Metric.isOpen_iff.mp hC a (by simp [C])
  intro ε hε
  let δ := min ε (R / 3)
  have hd : 0 < δ := lt_min hε (by linarith)
  have hdε : δ ≤ ε := min_le_left _ _
  have hR' : 2 * δ < R := by linarith [show δ ≤ R / 3 from min_le_right _ _]
  let U := Metric.ball a δ ∪ {y | 2 * δ < dist y a}
  have hU : IsOpen U := Metric.isOpen_ball.union
    (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have hz : ∀ y, g y = 0 → y ∈ U := by
    intro y hy
    by_cases heq : y = a
    · subst y
      exact Or.inl (Metric.mem_ball_self hd)
    · right
      change 2 * δ < dist y a
      by_contra! hnear
      exact hsep (Metric.mem_ball.mpr (hnear.trans_lt hR')) ⟨hy, heq⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_near_zeros hg hv hU hz).and (hstep.eventually (gt_mem_nhds hd)))
  obtain ⟨k, hk, hk'⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (hx.eventually (Metric.ball_mem_nhds a hd))).exists
  have inside (n : ℕ) (hn : φ k ≤ n) : dist (x n) a < δ := by
    induction n, hn using Nat.le_induction with
    | base => exact Metric.mem_ball.mp hk'
    | succ n hn ih =>
      rcases (hN (n+1) (hk.trans (hn.trans (Nat.le_succ _)))).1 with h | h
      · exact Metric.mem_ball.mp h
      · have hs : dist (x (n+1)) (x n) < δ := (hN n (hk.trans hn)).2
        change 2 * δ < dist (x (n+1)) a at h
        linarith [dist_triangle (x (n+1)) (x n) a]
  exact (eventually_ge_atTop (φ k)).mono fun n hn => (inside n hn).trans_le hdε

/-- A continuous gradient norm on a compact model space has finitely
many zeros if every zero is isolated. This is the topological step for
Morse functions, after isolation by the inverse function theorem. -/
theorem finite_zeros_of_isolated (hg : Continuous g)
    (hi : ∀ a, g a = 0 → ∃ r > 0, ∀ y, dist y a < r → g y = 0 → y = a) :
    {y | g y = 0}.Finite := by
  have hc : IsCompact {y | g y = 0} := (isClosed_eq hg continuous_const).isCompact
  apply hc.finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  intro a ha
  obtain ⟨r, hr, h⟩ := hi a ha
  refine ⟨Metric.ball a r, Metric.isOpen_ball, ?_⟩
  ext y
  constructor
  · exact fun hy => h y (Metric.mem_ball.mp hy.1) hy.2
  · rintro rfl
    exact ⟨Metric.mem_ball_self hr, ha⟩

/-- Finiteness of the critical set under the local hypotheses for a Morse
function. At each zero of the gradient norm g, the chart φ is continuous
there and injective on a neighborhood U. The coordinate gradient d vanishes
exactly at the critical points in this chart. Its strict Fréchet derivative
A at the chart point is a continuous linear isomorphism. This isolates the
zero by the inverse function theorem. -/
theorem finite_zeros_of_invertible_chart_derivatives
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hg : Continuous g)
    (charts : ∀ a, g a = 0 → ∃ (U : Set M) (φ : M → E) (d : E → E) (A : E ≃L[ℝ] E),
      U ∈ 𝓝 a ∧ ContinuousAt φ a ∧ Set.InjOn φ U ∧
      (∀ y ∈ U, g y = 0 ↔ d (φ y) = 0) ∧
      HasStrictFDerivAt d (A : E →L[ℝ] E) (φ a)) :
    {y | g y = 0}.Finite := by
  apply finite_zeros_of_isolated hg
  intro a ha
  obtain ⟨U, φ, d, A, hU, hφ, hinj, hz, hd⟩ := charts a ha
  have haU := mem_of_mem_nhds hU
  have hlocal : ∀ᶠ y in 𝓝 a, g y = 0 → y = a := by
    filter_upwards [hU, hφ.tendsto.eventually hd.eventually_left_inverse] with y hy hi
    intro hgy
    have he : d (φ y) = d (φ a) := ((hz y hy).mp hgy).trans ((hz a haU).mp ha).symm
    apply hinj hy haU
    rw [← hi, he, hd.localInverse_apply_image]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  exact ⟨r, hr, fun _ hy => hball (Metric.mem_ball.mpr hy)⟩

end Compact

section Stochastic
open MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

/-- The finite-time estimate in expectation, from conditional descent.
No asymptotic step assumptions are needed. V is the squared gradient norm. -/
theorem expected_finite_time_bound (L V : ℕ → Ω → ℝ) (η : ℕ → ℝ) (c m : ℝ)
    (iL : ∀ n, Integrable (L n) μ) (iV : ∀ n, Integrable (V n) μ)
    (hη : ∀ n, 0 < η n) (hmin : ∀ n ω, m ≤ L n ω)
    (step : ∀ n, ∀ᵐ ω ∂μ, (μ[L (n+1) | ℱ n]) ω ≤
      L n ω - η n * V n ω + c * η n ^ 2) (N : ℕ) :
    (∑ k ∈ range N, η k * ∫ ω, V k ω ∂μ) / (∑ k ∈ range N, η k) ≤
    ((∫ ω, L 0 ω ∂μ) - m + c * ∑ k ∈ range N, η k ^ 2) / (∑ k ∈ range N, η k) := by
  refine finite_time_bound η (fun n => ∫ ω, L n ω ∂μ) (fun n => ∫ ω, V n ω ∂μ)
    c m hη ?_ ?_ N
  · intro n
    simpa using integral_mono (integrable_const m) (iL n) (hmin n)
  · intro n
    have hsub := (iL n).sub ((iV n).const_mul (η n))
    have h := integral_mono_ae integrable_condExp
      (hsub.add (integrable_const (c * η n ^ 2))) (step n)
    rw [integral_condExp (ℱ.le n), integral_add' hsub (integrable_const _),
      integral_sub' (iL n) ((iV n).const_mul (η n)), integral_const_mul] at h
    simpa using h

/-- An integrable nonnegative supermartingale converges almost surely.
Its initial expectation bounds the L¹ norm at every later time. -/
theorem nonnegative_supermartingale_converges {A : ℕ → Ω → ℝ}
    (hA : Supermartingale A ℱ μ) (hpos : ∀ n, 0 ≤ᵐ[μ] A n) :
    ∀ᵐ ω ∂μ, ∃ a, Tendsto (fun n => A n ω) atTop (𝓝 a) := by
  let R := (∫ ω, A 0 ω ∂μ).toNNReal
  have hb (n : ℕ) : eLpNorm ((-A) n) 1 μ ≤ (R : ℝ≥0∞) := by
    have hle : (∫ ω, A n ω ∂μ) ≤ ∫ ω, A 0 ω ∂μ := by
      simpa only [Measure.restrict_univ] using
        hA.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    have he : (∫ ω, ‖A n ω‖ ∂μ) = ∫ ω, A n ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hpos n] with ω hω
      exact Real.norm_of_nonneg hω
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (hA.integrable n), he]
    exact ENNReal.ofReal_le_ofReal hle
  filter_upwards [hA.neg.exists_ae_tendsto_of_bdd hb] with ω h
  obtain ⟨a, ha⟩ := h
  exact ⟨-a, by simpa using ha.neg⟩

/-- Conditional descent with summable deterministic errors forces
convergence of the loss L and summability of the nonnegative gains V.
For Theorem 2 take Vₙ = ηₙ ‖grad F(xₙ)‖² and eₙ = c ηₙ². -/
theorem conditional_descent (L V : ℕ → Ω → ℝ) (e : ℕ → ℝ) (m : ℝ)
    (hL : StronglyAdapted ℱ L) (hV : StronglyAdapted ℱ V)
    (iL : ∀ n, Integrable (L n) μ) (iV : ∀ n, Integrable (V n) μ)
    (hmin : ∀ n ω, m ≤ L n ω) (hpos : ∀ n ω, 0 ≤ V n ω)
    (he : ∀ n, 0 ≤ e n) (hs : Summable e)
    (step : ∀ n, ∀ᵐ ω ∂μ, (μ[L (n+1) | ℱ n]) ω ≤ L n ω - V n ω + e n) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n => L n ω) atTop (𝓝 l)) ∧
      Summable (fun n => V n ω) := by
  let D (n : ℕ) := (∑' j, e j) - ∑ j ∈ range n, e j
  let P (n : ℕ) (ω : Ω) := (∑ j ∈ range n, V j ω) + (D n - m)
  let A (n : ℕ) := L n + P n
  have pstep (n : ℕ) : P (n+1) = fun ω => P n ω + V n ω - e n := by
    ext ω
    simp only [P, D, sum_range_succ]
    ring
  have pMeas (n : ℕ) : StronglyMeasurable[ℱ n] (P n) := by
    induction n with
    | zero => simp only [P, range_zero, sum_empty, zero_add]; exact stronglyMeasurable_const
    | succ n ih =>
      rw [pstep]
      exact ((ih.add (hV n)).sub stronglyMeasurable_const).mono (ℱ.mono (Nat.le_succ n))
  have pInt (n : ℕ) : Integrable (P n) μ :=
    (integrable_finsetSum (range n) (fun i _ => iV i)).add (integrable_const _)
  have hA : Supermartingale A ℱ μ := by
    refine supermartingale_nat (fun n => (hL n).add (pMeas n))
      (fun n => (iL n).add (pInt n)) (fun n => ?_)
    have hpm : StronglyMeasurable[ℱ n] (P (n+1)) := by
      rw [pstep]
      exact ((pMeas n).add (hV n)).sub stronglyMeasurable_const
    have heq := condExp_add (iL (n+1)) (pInt (n+1)) (ℱ n)
    rw [condExp_of_stronglyMeasurable (ℱ.le n) hpm (pInt (n+1))] at heq
    filter_upwards [heq, step n] with ω hω h
    change (μ[L (n+1) + P (n+1) | ℱ n]) ω ≤ L n ω + P n ω
    rw [hω, Pi.add_apply, pstep]
    linarith
  have lower (n : ℕ) (ω : Ω) : ∑ j ∈ range n, V j ω ≤ A n ω := by
    have hD : 0 ≤ D n := sub_nonneg.mpr (hs.sum_le_tsum _ fun j _ => he j)
    change _ ≤ L n ω + ((∑ j ∈ range n, V j ω) + (D n - m))
    linarith [hmin n ω]
  have hAp (n : ℕ) : 0 ≤ᵐ[μ] A n :=
    Eventually.of_forall fun ω => (sum_nonneg fun i _ => hpos i ω).trans (lower n ω)
  filter_upwards [nonnegative_supermartingale_converges hA hAp] with ω hω
  obtain ⟨a, ha⟩ := hω
  have hv : Summable (fun n => V n ω) := by
    apply (summable_iff_not_tendsto_nat_atTop_of_nonneg (fun n => hpos n ω)).mpr
    intro hdiv
    obtain ⟨n, hn, hn'⟩ := ((ha.eventually (gt_mem_nhds (show a < a + 1 by linarith))).and
      (hdiv.eventually (eventually_ge_atTop (a + 1)))).exists
    exact (not_le.mpr hn) (hn'.trans (lower n ω))
  have hd : Tendsto D atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' j, e j)).sub hs.hasSum.tendsto_sum_nat
  have hp : Tendsto (fun n => P n ω) atTop (𝓝 ((∑' i, V i ω) + (0 - m))) :=
    hv.hasSum.tendsto_sum_nat.add (hd.sub_const m)
  refine ⟨⟨a - ((∑' i, V i ω) + (0 - m)), ?_⟩, hv⟩
  simpa only [A, Pi.add_apply, add_sub_cancel_right] using ha.sub hp

/-- Conditional descent from a scalar Taylor upper bound. L is the loss,
D is its derivative along the sampled gradient, and V is the conditional
mean of that derivative. For SGD this mean is the squared gradient norm. -/
theorem conditional_descent_of_taylor (L D V : ℕ → Ω → ℝ) (η : ℕ → ℝ) (c : ℝ)
    (hL : StronglyAdapted ℱ L) (iL : ∀ n, Integrable (L n) μ)
    (iD : ∀ n, Integrable (D n) μ)
    (unbiased : ∀ n, μ[D n | ℱ n] =ᵐ[μ] V n)
    (taylor : ∀ n, ∀ᵐ ω ∂μ, L (n+1) ω ≤ L n ω - η n * D n ω + c * η n ^ 2) :
    ∀ n, ∀ᵐ ω ∂μ, (μ[L (n+1) | ℱ n]) ω ≤ L n ω - η n * V n ω + c * η n ^ 2 := by
  intro n
  have hD : Integrable (η n • D n) μ := (iD n).const_mul (η n)
  have hsub := (iL n).sub hD
  have hconst : Integrable (fun _ : Ω => c * η n ^ 2) μ := integrable_const _
  have hle := condExp_mono (m := ℱ n) (iL (n+1)) (hsub.add hconst) (taylor n)
  have hadd := condExp_add hsub hconst (ℱ n)
  have hminus := condExp_sub (iL n) hD (ℱ n)
  rw [condExp_const (ℱ.le n)] at hadd
  rw [condExp_of_stronglyMeasurable (ℱ.le n) (hL n) (iL n)] at hminus
  filter_upwards [hle, hadd, hminus, condExp_smul (μ := μ) (η n) (D n) (ℱ n), unbiased n]
    with ω h ha hb hc hu
  rw [ha, Pi.add_apply, hb, Pi.sub_apply, hc, Pi.smul_apply, hu, smul_eq_mul] at h
  exact h

omit [IsProbabilityMeasure μ] in
open scoped RealInnerProductSpace in
/-- In a common real Hilbert space, conditional unbiasedness of a sampled
gradient G gives the required scalar identity for the derivative in its
direction. The true gradient p is measurable before the sample is drawn. -/
theorem unbiased_inner_product {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (p G : ℕ → Ω → E) (hp : StronglyAdapted ℱ p) (iG : ∀ n, Integrable (G n) μ)
    (iD : ∀ n, Integrable (fun ω => ⟪p n ω, G n ω⟫) μ)
    (unbiased : ∀ n, μ[G n | ℱ n] =ᵐ[μ] p n) :
    ∀ n, μ[fun ω => ⟪p n ω, G n ω⟫ | ℱ n] =ᵐ[μ] fun ω => ‖p n ω‖ ^ 2 := by
  intro n
  have h := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hp n) (iD n) (iG n)
  filter_upwards [h, unbiased n] with ω hω hu
  exact hω.trans (by rw [hu, innerSL_apply_apply, real_inner_self_eq_norm_sq])

end Stochastic

section Model
open MeasureTheory
open scoped ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {M : Type*} [MetricSpace M] [CompactSpace M]

/-- Theorem 2 after the estimates from smooth geometry. F is the loss,
g the gradient norm, xₙ the random iterate, ηₙ the step. The probabilistic
input is the conditional descent estimate. The remaining pathwise inputs
are bounded decreases of the gradient norm and step lengths at most B ηₙ. -/
theorem compact_sgd (F g : M → ℝ) (x : ℕ → Ω → M) (η : ℕ → ℝ) (c K B m : ℝ)
    (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (hmin : ∀ y, m ≤ F y)
    (hη : ∀ n, 0 ≤ η n) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hdiv : Tendsto (fun n => ∑ k ∈ range n, η k) atTop atTop)
    (hs : Summable (fun n => η n ^ 2))
    (hF : StronglyAdapted ℱ (fun n ω => F (x n ω)))
    (hV : StronglyAdapted ℱ (fun n ω => η n * g (x n ω) ^ 2))
    (iF : ∀ n, Integrable (fun ω => F (x n ω)) μ)
    (iV : ∀ n, Integrable (fun ω => η n * g (x n ω) ^ 2) μ)
    (step : ∀ n, ∀ᵐ ω ∂μ, (μ[fun w => F (x (n+1) w) | ℱ n]) ω ≤
      F (x n ω) - η n * g (x n ω) ^ 2 + c * η n ^ 2)
    (drop : ∀ᵐ ω ∂μ, ∀ n, g (x n ω) - g (x (n+1) ω) ≤ K * η n)
    (jump : ∀ᵐ ω ∂μ, ∀ n, dist (x (n+1) ω) (x n ω) ≤ B * η n) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n => F (x n ω)) atTop (𝓝 l)) ∧
      Tendsto (fun n => g (x n ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => Metric.infDist (x n ω) {y | g y = 0}) atTop (𝓝 0) ∧
      ({y | g y = 0}.Finite → ∃ a, g a = 0 ∧ Tendsto (fun n => x n ω) atTop (𝓝 a)) := by
  have h := conditional_descent _ _ _ m hF hV iF iV (fun n ω => hmin _)
    (fun n ω => mul_nonneg (hη n) (sq_nonneg _))
    (fun n => mul_nonneg hc (sq_nonneg (η n))) (hs.mul_left c) step
  filter_upwards [h, drop, jump] with ω hω hdrop hj
  have hv := gradient_tends_to_zero η (fun n => g (x n ω)) K hη (fun _ => hg0 _)
    hK hdiv hω.2 hdrop

  have hη0 : Tendsto η atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds (sq_pos_of_pos hε))]
      with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη n)]
    exact lt_of_not_ge fun hge => (not_le.mpr hn) (pow_le_pow_left₀ hε.le hge 2)
  have hB : Tendsto (fun n => B * η n) atTop (𝓝 0) := by simpa using hη0.const_mul B
  have hstep : Tendsto (fun n => dist (x (n+1) ω) (x n ω)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => dist_nonneg) hj
  exact ⟨hω.1, hv, distance_to_zeros (x := fun n => x n ω) hg hv,
    converges_to_one_zero (x := fun n => x n ω) hg hv hstep⟩

end Model

end Divergence.SGD

