import Divergence.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divergence for least-squares projection onto a line

The ratio coordinate is z, with reciprocal u. A sample in the four-point
distribution is a pair of booleans selecting its sign and its slope.
No probability model is needed to prove the pathwise minibatch result.
-/
noncomputable section
open Filter Topology

namespace Divergence.Line

/-- Descent through a half-line diverges if the step lengths have divergent
partial sums and the sampled gradients share a continuous positive lower bound
there. The bound need not be uniformly positive on the whole half-line. -/
theorem descent_to_bot (z η : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (d : ℝ → ℝ)
    (hc : Continuous d) (hp : ∀ x ≤ z 0, 0 < d x)
    (hl : ∀ i x, d x ≤ g i x)
    (hstep : ∀ i, 0 < η i)
    (hsum : Tendsto (fun n => ∑ i ∈ Finset.range n, η i) atTop atTop)
    (hupdate : ∀ i, z (i+1) = z i - η i * g i (z i)) :
    Tendsto z atTop atBot := by
  have hdrop (i : ℕ) (h : z i ≤ z 0) : z (i+1) < z i := by
    rw [hupdate]
    exact sub_lt_self _ (mul_pos (hstep i) (lt_of_lt_of_le (hp _ h) (hl i _)))
  have hu (i : ℕ) : z i ≤ z 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (hdrop i ih).le.trans ih
  have ha : Antitone z := antitone_nat_of_succ_le (fun i => (hdrop i (hu i)).le)
  refine tendsto_atBot.mpr (fun b => ?_)
  suffices ∃ i, z i ≤ b by
    obtain ⟨i, hi⟩ := this
    exact (eventually_ge_atTop i).mono fun _ h => (ha h).trans hi
  by_contra! hb
  obtain ⟨m, hm, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (hb 0).le) hc.continuousOn
  have hd := hp m hm.2
  have bound (n : ℕ) : z n ≤ z 0 - (∑ i ∈ Finset.range n, η i) * d m := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : d m ≤ g n (z n) :=
        (hmin (show z n ∈ Set.Icc b (z 0) from ⟨(hb n).le, hu n⟩)).trans (hl n _)
      rw [hupdate, Finset.sum_range_succ, add_mul, ← sub_sub]
      exact sub_le_sub ih (mul_le_mul_of_nonneg_left hh (hstep n).le)
  obtain ⟨n, hn⟩ := (hsum.eventually (eventually_ge_atTop ((z 0 - b) / d m))).exists
  have hlarge := (div_le_iff₀ hd).mp hn
  change z 0 - b ≤ (∑ i ∈ Finset.range n, η i) * d m at hlarge
  linarith [bound n, hb n]

/-- Projection error for a centered planar covariance with entries a, b, c. -/
def loss (a b c z : ℝ) := (c - 2*b*z + a*z^2) / (1+z^2)

/-- Signed derivative in the original slope coordinate. -/
def slope (a b c z : ℝ) := 2 * ((a-c)*z + b*(z^2-1)) / (1+z^2)^2

/-- Euclidean derivative of the projection error in the initial chart. -/
theorem loss_hasDerivAt (a b c z : ℝ) :
    HasDerivAt (loss a b c) (slope a b c z) z := by
  have hid := hasDerivAt_id' z
  have den : 1 + z^2 ≠ 0 := by positivity
  have hnum := ((hid.const_mul (2*b)).const_sub c).fun_add ((hid.fun_pow 2).const_mul a)
  have hden := (hid.fun_pow 2).const_add (1:ℝ)
  unfold loss slope
  convert! hnum.fun_div hden den using 1
  norm_num
  ring

/-- The two coordinates assign the same objective on their common domain. -/
theorem reciprocal_loss (a b c z : ℝ) (hz : z ≠ 0) :
    loss c b a z⁻¹ = loss a b c z := by
  unfold loss
  field_simp
  ring

/-- The omitted line admits a nonzero derivative when b is positive. -/
theorem reciprocal_hasDerivAt (a b c : ℝ) :
    HasDerivAt (loss c b a) (-2*b) 0 := by
  simpa [slope,neg_mul] using loss_hasDerivAt c b a 0

/-- The error at the omitted line is the limit in the diverging coordinate. -/
theorem loss_atBot (a b c : ℝ) : Tendsto (loss a b c) atBot (𝓝 a) := by
  have h := (reciprocal_hasDerivAt a b c).continuousAt.tendsto.comp tendsto_inv_atBot_zero
  rw [show loss c b a 0 = a by simp [loss]] at h
  exact h.congr' ((eventually_lt_atBot (0:ℝ)).mono fun z hz =>
    reciprocal_loss a b c z hz.ne)

/-- Lower critical slope of the projection error. -/
def threshold (a b c : ℝ) := -(2*b) / (c-a + Real.sqrt ((c-a)^2 + 4*b^2))

/-- When c exceeds a and b is positive, the threshold lies strictly between −1 and 0. -/
theorem threshold_interval {a b c : ℝ} (hac : a < c) (hb : 0 < b) :
    threshold a b c ∈ Set.Ioo (-1) 0 := by
  have hd := sub_pos.mpr hac
  have hs : 2*b < Real.sqrt ((c-a)^2 + 4*b^2) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [sq_pos_of_pos hd]
  unfold threshold
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- To the left of the threshold the Euclidean gradient points to the right. -/
theorem slope_pos {a b c z : ℝ} (hac : a < c) (hb : 0 < b)
    (hz : z < threshold a b c) : 0 < slope a b c z := by
  have hd := sub_pos.mpr hac
  let m := c-a + Real.sqrt ((c-a)^2 + 4*b^2)
  have hm : 0 < m := by unfold m; positivity
  have hsq : m^2 = 2*(c-a)*m + 4*b^2 := by
    unfold m
    nlinarith [Real.sq_sqrt (show 0 ≤ (c-a)^2 + 4*b^2 by positivity)]
  have hzm := (lt_div_iff₀ hm).mp hz
  have hneg := hz.trans (threshold_interval hac hb).2
  have hp : 0 < (-(z*m + 2*b)) * (m - 2*b*z) := by
    apply mul_pos
    · linarith
    · linarith [mul_neg_of_pos_of_neg hb hneg]
  have heq : (-(z*m + 2*b)) * (m - 2*b*z) =
      (2 * ((a-c)*z + b*(z^2-1))) * m := by
    nlinarith only [congrArg (fun y => z*y) hsq]
  rw [heq] at hp
  exact div_pos (pos_of_mul_pos_left hp hm.le) (by positivity)

private theorem slope_continuous (a b c : ℝ) : Continuous (slope a b c) := by
  unfold slope
  fun_prop (disch := intro x; positivity)

/-- For every positive step schedule with divergent sum, a start below the
threshold yields diverging Euclidean gradient descent and limiting error a. -/
theorem euclidean_descent {a b c : ℝ} (hac : a < c) (hb : 0 < b)
    (z η : ℕ → ℝ) (hz : z 0 < threshold a b c)
    (hstep : ∀ i, 0 < η i)
    (hsum : Tendsto (fun n => ∑ i ∈ Finset.range n, η i) atTop atTop)
    (hupdate : ∀ i, z (i+1) = z i - η i * deriv (loss a b c) (z i)) :
    Tendsto z atTop atBot ∧ Tendsto (fun i => loss a b c (z i)) atTop (𝓝 a) := by
  have hd : Tendsto z atTop atBot := by
    refine descent_to_bot z η (fun _ => slope a b c) (slope a b c)
      (slope_continuous _ _ _) (fun x hx => slope_pos hac hb (hx.trans_lt hz))
      (fun _ _ => le_rfl) hstep hsum ?_
    intro i
    rw [hupdate, (loss_hasDerivAt a b c (z i)).deriv]
  exact ⟨hd, (loss_atBot a b c).comp hd⟩

/-- For every globally defined solution of the Euclidean gradient equation on
nonnegative times, the same threshold implies divergence and limiting error a. -/
theorem euclidean_flow {a b c : ℝ} (hac : a < c) (hb : 0 < b)
    (z : ℝ → ℝ) (hz : z 0 < threshold a b c)
    (hflow : ∀ t ≥ 0, HasDerivAt z (-deriv (loss a b c) (z t)) t) :
    Tendsto z atTop atBot ∧ Tendsto (fun t => loss a b c (z t)) atTop (𝓝 a) := by
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt z (-slope a b c (z t)) t := by
    rw [← (loss_hasDerivAt _ _ _ _).deriv]
    exact hflow _ ht
  have hdrop (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (h : z s ≤ z 0) : z t ≤ z s := by
    apply image_le_of_deriv_right_lt_deriv_boundary
      (f := z) (f' := fun q => -slope a b c (z q)) (a := s) (b := t)
      (B := fun _ => z s) (B' := fun _ => 0)
      (fun q hq => (hf q (hs.trans hq.1)).continuousAt.continuousWithinAt)
      (fun q hq => (hf q (hs.trans hq.1)).hasDerivWithinAt)
      le_rfl (fun q => hasDerivAt_const q (z s)) _ (show t ∈ Set.Icc s t from ⟨hst,le_rfl⟩)
    intro q _ he
    exact neg_lt_zero.mpr (slope_pos hac hb (he.le.trans_lt (h.trans_lt hz)))
  have hu (t : ℝ) (ht : 0 ≤ t) := hdrop 0 t le_rfl ht le_rfl
  suffices hd : Tendsto z atTop atBot from ⟨hd, (loss_atBot _ _ _).comp hd⟩
  refine tendsto_atBot.mpr fun B => ?_
  suffices ∃ t ≥ 0, z t ≤ B by
    obtain ⟨t, ht, htB⟩ := this
    exact (eventually_ge_atTop t).mono fun q hq => (hdrop t q ht hq (hu t ht)).trans htB
  by_contra! hB
  obtain ⟨m, hm, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (hB 0 le_rfl).le)
      (slope_continuous a b c).continuousOn
  have hd := slope_pos hac hb (hm.2.trans_lt hz)
  let t := (z 0 - B) / slope a b c m
  have ht : 0 < t := div_pos (sub_pos.mpr (hB 0 le_rfl)) hd
  obtain ⟨q, hq, hq'⟩ := exists_hasDerivAt_eq_slope z (fun q => -slope a b c (z q)) ht
    (fun r hr => (hf r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => hf r hr.1.le)
  rw [sub_zero, eq_div_iff ht.ne'] at hq'
  have hle := hmin (show z q ∈ Set.Icc B (z 0) from ⟨(hB _ hq.1.le).le, hu _ hq.1.le⟩)
  have hprod : t * slope a b c m = z 0 - B := div_mul_cancel₀ _ hd.ne'
  nlinarith only [hq', hprod, hB t ht.le, mul_le_mul_of_nonneg_left hle ht.le]

/-- The derivative in z differs from the reciprocal derivative by −1/z². -/
theorem reciprocal_derivative (a b c z : ℝ) (hz : z ≠ 0) :
    deriv (loss a b c) z = -deriv (loss c b a) z⁻¹ / z^2 := by
  rw [(loss_hasDerivAt _ _ _ _).deriv, (loss_hasDerivAt _ _ _ _).deriv]
  unfold slope
  field_simp
  ring

/-- Euclidean gradient flow for z gives the suppressed velocity −u⁴ F′(u)
in the reciprocal coordinate u. -/
theorem reciprocal_velocity (a b c : ℝ) (z : ℝ → ℝ) (t : ℝ) (hz : z t ≠ 0)
    (hflow : HasDerivAt z (-deriv (loss a b c) (z t)) t) :
    HasDerivAt (fun q => (z q)⁻¹)
      (-((z t)⁻¹)^4 * deriv (loss c b a) ((z t)⁻¹)) t := by
  have h := hflow.inv hz
  rw [reciprocal_derivative a b c _ hz] at h
  change HasDerivAt (z⁻¹) _ _
  convert! h using 1
  field_simp

/-- With the angle metric, the negative gradient in u is a polynomial
whose value at the vertical line is 2b. -/
theorem projective_velocity (a b c u : ℝ) :
    -(1+u^2)^2 * deriv (loss c b a) u = 2*(b-(c-a)*u-b*u^2) := by
  rw [(loss_hasDerivAt _ _ _ _).deriv]
  unfold slope
  field_simp
  ring

private theorem ratio_of_derivative_limit (f d : ℝ → ℝ) (L : ℝ)
    (hf : ∀ t ≥ 0, HasDerivAt f (d t) t) (hd : Tendsto d atTop (𝓝 L)) :
    Tendsto (fun t => f t / t) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hd ⊢
  intro ε hε
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hd (ε/2) (half_pos hε))
  let s := max T 0
  have hs : 0 ≤ s := le_max_right _ _
  filter_upwards [eventually_gt_atTop s, eventually_gt_atTop (2 * |f s - s*L| / ε)]
    with t ht hlarge
  have ht0 := hs.trans_lt ht
  obtain ⟨q,hq,h⟩ := exists_hasDerivAt_eq_slope f d ht
    (fun r hr => (hf r (hs.trans hr.1)).continuousAt.continuousWithinAt)
    (fun r hr => hf r (hs.trans hr.1.le))
  have he := hT q ((le_max_left T 0).trans hq.1.le)
  rw [Real.dist_eq, abs_lt] at he
  rw [eq_div_iff (sub_pos.mpr ht).ne'] at h
  have hh := (div_lt_iff₀ hε).mp hlarge
  have hl := mul_lt_mul_of_pos_right he.1 (sub_pos.mpr ht)
  have hu := mul_lt_mul_of_pos_right he.2 (sub_pos.mpr ht)
  have hse := mul_nonneg hs hε.le
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ ht0]
    nlinarith only [h,hh,hl,hse,neg_le_abs (f s - s*L)]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ ht0]
    nlinarith only [h,hh,hu,hse,le_abs_self (f s - s*L)]

/-- The full flow rate in the divergent interval. Dividing the slope by
−(6bt)^(1/3) gives a ratio tending to one. -/
theorem euclidean_rate {a b c : ℝ} (hac : a < c) (hb : 0 < b)
    (z : ℝ → ℝ) (hz : z 0 < threshold a b c)
    (hflow : ∀ t ≥ 0, HasDerivAt z (-deriv (loss a b c) (z t)) t) :
    Tendsto (fun t => z t / -((6*b*t) ^ (1/3 : ℝ))) atTop (𝓝 1) := by
  have hd := (euclidean_flow hac hb z hz hflow).1
  let d := fun t => 3 * (z t)^2 * slope a b c (z t)
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun q => (-z q)^3) (d t) t := by
    have h := (hflow t ht).neg.fun_pow 3
    rw [(loss_hasDerivAt _ _ _ _).deriv] at h
    convert! h using 1
    unfold d
    norm_num
  have hlim : Tendsto d atTop (𝓝 (6*b)) := by
    have h0 : Tendsto (fun t => (z t)⁻¹) atTop (𝓝 0) := tendsto_inv_atBot_zero.comp hd
    have hs := ((slope_continuous c b a).tendsto 0).comp h0
    rw [show 6*b = -3 * slope c b a 0 by simp [slope]; ring]
    refine (hs.const_mul (-3)).congr' ?_
    filter_upwards [hd.eventually (eventually_lt_atBot (0:ℝ))] with t ht
    change -3 * slope c b a (z t)⁻¹ = 3 * (z t)^2 * slope a b c (z t)
    rw [← (loss_hasDerivAt a b c _).deriv, reciprocal_derivative _ _ _ _ ht.ne,
      (loss_hasDerivAt c b a _).deriv]
    have hne := ht.ne
    field_simp
  have hratio : Tendsto (fun t => (-z t)^3 / (6*b*t)) atTop (𝓝 1) := by
    have h := (ratio_of_derivative_limit _ _ _ hf hlim).div_const (6*b)
    rw [div_self (by positivity : 6*b ≠ 0)] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    ring
  have hp := hratio.rpow_const (p := (1/3:ℝ)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  refine hp.congr' ?_
  filter_upwards [hd.eventually (eventually_lt_atBot (0:ℝ)), eventually_gt_atTop (0:ℝ)]
    with t ht ht0
  have hn : 0 ≤ -z t := (neg_pos.mpr ht).le
  rw [Real.div_rpow (pow_nonneg hn 3) (by positivity), one_div,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.pow_rpow_inv_natCast hn (by decide), neg_div, div_neg]

/-- From each start in the divergent interval there is a global Euclidean
solution, unique on every finite horizon. It diverges with the cube-root
rate while its loss converges to a. -/
theorem projection_flow {a b c x : ℝ} (hac : a < c) (hb : 0 < b)
    (hx : x < threshold a b c) :
    ∃ z : ℝ → ℝ, z 0 = x ∧
      (∀ t ≥ 0, HasDerivAt z (-deriv (loss a b c) (z t)) t) ∧
      Tendsto z atTop atBot ∧ Tendsto (fun t => loss a b c (z t)) atTop (𝓝 a) ∧
      Tendsto (fun t => z t / -((6*b*t) ^ (1/3 : ℝ))) atTop (𝓝 1) ∧
      ∀ (y : ℝ → ℝ) (T : ℝ), y 0 = x →
        (∀ t ∈ Set.Icc 0 T, HasDerivAt y (-deriv (loss a b c) (y t)) t) →
        Set.EqOn z y (Set.Icc 0 T) := by
  have hL : ContDiff ℝ 2 (loss a b c) := by
    unfold loss
    fun_prop (disch := intro y; positivity)
  have hgrad (y : ℝ) : gradient (loss a b c) y = slope a b c y := by
    rw [gradient_eq_deriv', (loss_hasDerivAt _ _ _ _).deriv]
  have hinv : Divergence.Flow.ForwardInvariant (Set.Iic x)
      (fun y => -gradient (loss a b c) y) := by
    intro α T hT hα hsol
    change α T ≤ x
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f := α) (f' := fun t => -gradient (loss a b c) (α t)) (a := 0) (b := T)
      (B := fun _ => x) (B' := fun _ => 0)
      (fun q hq => (hsol q hq).continuousAt.continuousWithinAt)
      (fun q hq => (hsol q ⟨hq.1,hq.2.le⟩).hasDerivWithinAt)
      hα (fun q => hasDerivAt_const q x) ?_ ⟨hT,le_rfl⟩
    intro q _ he
    rw [he,hgrad]
    exact neg_lt_zero.mpr (slope_pos hac hb hx)
  have hlower (y : ℝ) (hy : y ∈ Set.Iic x) : a ≤ loss a b c y := by
    have hneg := (show y ≤ x from hy).trans_lt (hx.trans (threshold_interval hac hb).2)
    unfold loss
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hac,mul_neg_of_pos_of_neg hb hneg]
  have hn (y : ℝ) (hy : y ∈ Set.Iic x) : gradient (loss a b c) y ≠ 0 := by
    rw [hgrad]
    exact (slope_pos hac hb ((show y ≤ x from hy).trans_lt hx)).ne'
  obtain ⟨z, hz, hflow, _, _, hu⟩ := Divergence.Flow.global_divergence hL
    isClosed_Iic hinv ⟨a,hlower⟩ hn (show x ∈ Set.Iic x from Set.self_mem_Iic)
  simp only [gradient_eq_deriv'] at hflow hu
  have hstart : z 0 < threshold a b c := hz.trans_lt hx
  have hd := euclidean_flow hac hb z hstart hflow
  exact ⟨z, hz, hflow, hd.1, hd.2, euclidean_rate hac hb z hstart hflow, hu⟩

/-- Slopes and signs index the four samples. -/
def ratio (i : Bool × Bool) : ℝ := if i.1 then 2 else 3

/-- Uniform data from the opening example. -/
def sample (i : Bool × Bool) : ℝ × ℝ :=
  let x : ℝ := if i.2 then 1 else -1
  (x, x * ratio i)

/-- Squared distance from a sample to the line of slope z. -/
def pointLoss (i : Bool × Bool) (z : ℝ) :=
  ((sample i).2 - (sample i).1 * z)^2 / (1+z^2)

/-- The two choices of sign give the same function. -/
theorem pointLoss_eq (i : Bool × Bool) :
    pointLoss i = loss 1 (ratio i) ((ratio i)^2) := by
  funext z
  rcases i with ⟨s, _|_⟩ <;> simp [pointLoss, sample, loss] <;> ring

/-- Average over the four possible observations. -/
def population (z : ℝ) :=
  (pointLoss (false,false) z + pointLoss (false,true) z +
    pointLoss (true,false) z + pointLoss (true,true) z) / 4

/-- Exact covariance coefficients in the four-point example. -/
theorem population_eq : population = loss 1 (5/2) (13/2) := by
  funext z
  simp [population, pointLoss_eq, ratio, loss]
  ring

/-- In the reciprocal chart the opening example has derivative −5 at u = 0. -/
theorem opening_derivative :
    HasDerivAt (loss (13/2) (5/2) 1) (-5) 0 := by
  convert reciprocal_hasDerivAt 1 (5/2) (13/2) using 1
  norm_num

/-- Any ordered list of n observations is allowed, including repetitions. -/
def batch {n : ℕ} (s : Fin n → Bool × Bool) (z : ℝ) :=
  (∑ i, pointLoss (s i) z) / (n:ℝ)

private def lower (z : ℝ) := min (slope 1 2 (2^2) z) (slope 1 3 (3^2) z)

private theorem lower_pos (z : ℝ) (hz : z < -(1/2)) : 0 < lower z := by
  have h (r : ℝ) (hr : 2 ≤ r) : 0 < slope 1 r (r^2) z := by
    unfold slope
    rw [show (1-r^2)*z + r*(z^2-1) = (z-r)*(1+r*z) by ring]
    have ht : 1+r*z < 0 := by nlinarith
    exact div_pos (mul_pos (by norm_num) (mul_pos_of_neg_of_neg (by linarith) ht))
      (by positivity)
  exact lt_min (h _ le_rfl) (h _ (by norm_num))

private theorem lower_le_batch {n : ℕ} (hn : 0 < n) (s : Fin n → Bool × Bool) (z : ℝ) :
    lower z ≤ deriv (batch s) z := by
  have hpoint (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt (pointLoss (s i)) (slope 1 (ratio (s i)) ((ratio (s i))^2) z) z := by
    rw [pointLoss_eq]
    exact loss_hasDerivAt _ _ _ _
  have hd : HasDerivAt (batch s)
      ((∑ i, slope 1 (ratio (s i)) ((ratio (s i))^2) z) / (n:ℝ)) z :=
    (HasDerivAt.fun_sum hpoint).div_const _
  rw [hd.deriv, le_div_iff₀ (by positivity)]
  calc
    lower z * (n:ℝ) = ∑ _i : Fin n, lower z := by simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      unfold ratio lower
      split
      · exact min_le_left _ _
      · exact min_le_right _ _

/-- Every sequence of nonempty minibatches diverges below −1/2 for positive
steps with divergent sum. The full population error tends to 1. -/
theorem minibatch_divergence (z η : ℕ → ℝ) (n : ℕ → ℕ)
    (s : ∀ k, Fin (n k) → Bool × Bool) (hn : ∀ k, 0 < n k)
    (hz : z 0 < -(1/2)) (hstep : ∀ i, 0 < η i)
    (hsum : Tendsto (fun m => ∑ i ∈ Finset.range m, η i) atTop atTop)
    (hupdate : ∀ i, z (i+1) = z i - η i * deriv (batch (s i)) (z i)) :
    Tendsto z atTop atBot ∧ Tendsto (fun i => population (z i)) atTop (𝓝 1) := by
  have hc : Continuous lower := (slope_continuous _ _ _).min (slope_continuous _ _ _)
  have hd := descent_to_bot z η (fun i => deriv (batch (s i))) lower hc
    (fun x hx => lower_pos x (hx.trans_lt hz)) (fun i => lower_le_batch (hn i) (s i))
    hstep hsum hupdate
  rw [population_eq]
  exact ⟨hd, (loss_atBot _ _ _).comp hd⟩

/-- Completing the square identifies the exact best finite slope and certifies
a strict gap between its loss and the limit of every diverging minibatch run. -/
theorem population_minimum :
    IsLeast (Set.range population) ((15-Real.sqrt 221)/4) ∧
    population ((11+Real.sqrt 221)/10) = (15-Real.sqrt 221)/4 ∧
    (15-Real.sqrt 221)/4 < 1 := by
  let s := Real.sqrt 221
  have hs : s^2 = 221 := Real.sq_sqrt (by norm_num)
  have hpos : 11 < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hm : 0 < 11+s := by linarith
  have h (z : ℝ) :
      (population z - (15-s)/4) * (4*(1+z^2)*(11+s)) = (10*z-(11+s))^2 := by
    rw [population_eq]
    unfold loss
    have hden : 1+z^2 ≠ 0 := by positivity
    field_simp
    nlinarith only [congrArg (fun v : ℝ => v*z^2) hs]
  have heq : population ((11+s)/10) = (15-s)/4 := by
    have hz := h ((11+s)/10)
    rw [show 10*((11+s)/10)-(11+s) = 0 by ring, zero_pow (by decide : 2 ≠ 0)] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))
  refine ⟨⟨⟨_, heq⟩, ?_⟩, heq, ?_⟩
  · rintro _ ⟨z,rfl⟩
    have ht := (h z).symm ▸ sq_nonneg (10*z-(11+s))
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ht (by positivity))
  · change (15-s)/4 < 1
    linarith

/-- For the opening start z = −4/5, the reciprocal coordinate of any
angle-gradient trajectory defined through time 1/4 reaches zero by then.
At the crossing its velocity is 5. -/
theorem opening_crossing (u : ℝ → ℝ) (h0 : u 0 = -(5/4))
    (hflow : ∀ t ∈ Set.Icc 0 (1/4 : ℝ), HasDerivAt u
      (-(1+(u t)^2)^2 * deriv (loss (13/2) (5/2) 1) (u t)) t) :
    ∃ t ∈ Set.Ioc 0 (1/4 : ℝ), u t = 0 ∧ HasDerivAt u 5 t := by
  let v := fun q : ℝ => 5 - 11*q - 5*q^2
  have hf (t : ℝ) (ht : t ∈ Set.Icc 0 (1/4 : ℝ)) : HasDerivAt u (v (u t)) t := by
    have h := hflow t ht
    rw [projective_velocity] at h
    convert h using 1
    unfold v
    ring
  have hc : ContinuousOn u (Set.Icc 0 (1/4 : ℝ)) :=
    fun t ht => (hf _ ht).continuousAt.continuousWithinAt
  have hu (t : ℝ) (ht : t ∈ Set.Icc 0 (1/4 : ℝ)) : -(5/4) ≤ u t := by
    have h : -u t ≤ 5/4 := by
      refine image_le_of_deriv_right_lt_deriv_boundary
        (f := fun q => -u q) (f' := fun q => -v (u q)) (a := 0) (b := 1/4)
        (B := fun _ => 5/4) (B' := fun _ => 0)
        (fun q hq => (hf q hq).neg.continuousAt.continuousWithinAt)
        (fun q hq => (hf q ⟨hq.1,hq.2.le⟩).neg.hasDerivWithinAt)
        (by rw [h0, neg_neg]) (fun q => hasDerivAt_const q (5/4 : ℝ)) ?_ ht
      intro q _ he
      have hh : u q = -(5/4) := by linarith
      rw [hh]
      norm_num [v]
    linarith
  have hreach : ∃ t ∈ Set.Icc 0 (1/4 : ℝ), 0 ≤ u t := by
    by_contra! hneg
    obtain ⟨q,hq,h⟩ := exists_hasDerivAt_eq_slope u (fun t => v (u t))
      (by norm_num : (0:ℝ) < 1/4) hc (fun t ht => hf t ⟨ht.1.le,ht.2.le⟩)
    have hh : q ∈ Set.Icc 0 (1/4 : ℝ) := ⟨hq.1.le,hq.2.le⟩
    have hpos : 0 < 11+5*u q := by linarith [hu _ hh]
    have hd : 5 ≤ v (u q) := by
      unfold v
      nlinarith only [mul_neg_of_neg_of_pos (hneg q hh) hpos]
    rw [h0, sub_zero, eq_div_iff (by norm_num : (1/4:ℝ) ≠ 0)] at h
    linarith only [hd,h,hneg (1/4) ⟨by norm_num, le_rfl⟩]
  obtain ⟨t,ht,ht'⟩ := hreach
  obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc ht.1 (hc.mono (Set.Icc_subset_Icc_right ht.2))
    (show (0:ℝ) ∈ Set.Icc (u 0) (u t) from ⟨by linarith, ht'⟩)
  have hlt : 0 < q := by
    rcases hq.1.eq_or_lt with he|hl
    · rw [← he, h0] at hq'
      norm_num at hq'
    · exact hl
  have hle := hq.2.trans ht.2
  refine ⟨q, ⟨hlt,hle⟩, hq', ?_⟩
  simpa [v,hq'] using hf q ⟨hlt.le,hle⟩

private theorem quadratic_flow (a b x : ℝ) (ha : x < a) (hb : b < x) :
    ∃ u : ℝ → ℝ, u 0 = x ∧
      (∀ t, HasDerivAt u (5*(a-u t)*(u t-b)) t) ∧ Tendsto u atTop (𝓝 a) := by
  let k := (a-x)/(x-b)
  let d := 5*(a-b)
  have hxb := sub_pos.mpr hb
  have hab := sub_pos.mpr (hb.trans ha)
  have hk : 0 < k := div_pos (sub_pos.mpr ha) hxb
  have hd : 0 < d := by unfold d; positivity
  refine ⟨fun t => b + (a-b)/(1+k*Real.exp (-d*t)), ?_, ?_, ?_⟩
  · simp only [mul_zero,Real.exp_zero,mul_one]
    have h : 1+k = (a-b)/(x-b) := by
      unfold k
      field_simp
      ring
    rw [h]
    field_simp
    ring
  · intro t
    have he := (((hasDerivAt_id' t).const_mul (-d)).exp.const_mul k).const_add 1
    have hne : 1 + k * Real.exp (-d*t) ≠ 0 := by positivity
    have h := ((hasDerivAt_const t (a-b)).fun_div he hne).const_add b
    convert! h using 1
    unfold d
    field_simp
    ring
  · have he : Tendsto (fun t : ℝ => -d*t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hd)
    have hden : Tendsto (fun t => 1+k*Real.exp (-d*t)) atTop (𝓝 1) := by
      simpa using ((Real.tendsto_exp_atBot.comp he).const_mul k).const_add 1
    simpa using ((tendsto_const_nhds (x := a-b)).div hden one_ne_zero).const_add b

/-- The opening example has a global solution for the angle metric. It crosses
the vertical line, then converges to the reciprocal of the best finite slope
and attains the optimal error in the limit. -/
theorem opening_solution :
    ∃ u : ℝ → ℝ, u 0 = -(5/4) ∧
      (∀ t, HasDerivAt u (-(1+(u t)^2)^2 * deriv (loss (13/2) (5/2) 1) (u t)) t) ∧
      (∃ t ∈ Set.Ioc 0 (1/4 : ℝ), u t = 0 ∧ HasDerivAt u 5 t) ∧
      Tendsto u atTop (𝓝 (((11+Real.sqrt 221)/10)⁻¹)) ∧
      Tendsto (fun t => loss (13/2) (5/2) 1 (u t)) atTop (𝓝 ((15-Real.sqrt 221)/4)) := by
  let s := Real.sqrt 221
  let a := (s-11)/10
  let b := -(s+11)/10
  have hs : s^2 = 221 := Real.sq_sqrt (by norm_num)
  have hp : 11 < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨u,h0,h,hlim⟩ := quadratic_flow a b (-(5/4))
    (by unfold a; linarith) (by unfold b; linarith)
  have hf (t : ℝ) : HasDerivAt u
      (-(1+(u t)^2)^2 * deriv (loss (13/2) (5/2) 1) (u t)) t := by
    rw [projective_velocity]
    convert! h t using 1
    unfold a b
    nlinarith only [hs]
  have heq : a = ((11+s)/10)⁻¹ := by
    rw [← one_div,eq_div_iff (by unfold s; positivity : (11+s)/10 ≠ 0)]
    unfold a
    nlinarith only [hs]
  have hopt : loss (13/2) (5/2) 1 a = (15-Real.sqrt 221)/4 := by
    rw [heq, reciprocal_loss 1 (5/2) (13/2) _ (by unfold s; positivity), ← population_eq]
    exact population_minimum.2.1
  refine ⟨u,h0,hf,opening_crossing u h0 (fun t _ => hf t), ?_, ?_⟩
  · rwa [heq] at hlim
  · rw [← hopt]
    exact (loss_hasDerivAt _ _ _ a).continuousAt.tendsto.comp hlim

end Divergence.Line

