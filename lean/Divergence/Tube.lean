import Divergence.Barrier
import Divergence.Recovery
import Divergence.Prediction
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Positivity

/-! Assembly of the closed region, interior starts and prediction limit
for Theorem 1(ii), using estimates at individual parameter values. -/

open Set Filter Topology
noncomputable section
namespace Divergence.Tube
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {J ι : Type*} [Fintype J] [Fintype ι]

/-- Observables of the oriented regression flow. The input coefficient
is u, and R is the vector of training residuals. -/
structure Model (E U J ι : Type*) where
  L : E → ℝ
  b : ℝ
  u : E → U
  β : U
  w : J → E → ℝ
  z : J → E → ℝ
  R : E → ι → ℝ
  r : ι → ℝ

variable (m : Model E U J ι)

def total (x : E) := ∑ j, m.w j x * m.z j x
def error (x : E) := ∑ j, m.w j x * (m.z j x)^2
def balance (x : E) := ‖m.u x‖^2 - ∑ j, (m.z j x)^2
def unit (j : J) (x : E) := ((m.w j x)^2 - (m.z j x)^2) / 2
def gap (x : E) := m.L x - m.b
def tube (d : ℝ) : Set E := {x | ‖m.u x - m.β‖ ≤ d ∧ |total m x - 1| ≤ d ∧
    ‖m.R x - m.r‖ ≤ d ∧ ∀ j, |m.z j x| ≤ d ∧ 0 ≤ m.w j x}
def admissible (d δ : ℝ) :=
  Barrier.region (tube m d) m.L (balance m) (unit m) (‖m.β‖^2) m.b δ

/-- Pointwise bounds on the tube, independent of any particular path.
The growth function records the derivatives of the unit balances. -/
structure Estimates (d c K : ℝ) (growth : J → E → ℝ) : Prop where
  loss : ContDiff ℝ 2 m.L
  cu : Continuous m.u
  cw : ∀ j, Continuous (m.w j)
  cz : ∀ j, Continuous (m.z j)
  cr : Continuous m.R
  nonzero : m.β ≠ 0
  width : 0 < d ∧ d ≤ 1/2
  lower : 0 < c
  upper : 0 < K
  constant : ∀ x, Barrier.along m.L (balance m) x 0
  derivative : ∀ x ∈ tube m d, ∀ j, Barrier.along m.L (unit m j) x (growth j x)
  positive : ∀ x ∈ tube m d, ∀ j, c * (m.w j x * m.z j x ^ 2) ≤ growth j x
  norm : ∀ x, ∑ j, unit m j x ≤ ‖x‖^2
  bounds : ∀ x ∈ tube m d, (∀ j, 1 ≤ m.w j x) → gap m x ≤ 1 →
    c * error m x ≤ gap m x ∧ ‖m.R x - m.r‖^2 / 2 ≤ gap m x ∧
    |‖m.u x‖^2 - balance m x| ≤ K * gap m x ∧
    ‖total m x • m.u x - m.β‖^2 ≤ K * gap m x ∧
    gap m x ^ 2 ≤ K * (error m x + ‖gradient m.L x‖^2)

variable {m} {d c K δ : ℝ} {growth : J → E → ℝ}

private theorem cwts (h : Estimates m d c K growth) :
    Continuous (total m) ∧ Continuous (balance m) ∧ ∀ j, Continuous (unit m j) := by
  have hw := h.cw
  have hz := h.cz
  have hu := h.cu
  unfold total balance unit
  exact ⟨by fun_prop,by fun_prop,fun j => by fun_prop⟩

private theorem closed (h : Estimates m d c K growth) : IsClosed (tube m d) := by
  have hc : IsClosed {x | ∀ j, |m.z j x| ≤ d ∧ 0 ≤ m.w j x} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => (isClosed_le (h.cz j).abs continuous_const).inter
      (isClosed_le continuous_const (h.cw j))
  exact (isClosed_le (h.cu.sub continuous_const).norm continuous_const).inter
    ((isClosed_le ((cwts h).1.sub continuous_const).abs continuous_const).inter
    ((isClosed_le (h.cr.sub continuous_const).norm continuous_const).inter hc))

theorem strict (h : Estimates m d c K growth) (x : E)
    (hu : ‖m.u x - m.β‖ < d) (ht : |total m x - 1| < d)
    (hr : ‖m.R x - m.r‖ < d) (hj : ∀ j, |m.z j x| < d ∧ 0 < m.w j x) :
    x ∈ interior (tube m d) := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ j, |m.z j y| < d ∧ 0 < m.w j y :=
    eventually_all.mpr fun j =>
      ((h.cz j).abs.continuousAt.eventually (gt_mem_nhds (hj j).1)).and
        ((h.cw j).continuousAt.eventually (lt_mem_nhds (hj j).2))
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(h.cu.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hu),
    ((cwts h).1.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds ht),
    (h.cr.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hr),hh]
    with y hy ht' hr' hj'
  exact ⟨le_of_lt hy,le_of_lt ht',le_of_lt hr',fun j => ⟨(hj' j).1.le,(hj' j).2.le⟩⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E] [NormedSpace ℝ U] in
theorem weights {x : E} (hx : x ∈ admissible m d δ) (j : J) :
    1 ≤ m.w j x ∧ 1 ≤ m.w j x ^ 2 - m.z j x ^ 2 := by
  have a := hx.2.2.2 j
  unfold unit at a
  exact ⟨by nlinarith [(hx.1.2.2.2 j).2,sq_nonneg (m.z j x)], by linarith⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E] [NormedSpace ℝ U] in
theorem error_pos {x : E} (hx : x ∈ admissible m d δ) (hd : d ≤ 1/2) :
    0 < error m x := by
  have hnn (i) : 0 ≤ m.w i x * m.z i x ^ 2 :=
    mul_nonneg (hx.1.2.2.2 i).2 (sq_nonneg _)
  have hne : ∃ i, m.z i x ≠ 0 := by
    by_contra! h
    have hT := hx.1.2.1
    simp [total,h] at hT
    linarith
  obtain ⟨i,hi⟩ := hne
  exact Finset.sum_pos' (fun i _ => hnn i)
    ⟨i,Finset.mem_univ _,mul_pos (lt_of_lt_of_le zero_lt_one (weights hx i).1) (sq_pos_of_ne_zero hi)⟩

/-- A single loss threshold makes every auxiliary boundary strict. -/
theorem margin (h : Estimates m d c K growth) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ admissible m d δ,
      x ∈ interior (tube m d) ∧ 0 < balance m x := by
  obtain ⟨η,hη,hrec⟩ := Recovery.trap m.β h.nonzero h.width.1 h.upper
  have hp := h.width.1
  have hn := norm_pos_iff.mpr h.nonzero
  have lo := h.lower
  let δ := min 1 (min η (min (d^2/4) (min (c*d^2/2) (‖m.β‖^2/2))))
  have hδ : 0 < δ := by unfold δ; positivity
  have lh : δ ≤ 1 ∧ δ ≤ η ∧ δ ≤ d^2/4 ∧ δ ≤ c*d^2/2 ∧ δ ≤ ‖m.β‖^2/2 := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff]
  refine ⟨δ,hδ,lh.1,?_⟩
  intro x hx
  have hg : gap m x ≤ δ := hx.2.1
  obtain ⟨he,hr,hu,hv,-⟩ := h.bounds x hx.1 (fun j => (weights hx j).1) (hg.trans lh.1)
  have hi := hx.2.2.1
  have hpos : 0 < total m x := by linarith [(abs_le.mp hx.1.2.1).1,h.width.2]
  have hgap := (mul_pos lo (error_pos hx h.width.2)).le.trans he
  obtain ⟨ht,hw⟩ := hrec _ _ _ _ hpos.le hgap (hg.trans lh.2.1) (hi.trans lh.2.1) hu hv
  refine ⟨strict h x hw ht ?_ ?_, by nlinarith [(abs_le.mp hi).1,lh.2.2.2.2]⟩
  · nlinarith [lh.2.2.1]
  · intro j
    have hj := (weights hx j).1
    have hle : m.z j x ^ 2 ≤ error m x :=
      (le_mul_of_one_le_left (sq_nonneg _) hj).trans
        (Finset.single_le_sum (f := fun i => m.w i x * m.z i x ^ 2)
          (fun i _ => mul_nonneg (hx.1.2.2.2 i).2 (sq_nonneg _)) (Finset.mem_univ j))
    refine ⟨?_,by linarith⟩
    have : m.z j x ^ 2 < d^2 := by
      apply lt_of_mul_lt_mul_left _ lo.le
      nlinarith only [mul_le_mul_of_nonneg_left hle lo.le,he,hg,lh.2.2.2.1,
        mul_pos lo (sq_pos_of_pos hp)]
    nlinarith [sq_abs (m.z j x)]


private theorem drift (h : Estimates m d c K growth) (x : E) (hx : x ∈ tube m d) :
    c * error m x ≤ ∑ j, growth j x := by
  rw [error, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h.positive x hx j

/-- Strict starts in the region lead to unique global solutions. The
proof excludes critical points by applying the unit inequalities to a
constant path and using positivity of the total strength. -/
theorem divergent [ProperSpace E] (h : Estimates m d c K growth)
    (hm : ∀ x ∈ admissible m d δ, x ∈ interior (tube m d) ∧ 0 < balance m x)
    (hδ : δ ≤ 1) {a : E} (ha : a ∈ admissible m d δ) :
    ∃ θ : ℝ → E, θ 0 = a ∧
      (∀ t, 0 ≤ t → HasDerivAt θ (-gradient m.L (θ t)) t) ∧
      (∀ t, 0 ≤ t → θ t ∈ admissible m d δ) ∧
      Tendsto (fun t => ‖θ t‖) atTop atTop := by
  have cl : IsClosed (admissible m d δ) :=
    Barrier.closed (closed h) h.loss.continuous (cwts h).2.1 (cwts h).2.2
  have inv : Flow.ForwardInvariant (admissible m d δ) (fun x => -gradient m.L x) := by
    refine Barrier.invariant (closed h) (h.loss.differentiable (by decide)) (cwts h).2.1
      (cwts h).2.2 h.constant ?_
    intro x hx
    have hu := mem_interior_iff_mem_nhds.mp (hm x hx).1
    filter_upwards [hu] with y hy
    exact ⟨hy, fun j => ⟨_,(mul_nonneg h.lower.le (mul_nonneg (hy.2.2.2 j).2
      (sq_nonneg _))).trans (h.positive y hy j),h.derivative y hy j⟩⟩
  have lb : ∀ x ∈ admissible m d δ, m.b ≤ m.L x := by
    intro x hx
    exact sub_nonneg.mp ((mul_pos h.lower (error_pos hx h.width.2)).le.trans
      (h.bounds x hx.1 (fun j => (weights hx j).1) (hx.2.1.trans hδ)).1)
  have nc : ∀ x ∈ admissible m d δ, gradient m.L x ≠ 0 := by
    intro x hx hz
    have sol : HasDerivAt (fun _ : ℝ => x) (-gradient m.L x) 0 := by
      rw [hz,neg_zero]
      exact hasDerivAt_const _ _
    have eq (j) : growth j x = 0 :=
      (h.derivative x hx.1 j _ 0 rfl sol).unique (hasDerivAt_const _ _)
    have p := (mul_pos h.lower (error_pos hx h.width.2)).trans_le (drift h x hx.1)
    simp [eq] at p
  obtain ⟨θ,h0,sol,stay,div,-⟩ := Flow.global_divergence h.loss cl inv ⟨m.b,lb⟩ nc ha
  exact ⟨θ,h0,sol,stay,div⟩

/-- No subsequence is needed for the residual, individual scales, and
total strength to converge. -/
theorem limits (h : Estimates m d c K growth)
    (hδ : δ ≤ 1) {θ : ℝ → E}
    (sol : ∀ t, 0 ≤ t → HasDerivAt θ (-gradient m.L (θ t)) t)
    (stay : ∀ t, 0 ≤ t → θ t ∈ admissible m d δ)
    (bi : 0 < balance m (θ 0)) :
    Tendsto (fun t => m.R (θ t)) atTop (𝓝 m.r) ∧
    (∀ j, Tendsto (fun t => m.z j (θ t)) atTop (𝓝 0)) ∧
    ∃ T : ℝ, 0 < T ∧ Tendsto (fun t => total m (θ t)) atTop (𝓝 T) ∧
      Tendsto (fun t => m.u (θ t)) atTop (𝓝 (T⁻¹ • m.β)) := by
  have hb (t : ℝ) (ht : 0 ≤ t) := h.bounds _ (stay t ht).1
    (fun j => (weights (stay t ht) j).1) ((stay t ht).2.1.trans hδ)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => ∑ j, unit m j (θ s))
      (∑ j, growth j (θ t)) t :=
    HasDerivAt.fun_sum fun j _ => h.derivative _ (stay t ht).1 j θ t rfl (sol t ht)
  have hg (x) := (h.loss.differentiable (by decide) x).hasGradientAt
  obtain ⟨hl,hq⟩ := Prediction.prediction_limit
    (q := fun t => error m (θ t)) (b := m.b) hg sol h.lower h.upper
    (fun t _ => h.norm (θ t)) hd (fun t ht => drift h _ (stay t ht).1)
    (fun t ht => (error_pos (stay t ht) h.width.2).le)
    (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2.2.2.2)
  refine ⟨Prediction.fitted_values hl ?_,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht using (hb t ht).2.1
  · intro j
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [eventually_ge_atTop 0,hq.eventually (gt_mem_nhds (sq_pos_of_pos he))]
      with t ht hq'
    rw [Real.dist_eq,sub_zero]
    have hx := stay t ht
    have hle : m.z j (θ t) ^ 2 ≤ error m (θ t) :=
      (le_mul_of_one_le_left (sq_nonneg _) (weights hx j).1).trans
        (Finset.single_le_sum (f := fun i => m.w i (θ t) * m.z i (θ t) ^ 2)
          (fun i _ => mul_nonneg (hx.1.2.2.2 i).2 (sq_nonneg _)) (Finset.mem_univ j))
    nlinarith [sq_abs (m.z j (θ t))]
  · have fixed (t : ℝ) (ht : 0 ≤ t) : balance m (θ t) = balance m (θ 0) := by
      rcases ht.eq_or_lt with rfl|ht
      · rfl
      have he (s) (hs : s ∈ Icc 0 t) := h.constant _ θ s rfl (sol s hs.1)
      obtain ⟨s,_,eq⟩ := exists_hasDerivAt_eq_slope (fun r => balance m (θ r)) (fun _ => 0)
        ht (fun r hr => (he r hr).continuousAt.continuousWithinAt)
        (fun r hr => he r (Ioo_subset_Icc_self hr))
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_ne_zero.mpr ht.ne'))
    have hl' : Tendsto (fun t => gap m (θ t)) atTop (𝓝 0) := by
      simpa only [gap,sub_self] using hl.sub_const m.b
    have ht := Recovery.limits m.β h.nonzero (K := K) (T := fun t => total m (θ t))
      (u := fun t => m.u (θ t)) bi hl'
    have hrec := ht (by
      filter_upwards [eventually_ge_atTop 0] with t ht'
      linarith [(abs_le.mp (stay t ht').1.2.1).1,h.width.2])
      (by
        filter_upwards [eventually_ge_atTop 0] with t ht'
        rw [← fixed t ht']; exact (hb t ht').2.2.1)
      (by filter_upwards [eventually_ge_atTop 0] with t ht' using (hb t ht').2.2.2.1)
    exact ⟨_,div_pos (norm_pos_iff.mpr h.nonzero) (Real.sqrt_pos.2 bi),hrec.1,
      by simpa only [inv_div] using hrec.2⟩

end Divergence.Tube
