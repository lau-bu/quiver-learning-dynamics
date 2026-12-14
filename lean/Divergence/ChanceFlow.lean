import Divergence.Line
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Exact divergence events for Euclidean line fitting. -/

open Set Filter Topology
noncomputable section
namespace Divergence.ChanceFlow
open Line

/-- A divergence event is defined by the original gradient equation. -/
def blows (a b c x : ℝ) : Prop :=
  ∃ z : ℝ → ℝ, z 0 = x ∧
    (∀ t ≥ 0, HasDerivAt z (-deriv (loss a b c) (z t)) t) ∧
    Tendsto (fun t => |z t|) atTop atTop

private theorem upper {a b c : ℝ} (hb : 0 < b) (z : ℝ → ℝ)
    (h : ∀ t ≥ 0, HasDerivAt z (-slope a b c (z t)) t) :
    ∃ M, ∀ t ≥ 0, z t ≤ M := by
  let M := max (z 0) (max 2 ((c-a+b)/b))
  have hM : 2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMb : c-a+b ≤ M*b := (div_le_iff₀ hb).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  have hp : 0 < slope a b c M := by
    unfold Line.slope
    apply div_pos _ (by positivity)
    have hs : 0 < M * (a-c+b*M) - b := by
      nlinarith [mul_le_mul_of_nonneg_left hMb (show 0 ≤ M by linarith)]
    linarith
  refine ⟨M, fun t ht => ?_⟩
  refine image_le_of_deriv_right_lt_deriv_boundary (f := z)
    (f' := fun q => -slope a b c (z q)) (a := 0) (b := t)
    (B := fun _ => M) (B' := fun _ => 0)
    (fun q hq => (h q hq.1).continuousAt.continuousWithinAt)
    (fun q hq => (h q hq.1).hasDerivWithinAt)
    (show z 0 ≤ M from le_max_left _ _) (fun q => hasDerivAt_const q M) ?_ ⟨ht,le_rfl⟩
  intro q _ he
  rw [he]
  exact neg_lt_zero.mpr hp

private theorem lower {a b c d : ℝ} (hd : slope a b c d = 0) (z : ℝ → ℝ)
    (hz : d ≤ z 0) (h : ∀ t ≥ 0, HasDerivAt z (-slope a b c (z t)) t)
    (t : ℝ) (ht : 0 ≤ t) : d ≤ z t := by
  by_contra! hbad
  have hc : ContinuousOn z (Icc 0 t) := fun q hq => (h q hq.1).continuousAt.continuousWithinAt
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' ht hc (show d ∈ Icc (z t) (z 0) from ⟨hbad.le,hz⟩)
  let K := z '' Icc 0 t
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hc
  have hs : ContDiff ℝ 1 (fun x => -slope a b c x) := by
    unfold Line.slope
    fun_prop (disch := intro x; positivity)
  obtain ⟨k, hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hs.locallyLipschitz.locallyLipschitzOn
  have sub : Icc r t ⊆ Icc 0 t := Icc_subset_Icc hr.1 le_rfl
  have heq : EqOn z (fun _ => d) (Icc r t) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ x => -slope a b c x)
      (s := fun _ => K) (fun _ _ => hk) (hc.mono sub)
      (fun q hq => (h q (hr.1.trans hq.1)).hasDerivWithinAt)
      (fun q hq => ⟨q,sub (Ico_subset_Icc_self hq),rfl⟩) continuousOn_const
      ?_ (fun _ _ => ⟨r,hr,he⟩) he
    intro q _
    rw [hd,neg_zero]
    exact (hasDerivAt_const q d).hasDerivWithinAt
  exact hbad.ne (heq (show t ∈ Icc r t from ⟨hr.2,le_rfl⟩))

private theorem blocked {a b c x d : ℝ} (hb : 0 < b) (hd : slope a b c d = 0)
    (hx : d ≤ x) : ¬ blows a b c x := by
  rintro ⟨z,hz,h,ht⟩
  have hs (t : ℝ) (h₀ : 0 ≤ t) : HasDerivAt z (-slope a b c (z t)) t := by
    rw [← (loss_hasDerivAt _ _ _ _).deriv]
    exact h t h₀
  obtain ⟨M,hM⟩ := upper hb z hs
  obtain ⟨t,h₀,ht⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ht.eventually (eventually_gt_atTop (max M (-d))))).exists
  exact (not_le.mpr ht) (abs_le.mpr ⟨by
    linarith [lower hd z (hz.symm ▸ hx) hs t h₀, le_max_right M (-d)],
    (hM t h₀).trans (le_max_left _ _)⟩)

theorem threshold_zero {a b c : ℝ} (hac : a < c) (hb : 0 < b) :
    slope a b c (threshold a b c) = 0 := by
  have hd := sub_pos.mpr hac
  let m := c-a + Real.sqrt ((c-a)^2 + 4*b^2)
  have hm : 0 < m := by unfold m; positivity
  have hsq : m^2 = 2*(c-a)*m + 4*b^2 := by
    unfold m
    nlinarith [Real.sq_sqrt (show 0 ≤ (c-a)^2 + 4*b^2 by positivity)]
  change slope a b c (-(2*b)/m) = 0
  unfold Line.slope
  have he : (a-c)*(-(2*b)/m) + b*((-(2*b)/m)^2-1) = 0 := by
    field_simp
    nlinarith only [congrArg (fun x => b*x) hsq]
  rw [he,mul_zero,zero_div]

/-- The basin of divergence in the original fixed chart, including sharpness
at the unstable stationary line. -/
theorem exact_event {a b c x : ℝ} (hac : a < c) (hb : 0 < b) :
    blows a b c x ↔ x < threshold a b c := by
  constructor
  · exact fun h => lt_of_not_ge (fun hx => blocked hb (threshold_zero hac hb) hx h)
  · intro hx
    obtain ⟨z,hi,hz,ht,_⟩ := projection_flow hac hb hx
    refine ⟨z,hi,hz,tendsto_atTop.mpr (fun B => ?_)⟩
    filter_upwards [ht.eventually (eventually_le_atBot (-B))] with t h
    linarith [neg_le_abs (z t)]

/-- With the second coordinate as pivot, an initial slope in [-1,1]
cannot diverge. -/
theorem swapped {a b c y : ℝ} (hac : a < c) (hb : 0 < b) (hy : -1 ≤ y) :
    ¬ blows c b a y := by
  let d := threshold a b c
  have h := threshold_interval hac hb
  have hd : d ≠ 0 := h.2.ne
  have hd' : d⁻¹ ≤ -1 := by
    rw [inv_eq_one_div,div_le_iff_of_neg h.2]
    linarith [h.1]
  have hs : slope c b a d⁻¹ = 0 := by
    have hz : slope a b c d = 0 := threshold_zero hac hb
    have he : (a-c)*d + b*(d^2-1) = 0 := by
      unfold Line.slope at hz
      have h' := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
      linarith
    have hf : (c-a)*d⁻¹ + b*((d⁻¹)^2-1) = 0 := by
      field_simp
      linarith
    unfold Line.slope
    rw [hf,mul_zero,zero_div]
  exact blocked hb hs (hd'.trans hy)

end Divergence.ChanceFlow
