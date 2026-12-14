import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact expansions of the activation and its derivative at zero. -/
open Filter Topology
noncomputable section
namespace Divergence.Jet

variable {σ : ℝ → ℝ}

/-- The quotient σ(s)/s, filled in at 0 by σ′(0), has derivative σ″(0)/2. -/
theorem slope_deriv (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) :
    HasDerivAt (dslope σ 0) (deriv (deriv σ) 0 / 2) 0 := by
  let f := fun s => σ s - s * deriv σ 0
  have df (s : ℝ) : HasDerivAt f (deriv σ s - deriv σ 0) s := by
    simpa only [one_mul] using ((hσ.differentiable (by decide) s).hasDerivAt.fun_sub
      ((hasDerivAt_id' s).mul_const (deriv σ 0)))
  have dg (s : ℝ) : HasDerivAt (fun x => x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_id' s).fun_pow 2
  have l : Tendsto (fun s => (deriv σ s - deriv σ 0) / (2 * s)) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (deriv σ) 0 / 2)) := by
    refine ((hσ.differentiable_deriv_two 0).hasDerivAt.tendsto_slope.div_const 2).congr (fun s => ?_)
    rw [slope_def_field, sub_zero]
    ring
  have h : Tendsto (fun s => f s / s ^ 2) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (deriv σ) 0 / 2)) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall df) (Eventually.of_forall dg) _ _ _ l
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_ne_zero two_ne_zero (show s ≠ 0 from hs)
    · simpa only [ContinuousWithinAt, f, h0, zero_mul, sub_zero] using (df 0).continuousAt.continuousWithinAt (s := {0}ᶜ)
    · simpa only [ContinuousWithinAt, zero_pow (by decide : 2 ≠ 0)] using
        (dg 0).continuousAt.continuousWithinAt (s := {0}ᶜ)
  rw [hasDerivAt_iff_tendsto_slope]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ne : s ≠ 0 := hs
  rw [slope_def_field, dslope_of_ne σ ne, slope_def_field, dslope_same, h0, sub_zero, sub_zero]
  unfold f
  field_simp

/-- The continuous coefficient in σ(x) = σ′(0)x + Q(x)x². -/
def Q (σ : ℝ → ℝ) := dslope (dslope σ 0) 0

/-- The coefficient in σ′(x) = σ′(0) + K(x)x. -/
def K (σ : ℝ → ℝ) := dslope (deriv σ) 0

theorem coefficients (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) :
    Continuous (Q σ) ∧ Continuous (K σ) ∧
    Q σ 0 = deriv (deriv σ) 0 / 2 ∧ K σ 0 = deriv (deriv σ) 0 := by
  have hd := slope_deriv hσ h0
  have ds : ∀ {f : ℝ → ℝ}, Differentiable ℝ f → Continuous (dslope f 0) := by
    intro f hf
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x; exact continuousAt_dslope_same.mpr (hf _)
    · exact (continuousAt_dslope_of_ne hx).mpr (hf x).continuousAt
  refine ⟨ds ?_, ds hσ.differentiable_deriv_two, ?_, dslope_same _ _⟩
  · intro x
    by_cases hx : x = 0
    · subst x; exact hd.differentiableAt
    · exact (differentiableAt_dslope_of_ne hx).mpr (hσ.differentiable (by decide) x)
  · rw [Q, dslope_same, hd.deriv]

theorem expansion (h0 : σ 0 = 0) (x : ℝ) :
    σ x = deriv σ 0 * x + Q σ x * x ^ 2 ∧
    deriv σ x = deriv σ 0 + K σ x * x := by
  have a := sub_smul_dslope σ 0 x
  have b := sub_smul_dslope (dslope σ 0) 0 x
  have c := sub_smul_dslope (deriv σ) 0 x
  simp only [h0,sub_zero,smul_eq_mul,dslope_same] at a b c
  unfold Q K
  constructor
  · linarith [congrArg (fun z => x * z) b]
  · linarith

variable {I : Type*} [Fintype I]

/-- Weighted second-order coefficient of a scalar pairing, evaluated
at a vector x of affine preactivations with the residual R held fixed. -/
def weight (q : ℝ → ℝ) (ε : ℝ) (x R : I → ℝ) (z : ℝ) :=
  ε * ∑ i, R i * x i ^ 2 * q (ε * z * x i)

theorem pair_expansion (h0 : σ 0 = 0) {ε : ℝ} (he : ε ^ 2 = 1)
    (x R : I → ℝ) (z : ℝ) :
    let g := deriv σ 0 * ∑ i, R i * x i
    let H := ∑ i, R i * (ε * σ (ε * z * x i))
    let d := ∑ i, R i * (deriv σ (ε * z * x i) * x i)
    H = g * z + weight (Q σ) ε x R z * z ^ 2 ∧
    d = g + weight (K σ) ε x R z * z ∧
    z * d - H = weight (fun t => K σ t - Q σ t) ε x R z * z ^ 2 := by
  dsimp only [weight]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_⟩
  all_goals
    intro i _
    have a := (expansion h0 (ε * z * x i)).1
    have b := (expansion h0 (ε * z * x i)).2
    simp only [a,b]
    ring_nf <;> simp only [show ε ^ 3 = ε by rw [pow_succ, he, one_mul],he]
    <;> ring

/-- The pairing and growth coefficients stay positive throughout one
neighborhood of the affine limit, uniformly for both signs of z. -/
theorem positive_near (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    (ε : ℝ) (x R : I → ℝ)
    (h : 0 < ε * deriv (deriv σ) 0 * ∑ i, R i * x i ^ 2) :
    ∃ c > 0, ∀ᶠ p : (I → ℝ) × (I → ℝ) × ℝ in 𝓝 (x,R,0),
      c < weight (Q σ) ε p.1 R p.2.2 ∧
      c < weight (fun t => K σ t - Q σ t) ε p.1 p.2.1 p.2.2 := by
  obtain ⟨hq,hk,q0,k0⟩ := coefficients hσ h0
  let c := (ε * deriv (deriv σ) 0 * ∑ i, R i * x i ^ 2) / 4
  have h1 : Continuous (fun p : (I → ℝ) × (I → ℝ) × ℝ => weight (Q σ) ε p.1 R p.2.2) := by
    unfold weight
    fun_prop
  have h2 : Continuous (fun p : (I → ℝ) × (I → ℝ) × ℝ =>
      weight (fun t => K σ t - Q σ t) ε p.1 p.2.1 p.2.2) := by
    unfold weight
    fun_prop
  refine ⟨c, by unfold c; linarith,
    (h1.continuousAt.eventually (lt_mem_nhds ?_)).and
    (h2.continuousAt.eventually (lt_mem_nhds ?_))⟩
  all_goals
    simp only [c, weight, mul_zero, zero_mul, q0, k0, ← Finset.sum_mul]
    linarith

end Divergence.Jet
