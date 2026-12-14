import Divergence.EnlargedInvariant
import Divergence.EnlargedRates

/-! Limit of the predictions and signed rates on the enlarged region. -/
open Set Filter Topology
noncomputable section
namespace Divergence.EnlargedFlow
open Tube EnlargedRegion RegressionFlow
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {J ι : Type*} [Fintype J] [Fintype ι]
    {m : Model E U J ι} {d c K δ : ℝ} {g : J → E → ℝ} {x : E}
    {X : U →L[ℝ] EuclideanSpace ℝ ι} {σ : ℝ → ℝ} {Γ ε : ℝ} [Nonempty J]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E] [Fintype ι] in
theorem margin (hx : x ∈ V m d δ) :
    ∃ ρ > 0, ∀ j, ρ^2 ≤ m.w j x ^ 2 - m.z j x ^ 2 := by
  let D := fun j => m.w j x^2 - m.z j x^2
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ D Finset.univ_nonempty
  have hi := pow_lt_pow_left₀ (hx.2.2.2.2.1 j) (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs] at hi
  have hp : 0 < D j := sub_pos.mpr hi
  exact ⟨_,Real.sqrt_pos.mpr hp,fun k => by rw [Real.sq_sqrt hp.le]; exact hj k (Finset.mem_univ _)⟩

theorem behavior [ProperSpace E]
    (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    (hΓ : Γ = deriv (deriv σ) 0 * ∑ i, m.r i * X m.β i ^ 2)
    (hn : Γ ≠ 0) (he : ε = Real.sign Γ) (eq : Equations m X ε σ)
    (e : EnlargedRegion.Estimates m d c K (growth m X ε σ))
    (h : Cut d c K δ) (hx : x ∈ V m d δ) : Behavior m Γ ε x := by
  obtain ⟨θ,hinit,sol,stay,hdiv⟩ := EnlargedInvariant.divergent e h hx
  have main (t : ℝ) (ht : 0 ≤ t) := EnlargedInvariant.contained e h hx (stay t ht)
  have hv (t : ℝ) (ht : 0 ≤ t) := (main t ht).1
  have hb (t : ℝ) (ht : 0 ≤ t) := e.bounds _ (stay t ht).1.1
    ((small_gap h (hv t ht).2.2.2.2.2).le.trans h.one)
  have hq (t : ℝ) (ht : 0 ≤ t) := EnlargedInvariant.err e h (hv t ht)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => ∑ j, unit m j (θ s))
      (∑ j, growth m X ε σ j (θ t)) t :=
    HasDerivAt.fun_sum fun j _ => e.derivative _ j θ t rfl (sol t ht)
  have hg (x) := (e.loss.differentiable (by decide) x).hasGradientAt
  obtain ⟨hl,hlq⟩ := Prediction.prediction_limit
    (q := fun t => error m (θ t)) (b := m.b) hg sol e.lower e.upper
    (fun t _ => e.norm (θ t)) hd (fun t ht => EnlargedInvariant.drift e h (hv t ht))
    (fun t ht => (hq t ht).1.le)
    (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2.2.2 (hq t ht).2)
  have hR : Tendsto (fun t => m.R (θ t)) atTop (𝓝 m.r) := by
    apply Prediction.fitted_values hl
    filter_upwards [eventually_ge_atTop 0] with t ht using (hb t ht).2.1
  obtain ⟨ρ,hρ,hmin⟩ := margin hx
  have hbound (t : ℝ) (ht : 0 ≤ t) (j : J) :
      0 ≤ m.w j (θ t) ∧ ρ^2 ≤ m.w j (θ t)^2 - m.z j (θ t)^2 := by
    have h' := (main t ht).2.2 j
    unfold unit at h'
    exact ⟨(stay t ht).1.1.2.2.2.2 j,by linarith only [hmin j,h']⟩
  have hz (j : J) : Tendsto (fun t => m.z j (θ t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro b hb'
    filter_upwards [eventually_ge_atTop 0,hlq.eventually
      (gt_mem_nhds (mul_pos hρ (sq_pos_of_pos hb')))] with t ht ht'
    rw [Real.dist_eq,sub_zero]
    obtain ⟨hw,hsmall⟩ := hbound t ht j
    have hle : ρ * m.z j (θ t) ^ 2 ≤ error m (θ t) :=
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (m.z j (θ t))] : ρ ≤ m.w j (θ t))
        (sq_nonneg _)).trans
        (Finset.single_le_sum (f := fun i => m.w i (θ t) * m.z i (θ t) ^ 2)
          (fun i _ => mul_nonneg (hbound t ht i).1 (sq_nonneg _)) (Finset.mem_univ j))
    have hlt := lt_of_mul_lt_mul_left (hle.trans_lt ht') hρ.le
    nlinarith [sq_abs (m.z j (θ t))]
  have hzsum : Tendsto (fun t => size m (θ t)) atTop (𝓝 0) := by
    simpa [size] using tendsto_finsetSum Finset.univ (fun j _ => (hz j).pow 2)
  have hβ : 0 < ‖m.β‖ := by linarith [e.width.1,e.width.2.2]
  let T := ‖m.β‖ / Real.sqrt (balance m x)
  have hi : 0 < balance m x := zero_lt_one.trans hx.1
  have hT : 0 < T := div_pos hβ (Real.sqrt_pos.mpr hi)
  let Δ := fun t => gap m (θ t) + size m (θ t)
  have hΔ : Tendsto Δ atTop (𝓝 0) := by
    simpa [Δ,gap] using (hl.sub_const m.b).add hzsum
  have hrec := Recovery.limits m.β (norm_pos_iff.mp hβ) (K := K+1)
    (T := fun t => total m (θ t)) (u := fun t => m.u (θ t)) hi hΔ
  have hest (t : ℝ) (ht : 0 ≤ t) :
      |‖m.u (θ t)‖^2 - balance m x| ≤ (K+1)*Δ t ∧
      ‖total m (θ t) • m.u (θ t) - m.β‖^2 ≤ (K+1)*Δ t := by
    have hs : 0 ≤ size m (θ t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg' := (mul_pos e.lower (hq t ht).1).le.trans (hb t ht).1
    have hsz : ‖m.u (θ t)‖^2 - balance m x = size m (θ t) := by
      rw [← (main t ht).2.1]
      exact sub_sub_cancel _ _
    rw [hsz,abs_of_nonneg hs]
    unfold Δ
    constructor <;> nlinarith only [mul_nonneg e.upper.le hs,mul_nonneg e.upper.le hg',hs,hg',(hb t ht).2.2.1]
  obtain ⟨ht,hu⟩ := hrec
    (by filter_upwards [eventually_ge_atTop 0] with t h using (by linarith [(hq t h).2]))
    (by filter_upwards [eventually_ge_atTop 0] with t h using (hest t h).1)
    (by filter_upwards [eventually_ge_atTop 0] with t h using (hest t h).2)
  have hu' : Tendsto (fun t => m.u (θ t)) atTop (𝓝 (T⁻¹ • m.β)) := by
    simpa only [T,inv_div] using hu
  have hX : Tendsto (fun t i => X (m.u (θ t)) i) atTop (𝓝 (fun i => X m.β i / T)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ch : Continuous (fun u => X u i) := by fun_prop
    simpa only [Function.comp_def,map_smul,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (ch.tendsto _).comp hu'
  refine ⟨θ,hinit,sol,hdiv,hR,T,hT,?_⟩
  intro j
  refine EnlargedRates.individual_rates (L := fun t => gap m (θ t))
    (Ld := fun t => -(‖gradient m.L (θ t)‖^2)) hρ hσ h0 hT hΓ hn he ?_ hz hX hR ht j
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have nonneg := (mul_pos e.lower (hq t ht).1).le.trans (hb t ht).1
  refine ⟨nonneg,(Flow.energy_derivative (hg _) (sol t ht)).sub_const m.b,?_⟩
  intro i
  obtain ⟨hw,hz',hd⟩ := eq (θ t) i
  exact ⟨(hbound t ht i).1,(hbound t ht i).2,hw θ t rfl (sol t ht),
    hz' θ t rfl (sol t ht),by rw [neg_neg]; exact hd⟩

end Divergence.EnlargedFlow
