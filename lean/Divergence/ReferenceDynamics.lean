import Divergence.ReferenceControl
import Divergence.ReferenceRate

/-! Pointwise data for the graph of a fixed-reference network. The hypotheses
are local estimates on a box, independent of any trajectory or initial value.
The output coefficient w has already been oriented by the sign of k. -/

open Filter Topology Set
noncomputable section
namespace Divergence.ReferenceDynamics
open ReferenceControl
variable {E P Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup Y]

def box (w D : E → ℝ) (z : E → P) (z₀ : P) (R W δ : ℝ) :=
  {x | D x ≤ R ∧ W ≤ w x ∧ ‖z x - z₀‖ ≤ δ}

/-- Local estimates in an orthogonal graph chart, with m the limiting
loss and κ the derivative in the signed reciprocal direction. -/
structure Chart (L w : E → ℝ) (F : E → Y) (fit : Y) (m κ : ℝ) (P : Type*)
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] where
  D : E → ℝ
  z : E → P
  z₀ : P
  p : E → P
  g : ℝ × P → ℝ
  pred : ℝ × P → Y
  R : ℝ
  W : ℝ
  δ : ℝ
  c : ℝ
  C : ℝ
  hR : 0 < R
  hW : 0 < W
  hδ : 0 < δ
  hc : 0 < c
  hC : 0 < C
  hm : 0 ≤ m
  hκ : 0 < κ
  loss : ContDiff ℝ 2 L
  cw : Continuous w
  cD : Continuous D
  cz : Continuous z
  cp : ContinuousOn p (box w D z z₀ R W δ)
  cg : ContinuousAt g (0,z₀)
  cf : ContinuousAt pred (0,z₀)
  g0 : g (0,z₀) = κ
  f0 : pred (0,z₀) = fit
  visible : ∀ x ∈ box w D z z₀ R W δ, F x = pred ((w x)⁻¹,z x)
  bounded : ∀ x ∈ box w D z z₀ R W δ, ‖x‖ ≤ C + w x
  gap : ∀ x ∈ box w D z z₀ R W δ, c * (w x)⁻¹ + ‖z x - z₀‖ ^ 2 / 2 ≤ L x - m
  control : ∀ x ∈ box w D z z₀ R W δ, Local L D (fun x => (w x)⁻¹) p c C x
  dissipation : ∀ x ∈ box w D z z₀ R W δ,
    (L x - m)^2 ≤ C * (((w x)⁻¹)^2 + ‖gradient L x‖^2)
  cubic : ∀ x ∈ box w D z z₀ R W δ, ∃ b, Barrier.along L (fun x => w x ^ 3) x b ∧
    (b - 3 * g ((w x)⁻¹,z x)) ^ 2 ≤ C * ‖gradient L x‖^2

variable {L w : E → ℝ} {F : E → Y} {fit : Y} {m κ : ℝ}
    (a : Chart L w F fit m κ P)

theorem lower (x) (hx : x ∈ box w a.D a.z a.z₀ a.R a.W a.δ) : m ≤ L x := by
  have h := a.hW.trans_le hx.2.1
  linarith only [a.gap x hx,mul_pos a.hc (inv_pos.mpr h),sq_nonneg ‖a.z x - a.z₀‖]

theorem limits (θ : ℝ → E) (sol : ∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t)
    (stay : ∀ t, 0 ≤ t → θ t ∈ box w a.D a.z a.z₀ a.R a.W a.δ)
    (div : Tendsto (fun t => ‖θ t‖) atTop atTop) :
    Tendsto (fun t => L (θ t)) atTop (𝓝 m) ∧
    Tendsto (fun t => F (θ t)) atTop (𝓝 fit) ∧
    Tendsto (fun t => |w (θ t)| / (3*κ*t)^((1:ℝ)/3)) atTop (𝓝 1) := by
  have hw : Tendsto (fun t => w (θ t)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [div.eventually (eventually_ge_atTop (a.C + b)),eventually_ge_atTop 0] with t h ht
    linarith only [a.bounded _ (stay t ht),h]
  have hs := hw.inv_tendsto_atTop
  have dh (t) (ht : 0 ≤ t) : HasDerivAt (fun r => L (θ r)) (-‖gradient L (θ t)‖ ^ 2) t :=
    Flow.energy_derivative ((a.loss.differentiable (by decide) _).hasGradientAt) (sol t ht)
  have hl := ReferenceRate.energy (fun t => L (θ t)) (fun t => ‖gradient L (θ t)‖ ^ 2)
    (fun t => (w (θ t))⁻¹) (m := m) a.hC (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact ⟨sq_nonneg _,lower a _ (stay t ht),dh t ht,a.dissipation _ (stay t ht)⟩) hs
  have hz : Tendsto (fun t => a.z (θ t)) atTop (𝓝 a.z₀) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hl.eventually_lt_const (show m < m + ε^2/2 by nlinarith),
      eventually_ge_atTop 0] with t h ht
    rw [dist_eq_norm]
    by_contra! he
    have hp := a.hW.trans_le (stay t ht).2.1
    linarith only [h,a.gap _ (stay t ht),mul_pos a.hc (inv_pos.mpr hp),
      pow_le_pow_left₀ hε.le he 2]
  have hpair : Tendsto (fun t => ((w (θ t))⁻¹,a.z (θ t))) atTop (𝓝 (0,a.z₀)) :=
    hs.prodMk_nhds hz
  refine ⟨hl,?_,?_⟩
  · rw [← a.f0]
    exact (a.cf.tendsto.comp hpair).congr' ((eventually_ge_atTop 0).mono
      fun t ht => (a.visible _ (stay t ht)).symm)
  choose! b hb using fun t ht => a.cubic _ (stay t ht)
  have hg := (a.cg.tendsto.comp hpair).const_mul 3
  rw [a.g0] at hg
  have rate := ReferenceRate.average (fun t => w (θ t)^3) b
    (fun t => 3*a.g ((w (θ t))⁻¹,a.z (θ t))) (fun t => L (θ t))
    (fun t => ‖gradient L (θ t)‖^2) a.hC (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact ⟨(hb t ht).1 θ t rfl (sol t ht),a.hm.trans (lower a _ (stay t ht)),
        dh t ht,(hb t ht).2⟩) hg
  have hk : 0 < 3*κ := mul_pos (by norm_num) a.hκ
  have rt := (rate.div_const (3*κ)).rpow_const (p := (1:ℝ)/3) (Or.inl (by positivity))
  rw [div_self hk.ne',Real.one_rpow] at rt
  refine rt.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h := a.hW.trans_le (stay t ht.le).2.1
  rw [abs_of_pos h,div_div,mul_comm t,Real.div_rpow (by positivity) (mul_pos hk ht).le]
  congr 1
  simpa only [Nat.cast_ofNat,one_div] using
    Real.pow_rpow_inv_natCast (n := 3) h.le (by decide)

end Divergence.ReferenceDynamics
