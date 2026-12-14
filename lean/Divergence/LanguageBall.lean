import Divergence.LanguageFlow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Certifying a critical point inside the candidate ball. A lower
bound on the Hessian yields the quadratic supporting inequality,
strict separation at the boundary and a bound on the gradient on
each sublevel boundary. -/
open Metric Set Real
noncomputable section
namespace Divergence.LanguageBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : E → ℝ} {r m : ℝ}

/-- Uniform lower bound on the quadratic form of the Hessian. -/
def Curvature (W : E → ℝ) (r m : ℝ) :=
  ∀ x ∈ closedBall (0 : E) r, ∀ v, m * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ W) x v v

theorem support (h : ContDiff ℝ 2 W) (H : Curvature W r m)
    {x y : E} (hx : x ∈ closedBall (0 : E) r) (hy : y ∈ closedBall (0 : E) r) :
    W x + fderiv ℝ W x (y-x) + m/2 * ‖y-x‖^2 ≤ W y := by
  let v := y-x
  let z := fun t : ℝ => x+t • v
  let D := fun t => fderiv ℝ W (z t) v
  let A := fun t => fderiv ℝ (fderiv ℝ W) (z t) v v
  have e0 : z 0 = x := by simp [z]
  have e1 : z 1 = y := by simp [z,v]
  have dz (t) : HasDerivAt z v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have dw (t) : HasDerivAt (fun t => W (z t)) (D t) t :=
    (h.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (dz t)
  have dd (t) : HasDerivAt D (A t) t := by
    have h' : ContDiff ℝ 1 (fderiv ℝ W) := h.fderiv_right (by decide)
    have p := ((h'.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (dz t))
      |>.clm_apply (hasDerivAt_const _ v)
    simpa only [map_zero,add_zero] using! p
  let f := fun t : ℝ => W (z t) - t^2 * (m/2 * ‖v‖^2)
  let df := fun t : ℝ => D t - t*m*‖v‖^2
  have ds (t) : HasDerivAt f (df t) t := by
    convert! (dw t).sub (((hasDerivAt_id' t).pow 2).mul_const (m/2 * ‖v‖^2)) using 1
    simp only [df,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f df zero_lt_one
    (fun t _ => (ds t).continuousAt.continuousWithinAt) (fun t _ => ds t)
  obtain ⟨a,ha,hA⟩ := exists_hasDerivAt_eq_slope D A ht.1
    (fun t _ => (dd t).continuousAt.continuousWithinAt) (fun t _ => dd t)
  have hlow : m * ‖v‖^2 ≤ A a := H _ ((convex_closedBall _ _).add_smul_sub_mem hx hy
    (show a ∈ Icc (0 : ℝ) 1 from ⟨ha.1.le,ha.2.le.trans ht.2.le⟩)) v
  rw [hA,sub_zero,le_div_iff₀ ht.1] at hlow
  simp only [df,f,e0,e1,one_pow,one_mul,sub_zero,div_one] at he
  have d0 : D 0 = fderiv ℝ W x v := by unfold D; rw [e0]
  change W x + fderiv ℝ W x v + m/2 * ‖v‖^2 ≤ W y
  linarith only [he,d0,hlow]

private theorem pair (A : E →L[ℝ] ℝ) (v : E) : -(‖A‖ * ‖v‖) ≤ A v := by
  have p := A.le_opNorm v
  rw [Real.norm_eq_abs] at p
  exact (abs_le.mp p).1

/-- If the center gradient is small, the boundary lies strictly above
the center by at least one quarter of m times the squared radius. -/
theorem separation (h : ContDiff ℝ 2 W) (H : Curvature W r m)
    (hr : 0 < r) (small : ‖fderiv ℝ W 0‖ < m*r/4)
    {x : E} (hx : ‖x‖ = r) : W 0 + m*r^2/4 < W x := by
  have b : x ∈ closedBall (0 : E) r := by rw [mem_closedBall,dist_zero_right,hx]
  have s := support h H (mem_closedBall_self hr.le) b
  have p := pair (fderiv ℝ W 0) x
  rw [sub_zero,hx] at s
  rw [hx] at p
  linarith only [s,p,mul_lt_mul_of_pos_right small hr]

/-- An interior minimizer, certified without knowing its exact coordinates. -/
theorem minimum [ProperSpace E] (h : ContDiff ℝ 2 W) (H : Curvature W r m)
    (hr : 0 < r) (small : ‖fderiv ℝ W 0‖ < m*r/4) :
    ∃ x ∈ ball (0 : E) r, IsMinOn W (closedBall 0 r) x ∧ fderiv ℝ W x = 0 := by
  have hb : (0 : E) ∈ closedBall 0 r := mem_closedBall_self hr.le
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨0,hb⟩ h.continuous.continuousOn
  have hi : x ∈ ball (0 : E) r := by
    refine (mem_closedBall.mp hx).lt_of_ne ?_
    rw [dist_zero_right]
    intro he
    have hm : 0 < m := pos_of_mul_pos_left
      (show 0 < m*r by linarith [norm_nonneg (fderiv ℝ W 0)]) hr.le
    exact (hmin hb).not_gt ((lt_add_of_pos_right _ (by positivity : 0 < m*r^2/4)).trans
      (separation h H hr small he))
  exact ⟨x,hi,hmin,(hmin.isLocalMin (closedBall_mem_nhds_of_mem hi)).fderiv_eq_zero⟩

/-- The gradient bound used for the inner sublevel set.
The differential has the dual norm, equal to the gradient norm
in Euclidean space. -/
theorem slope (h : ContDiff ℝ 2 W) (H : Curvature W r m) (hm : 0 < m)
    {x y : E} (hx : x ∈ closedBall (0 : E) r) (hy : y ∈ closedBall (0 : E) r) :
    2*m*(W x - W y) ≤ ‖fderiv ℝ W x‖^2 := by
  have s := support h H hx hy
  have p := pair (fderiv ℝ W x) (y-x)
  linarith only [mul_le_mul_of_nonneg_left s hm.le,mul_le_mul_of_nonneg_left p hm.le,
    sq_nonneg (‖fderiv ℝ W x‖ - m*‖y-x‖)]

end Divergence.LanguageBall
