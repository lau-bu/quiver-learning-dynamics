import Divergence.ReferenceTrap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A decreasing auxiliary function for the reference network.
D measures squared distance to the reference. The two small terms
stop the trajectory leaving the chart, even over an infinite time
interval. A support argument avoids differentiating a norm at zero. -/

open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceControl
open ReferenceTrap Barrier
variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Directional derivative of a vector observable on a flow. -/
def velocity (L : E → ℝ) (p : E → P) (x : E) (d : P) : Prop :=
  ∀ (θ : ℝ → E) (t : ℝ), θ t = x → HasDerivAt θ (-gradient L x) t →
    HasDerivAt (fun s => p (θ s)) d t

/-- Field inequalities in the local graph. Here s > 0 is the reciprocal
output scale and p is the z-gradient of the extended loss. The quantity
v denotes the ratio ‖p‖/s. Only the inner product with the velocity of
p is needed. -/
def Local (L D s : E → ℝ) (p : E → P) (c C : ℝ) (x : E) : Prop :=
  ∃ d r q, along L D x d ∧ along L s x r ∧ velocity L p x q ∧
    d ≤ C * (‖p x‖ / s x) ∧ r ≤ -c * s x ^ 4 + C * s x ^ 4 * (‖p x‖ / s x) ∧
    r * ‖p x‖ ^ 2 + s x * ⟪p x,q⟫ ≤
      (-c * (‖p x‖ / s x) + C * s x ^ 4) * ‖p x‖

def guard (D s : E → ℝ) (p : E → P) (k j : ℝ) (x : E) :=
  D x + k * (s x * ‖p x‖) + j * s x

private theorem lower_support {L s : E → ℝ} {p : E → P} {c C : ℝ} {x : E}
    {r : ℝ} {q : P} (hs : along L s x r) (hp : velocity L p x q)
    (_sg : 0 < s x) (hc : 0 < C)
    (ine : r * ‖p x‖ ^ 2 + s x * ⟪p x,q⟫ ≤
      (-c * (‖p x‖ / s x) + C * s x ^ 4) * ‖p x‖) :
    ∃ g : E → ℝ, ∃ d, along L g x d ∧ g x = s x * ‖p x‖ ∧
      (∀ y, 0 < s y → g y ≤ s y * ‖p y‖) ∧ d ≤ -c * (‖p x‖ / s x) + C * s x ^ 4 := by
  by_cases hx : p x = 0
  · refine ⟨fun _ => 0,0,fun _ t _ _ => hasDerivAt_const t _,by simp [hx],
      fun y hy => mul_nonneg hy.le (norm_nonneg _),?_⟩
    simp only [hx,norm_zero,zero_div,mul_zero,zero_add]
    positivity
  have hn := norm_pos_iff.mpr hx
  refine ⟨fun y => (s y * ⟪p x,p y⟫) / ‖p x‖,
    (r * ‖p x‖ ^ 2 + s x * ⟪p x,q⟫) / ‖p x‖,?_,?_,?_,(div_le_iff₀ hn).mpr ine⟩
  · intro θ t ht hd
    have de := (hasDerivAt_const t (p x)).inner ℝ (hp θ t ht hd)
    have dh := ((hs θ t ht hd).fun_mul de).div_const ‖p x‖
    simp only [ht,real_inner_self_eq_norm_sq,inner_zero_left,add_zero] at dh
    exact dh
  · dsimp
    rw [real_inner_self_eq_norm_sq]
    field_simp
  · intro y hy
    apply (div_le_iff₀ hn).mpr
    linarith only [mul_le_mul_of_nonneg_left (real_inner_le_norm (p x) (p y)) hy.le]

/-- The constants are independent of the trajectory and its initial point. -/
theorem decreasing {L D s : E → ℝ} {p : E → P} {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) :
    ∃ k > (0:ℝ), ∃ j > (0:ℝ), ∃ ε > (0:ℝ), ∀ U : Set E,
      (∀ x ∈ U, 0 < s x ∧ s x ≤ ε ∧ Local L D s p c C x) →
      Falling L (guard D s p k j) U := by
  let k := (C + 1) / c
  let j := (k * C + 1) / c
  have hk : 0 < k := by unfold k; positivity
  have hj : 0 < j := by unfold j; positivity
  obtain ⟨ε,he,hsmall⟩ := Metric.eventually_nhds_iff.mp
    ((show Continuous (fun t : ℝ => j * (C * t^4)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (show j * (C * (0:ℝ)^4) < 1 by simp)))
  refine ⟨k,hk,j,hj,ε/2,by positivity,?_⟩
  intro U hu x hx
  obtain ⟨h,hε,d,r,q,hd,hr,hp,bd,br,bq⟩ := hu x hx
  obtain ⟨g,v,hv,gv,le,bv⟩ := lower_support hr hp h hC bq
  refine ⟨fun y => D y + k * g y + j * s y, d + k*v + j*r,?_,?_,?_,?_⟩
  · have sm : j * (C * s x ^ 4) < 1 := hsmall (y := s x)
      (by rw [Real.dist_eq,sub_zero,abs_of_pos h]; linarith)
    have e1 : k*c = C+1 := div_mul_cancel₀ _ hc.ne'
    have e2 : j*c = k*C+1 := div_mul_cancel₀ _ hc.ne'
    linarith only [bd,mul_le_mul_of_nonneg_left br hj.le,mul_le_mul_of_nonneg_left bv hk.le,
      mul_le_mul_of_nonneg_right sm.le (div_nonneg (norm_nonneg (p x)) h.le),
      congrArg (fun a => a * (‖p x‖ / s x)) e1,congrArg (fun a => a * s x ^ 4) e2,pow_pos h 4]
  · simp only [guard,gv]
  · intro y hy
    unfold guard
    linarith only [mul_le_mul_of_nonneg_left (le y (hu y hy).1) hk.le]
  · intro θ t ht hθ
    exact ((hd θ t ht hθ).fun_add ((hv θ t ht hθ).const_mul k)).fun_add
      ((hr θ t ht hθ).const_mul j)

end Divergence.ReferenceControl
