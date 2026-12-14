import Divergence.BoolQ

/-! Turning the numerical bounds on the Euclidean field into the
boundary conditions used by BoolQ.entry. The bounds on B are supplied
by the interval computation. Only endpoint bounds are needed on T. -/

noncomputable section
namespace Divergence.BoolQField
open Divergence.BoolQ

def den (z a w : ℝ) := 1 + a^2*(1+z^2)+w^2

theorem box_speed {z a w dz : ℝ} (h : box z a w)
    (v : 0.427*a ≤ 2*den z a w^2*dz) : 1/2000 ≤ dz := by
  obtain ⟨l,r,i,j,k,m⟩ := h
  have z2 : z^2 ≤ 0.49 := by nlinarith
  have a2 : a^2 ≤ 1.17^2 := by nlinarith
  have w2 : w^2 ≤ 2.16^2 := by nlinarith
  have q : 0 < den z a w := by unfold den; positivity
  have b : den z a w ≤ 10 := by unfold den; nlinarith [mul_le_mul a2 z2 (sq_nonneg _) (by norm_num)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*den z a w^2 by positivity)
  nlinarith only [i,r,v,b,q]

structure Constants (p u x y H h J : ℝ) : Prop where
  p1 : 0.511628 ≤ p ∧ p ≤ 0.511630
  u1 : 0.199888 ≤ u ∧ u ≤ 0.199890
  p2 : 0.054737 ≤ x ∧ x ≤ 0.054739
  u2 : 0.196771 ≤ y ∧ y ≤ 0.196773
  first : 1.176093 ≤ H ∧ H ≤ 1.176095
  cross : 0.470550 ≤ h ∧ h ≤ 0.470552
  last : 0.907433 ≤ J ∧ J ≤ 0.907435

variable {p u x y H h J : ℝ}

theorem coefficients (c : Constants p u x y H h J) {z r k g : ℝ}
    (hz : 0.70 ≤ z) (hr : 0 < r) (sq : r^2 = 1+z^2)
    (hk : r*k = p*z+x) (hg : r*g = u*z+y) :
    0.33 ≤ k ∧ 0.19 ≤ g ∧ u*z+y < p*z+x := by
  have kp : 0.511628*z+0.054737 ≤ p*z+x := by nlinarith [c.p1.1,c.p2.1]
  have gp : 0.199888*z+0.196771 ≤ u*z+y := by nlinarith [c.u1.1,c.u2.1]
  have h1 : 0.33*r ≤ 0.511628*z+0.054737 := by
    by_contra! bad
    nlinarith [mul_self_lt_mul_self (by linarith : 0 ≤ 0.511628*z+0.054737) bad]
  have h2 : 0.19*r ≤ 0.199888*z+0.196771 := by
    by_contra! bad
    nlinarith [mul_self_lt_mul_self (by linarith : 0 ≤ 0.199888*z+0.196771) bad]
  exact ⟨le_of_mul_le_mul_left (by linarith) hr,le_of_mul_le_mul_left (by linarith) hr,
    by nlinarith [c.u1.2,c.u2.2]⟩

/-- Z/a is evaluated as a polynomial, so the formula also covers a = 0. -/
theorem side (c : Constants p u x y H h J) {a w M P : ℝ}
    (ha : 0 ≤ a) (hw : 1 ≤ w)
    (hm : 1.16896769 ≤ M ∧ M ≤ 1.16896770) (hp : 0.84435394 ≤ P ∧ P ≤ 0.84435395) :
    0 < (P*a+(p*w-u))*den 0.70 a w - 0.70*a*
      (M*a^2+2*a*((p*0.70+x)*w-(u*0.70+y))+H*w^2-2*h*w+J) := by
  have l : 0 < 1.49*P-0.70*M := by linarith [hm.2,hp.1]
  have r : 0 < (0.51*p-1.4*x)*w + (1.4*y-0.51*u) := by
    have h1 : 0 < 0.51*p-1.4*x := by linarith [c.p1.1,c.p2.2]
    nlinarith [c.u1.2,c.u2.1]
  have t : 0 < (P-0.70*H)*w^2 + 1.4*h*w + (P-0.70*J) := by
    have h1 : 0 < P-0.70*H := by linarith [hp.1,c.first.2]
    linarith [mul_nonneg h1.le (sq_nonneg w),mul_nonneg (by linarith [c.cross.1] : 0 ≤ h) (zero_le_one.trans hw),c.last.2,hp.1]
  have b : 0 < p*w-u := by nlinarith [c.p1.1,c.u1.2]
  unfold den
  linarith only [mul_nonneg l.le (pow_nonneg ha 3),mul_nonneg r.le (sq_nonneg a),
    mul_nonneg t.le ha,mul_pos b (by positivity : 0 < 1+w^2)]

/-- At the two other faces of T, substitute a = 0 and w = 1. -/
theorem tail_signs (c : Constants p u x y H h J) {z a w r k g m : ℝ}
    (reg : tail z a w) (hr : 0 < r) (sq : r^2 = 1+z^2)
    (hk : r*k = p*z+x) (hg : r*g = u*z+y) (hm : m ≤ 1.32) :
    0 < ((p*z+x)*w-(u*z+y))*den z a w ∧
    0 < k*(a*r)^3 + (H-h-m)*(a*r)^2 + 2*g*(a*r) + H-J := by
  obtain ⟨l,b,v⟩ := coefficients c reg.1 hr sq hk hg
  constructor
  · apply mul_pos _ (by unfold den; positivity)
    have n : 0 < p*z+x := by nlinarith [reg.1,c.p1.1,c.p2.1]
    nlinarith [reg.2.2]
  exact Geometry.boolq_inward _ _ _ _ _ _ _ (mul_nonneg reg.2.1 hr.le) l b
    (by linarith [c.first.1,c.cross.2]) (by linarith [c.first.1,c.last.2])

theorem box_signs {z a w dz da dw : ℝ} (h : box z a w)
    (vz : 0.427*a ≤ 2*den z a w^2*dz)
    (la : a = 0.740-0.700*z → 0.037 < 2*den z a w^2*(da+0.700*dz))
    (ua : a = 0.640+0.750*z → 0.354 < 2*den z a w^2*(0.750*dz-da))
    (lw : w = 0.665+0.480*z → 0.033 < 2*den z a w^2*(dw-0.480*dz))
    (uw : w = 0.610+2.200*z → 0.419 < 2*den z a w^2*(2.200*dz-dw)) :
    1/2000 ≤ dz ∧
    (a = 0.740-0.700*z → 0 < da+0.700*dz) ∧
    (a = 0.640+0.750*z → 0 < 0.750*dz-da) ∧
    (w = 0.665+0.480*z → 0 < dw-0.480*dz) ∧
    (w = 0.610+2.200*z → 0 < 2.200*dz-dw) := by
  refine ⟨box_speed h vz,?_,?_,?_,?_⟩
  all_goals
    intro e
    apply pos_of_mul_pos_right _ (show 0 ≤ 2*den z a w^2 by positivity)
    first | linarith [la e] | linarith [ua e] | linarith [lw e] | linarith [uw e]

theorem crossing_sign {α β g h D : ℝ}
    (a : 0 ≤ α) (b : 0 ≤ β) (eq : α^2 + β^2 = 1)
    (hg : 0 < g) (hh : 0 < h) (normal : D = -(g*α + h*β)/2) : D < 0 := by
  rcases a.eq_or_lt with e|e
  · have q : 0 < β := by nlinarith
    linarith [mul_pos hh q,congrArg (fun t => g*t) e]
  · linarith [mul_pos hg e,mul_nonneg hh.le b]

end Divergence.BoolQField
