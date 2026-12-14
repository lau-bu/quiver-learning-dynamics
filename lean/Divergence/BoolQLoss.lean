import Divergence.BoolQGradient

/-! The three ordinary partial derivatives of the Euclidean BoolQ
reconstruction loss. C collects the terms independent of the weights. -/

noncomputable section
namespace Divergence.BoolQLoss
open BoolQ BoolQField BoolQGradient

variable (q : Profile) (C : ℝ)

def loss (z a w : ℝ) := (C - num q z a w / den z a w) / 4

private theorem quotient {N D : ℝ → ℝ} {t n d : ℝ} (hn : HasDerivAt N n t)
    (hd : HasDerivAt D d t) (p : 0 < D t) :
    HasDerivAt (fun u => (C - N u / D u)/4) (-(n * D t - d * N t)/(4 * D t^2)) t := by
  convert! ((hn.div hd p.ne').const_sub C).div_const 4 using 1
  field_simp

set_option maxHeartbeats 800000 in
/-- The z derivative retains a as a factor at the entire face a = 0. -/
theorem dz (hm : ∀ t, HasDerivAt q.M (2*q.P t) t) (z a w : ℝ) :
    HasDerivAt (fun t => loss q C t a w) (-(a * factor q z a w)) z := by
  have idd := hasDerivAt_id' z
  have hn : HasDerivAt (fun t => num q t a w)
      (2*q.P z*a^2 + 2*a*(q.p*1*w - q.u*1)) z := by
    exact (((((hm z).mul_const (a^2)).fun_add
      (((((idd.const_mul q.p).add_const q.x).mul_const w).fun_sub
        ((idd.const_mul q.u).add_const q.y)).const_mul (2*a))).add_const (q.H*w^2)).sub_const
          (2*q.h*w)).add_const q.J
  have hd := (((idd.pow 2).const_add 1).const_mul (a^2)).const_add 1 |>.add_const (w^2)
  have hp : 0 < den z a w := by unfold den; positivity
  have hd' : HasDerivAt (fun t => den t a w) (a^2*(2*z)) z := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using! hd
  convert! quotient C hn hd' hp using 1
  unfold factor Z
  field_simp
  ring

theorem da (z a w : ℝ) :
    HasDerivAt (fun t => loss q C z t w) (-(A q z a w / (2*den z a w^2))) a := by
  have idd := hasDerivAt_id' a
  have hn : HasDerivAt (fun t => num q z t w)
      (q.M z*(2*a) + 2*((q.p*z+q.x)*w-(q.u*z+q.y))) a := by
    have h := (((((idd.pow 2).const_mul (q.M z)).fun_add
      ((idd.const_mul 2).mul_const ((q.p*z+q.x)*w-(q.u*z+q.y)))).add_const (q.H*w^2)).sub_const
          (2*q.h*w)).add_const q.J
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using! h
  have hd : HasDerivAt (fun t => den z t w) (2*a*(1+z^2)) a := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
      ((((idd.pow 2).mul_const (1+z^2)).const_add 1).add_const (w^2))
  have hp : 0 < den z a w := by unfold den; positivity
  convert! quotient C hn hd hp using 1
  unfold A
  field_simp
  ring

theorem dw (z a w : ℝ) :
    HasDerivAt (fun t => loss q C z a t) (-(W q z a w / (2*den z a w^2))) w := by
  have idd := hasDerivAt_id' w
  have hn : HasDerivAt (fun t => num q z a t)
      (2*a*(q.p*z+q.x) + q.H*(2*w) - 2*q.h) w := by
    have h := ((((((idd.const_mul (q.p*z+q.x)).sub_const (q.u*z+q.y)).const_mul
      (2*a)).const_add (q.M z*a^2)).fun_add ((idd.pow 2).const_mul q.H)).fun_sub
      (idd.const_mul (2*q.h))).add_const q.J
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using! h
  have hd : HasDerivAt (fun t => den z a t) (2*w) w := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
      ((idd.pow 2).const_add (1+a^2*(1+z^2)))
  have hp : 0 < den z a w := by unfold den; positivity
  convert! quotient C hn hd hp using 1
  unfold W
  field_simp
  ring

/-- The three scalar equations of Euclidean gradient flow give the
certificate required by the forward-invariance proof. -/
def certificate (hm : ∀ t, HasDerivAt q.M (2*q.P t) t) (b : intervals q)
    {z a w : ℝ → ℝ}
    (flow : ∀ t ≥ (0:ℝ),
      HasDerivAt z (-deriv (fun u => loss q C u (a t) (w t)) (z t)) t ∧
      HasDerivAt a (-deriv (fun u => loss q C (z t) u (w t)) (a t)) t ∧
      HasDerivAt w (-deriv (fun u => loss q C (z t) (a t) u) (w t)) t) :
    Certificate z a w := by
  refine BoolQGradient.certificate q b (fun t ht => ?_)
  have h := flow t ht
  rw [(dz q C hm _ _ _).deriv,(da q C _ _ _).deriv,(dw q C _ _ _).deriv,
    neg_neg,neg_neg,neg_neg] at h
  exact h

/-- Every Euclidean gradient-flow trajectory of the explicit loss
from the union stays there and eventually remains in the second region. -/
theorem entry (hm : ∀ t, HasDerivAt q.M (2*q.P t) t) (b : intervals q)
    {z a w : ℝ → ℝ}
    (flow : ∀ t ≥ (0:ℝ),
      HasDerivAt z (-deriv (fun u => loss q C u (a t) (w t)) (z t)) t ∧
      HasDerivAt a (-deriv (fun u => loss q C (z t) u (w t)) (a t)) t ∧
      HasDerivAt w (-deriv (fun u => loss q C (z t) (a t) u) (w t)) t)
    (init : box (z 0) (a 0) (w 0) ∨ tail (z 0) (a 0) (w 0)) :
    (∀ t, 0 ≤ t → box (z t) (a t) (w t) ∨ tail (z t) (a t) (w t)) ∧
    ∃ s ≥ (0:ℝ), ∀ t ≥ s, tail (z t) (a t) (w t) :=
  BoolQ.entry (certificate q C hm b flow) init

end Divergence.BoolQLoss
