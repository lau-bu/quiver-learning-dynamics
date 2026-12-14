import Divergence.BoolQLoss

/-! Normalized root components of the BoolQ loss. The formulas agree
with the Euclidean flow after multiplication by the pivot. Both are
polynomials in normalized coordinates, also defined at the missing face. -/

open Real
noncomputable section
namespace Divergence.BoolQRoot
open BoolQ BoolQField BoolQGradient BoolQLoss

variable (q : Profile)

/-- Negative gradient in the pivot direction. -/
def D (m k g α β d : ℝ) :=
  -(d*((m-q.J)*α^2 + (q.H-q.J)*β^2 + 2*k*α*β) +
    (g*α + q.h*β)*(α^2 + β^2 - d^2))/2

/-- Negative gradient in the reflected framing direction. -/
def B (m k g α β d : ℝ) :=
  (k*α + q.H*β - q.h*d -
    β*(m*α^2 + 2*α*(k*β-g*d) + q.H*β^2 - 2*q.h*β*d + q.J*d^2))/2

/-- On the closed normalized region the two polynomial expressions
supply the signs required for divergence, even at d = 0. -/
theorem signs {m k g α β d : ℝ}
    (hd : 0 ≤ d) (hb : d ≤ β) (ha : 0 ≤ α) (hu : α^2 + β^2 + d^2 = 1)
    (hk : 0.33 ≤ k) (hg : 0.19 ≤ g) (hm : 0.55 ≤ m) :
    BoolQEnd.Signs d β (D q m k g α β d) (B q m k g α β d) := by
  refine ⟨α,k,g,q.h,m-q.J,q.H-q.J,hd,hb,ha,hu,hk,hg,?_,?_,?_,?_,?_⟩
  · linarith [q.c.cross.1]
  · linarith [q.c.last.2]
  · linarith [q.c.first.1,q.c.last.2]
  · unfold D
    ring
  · intro e b
    have h : α = 1 := by nlinarith
    simp [B,e,b,h]

variable {z a w r k g m d : ℝ}

set_option maxHeartbeats 1000000 in
/-- The sum aA + wW cancels the terms from differentiating the
denominator and equals the rescaled normal drift. -/
theorem energy (hr : r^2 = 1 + z^2) (hk : r*k = q.p*z+q.x)
    (hg : r*g = q.u*z+q.y) (hm : r^2*m = q.M z) :
    -2*d*D q m k g (d*a*r) (d*w) d =
      d^4 * (a*A q z a w + w*W q z a w) := by
  unfold D A W den num
  rw [← hk,← hg,← hr,← hm]
  ring

set_option maxHeartbeats 1000000 in
/-- The signed framing component involves the same normalization,
with a factor of one half in the loss gradient. -/
theorem framing (hk : r*k = q.p*z+q.x) (hg : r*g = q.u*z+q.y)
    (hm : r^2*m = q.M z) (hd : d^2 * den z a w = 1) :
    d*B q m k g (d*a*r) (d*w) d = d^4 * W q z a w / 2 := by
  have e := congrArg (fun t => t * d^2 * ((q.p*z+q.x)*a + q.H*w-q.h)) hd
  unfold B W num
  rw [← hk,← hg,← hm]
  rw [← hk] at e
  linarith only [e]

/-- Algebraic form of the two identities for arbitrary finite coordinates. -/
theorem identities (hr : r^2 = 1 + z^2) (hk : r*k = q.p*z+q.x)
    (hg : r*g = q.u*z+q.y) (hm : r^2*m = q.M z) (hd : d^2 * den z a w = 1) :
    2*a*(A q z a w / (2*den z a w^2)) + 2*w*(W q z a w / (2*den z a w^2)) =
      -2*d*D q m k g (d*a*r) (d*w) d ∧
    W q z a w / (2*den z a w^2) = d * B q m k g (d*a*r) (d*w) d := by
  have h : 0 < den z a w := by unfold den; positivity
  have e : d^4 = 1 / den z a w ^ 2 := by
    rw [eq_div_iff (by positivity)]
    calc
      _ = (d^2 * den z a w)^2 := by ring
      _ = 1 := by rw [hd,one_pow]
  rw [energy q hr hk hg hm,framing q hk hg hm hd,e]
  constructor <;> ring

/-- The normalized variables in Appendix A transform the exact Euclidean
gradient derivatives of BoolQLoss.loss into the root velocity identities.
The argument holds everywhere in the chart, in particular throughout T. -/
theorem velocities (C : ℝ) {z a w : ℝ → ℝ}
    (flow : ∀ t ≥ (0:ℝ),
      HasDerivAt z (-deriv (fun u => loss q C u (a t) (w t)) (z t)) t ∧
      HasDerivAt a (-deriv (fun u => loss q C (z t) u (w t)) (a t)) t ∧
      HasDerivAt w (-deriv (fun u => loss q C (z t) (a t) u) (w t)) t)
    {t d : ℝ} (ht : 0 ≤ t) (hd : d^2 * den (z t) (a t) (w t) = 1) :
    let r := √(1+z t^2)
    let m := q.M (z t)/(1+z t^2)
    let k := (q.p*z t+q.x)/r
    let g := (q.u*z t+q.y)/r
    let α := d*a t*r
    let β := d*w t
    HasDerivAt (fun u => a u^2 + w u^2) (-2*d*D q m k g α β d) t ∧
    HasDerivAt w (d*B q m k g α β d) t := by
  intro r m k g α β
  have hp : 0 < r := by unfold r; positivity
  have hr : r^2 = 1 + z t^2 := sq_sqrt (by positivity)
  have hk : r*k = q.p*z t+q.x := mul_div_cancel₀ _ hp.ne'
  have hg : r*g = q.u*z t+q.y := mul_div_cancel₀ _ hp.ne'
  have hm : r^2*m = q.M (z t) := by
    rw [hr]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨v,b⟩ := identities q hr hk hg hm hd
  obtain ⟨_,ha,hw⟩ := flow t ht
  rw [(da q C _ _ _).deriv,neg_neg] at ha
  rw [(dw q C _ _ _).deriv,neg_neg] at hw
  unfold α β
  rw [← v,← b]
  exact ⟨by simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using!
    (ha.pow 2).fun_add (hw.pow 2),hw⟩

end Divergence.BoolQRoot
