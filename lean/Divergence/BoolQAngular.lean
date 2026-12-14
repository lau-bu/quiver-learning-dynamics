import Divergence.BoolQPath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! BoolQ compact flow in the positive chart. The numerical inputs are
the coefficient windows and the three interval estimates for m and its
angular derivative. The angular and affine face tests are derived below. -/

open Set Real
noncomputable section
namespace Divergence.BoolQAngular
open BoolQPath

def left := arctan 0.09
def right := 3*π/4

/-- Input bounds in Appendix A. The functions m and b represent the
profile and half its derivative with respect to the child angle. -/
structure Arc where
  p : ℝ
  q : ℝ
  u : ℝ
  v : ℝ
  H : ℝ
  h : ℝ
  J : ℝ
  m : ℝ → ℝ
  b : ℝ → ℝ
  hp : p ∈ Icc 0.511628 0.511630
  hq : q ∈ Icc 0.054737 0.054739
  hu : u ∈ Icc 0.199888 0.199890
  hv : v ∈ Icc 0.196771 0.196773
  hH : H ∈ Icc 1.176093 1.176095
  hh : h ∈ Icc 0.470550 0.470552
  hJ : J ∈ Icc 0.907433 0.907435
  low : ∀ θ ∈ Icc left right, 0.55 < m θ
  bl : 0.080 < b left
  br : b right < -0.270

variable (c : Arc)

def k (θ : ℝ) := c.p * sin θ + c.q * cos θ
def g (θ : ℝ) := c.u * sin θ + c.v * cos θ
def dk (θ : ℝ) := c.p * cos θ - c.q * sin θ
def dg (θ : ℝ) := c.u * cos θ - c.v * sin θ

def factor (θ s w : ℝ) :=
  (c.b θ * s + dk c θ * w - dg c θ) / (2*(1+2*s^2+w^2))

def ds (θ s w : ℝ) :=
  ((c.m θ - c.J)*s + k c θ*w - g c θ + s*(g c θ*s + c.h*w))/2

def dw (θ s w : ℝ) :=
  ((c.H - c.J)*w + k c θ*s - c.h + w*(g c θ*s + c.h*w))/2

/-- Both recorded initial states in BoolQ.recorded satisfy the compact
corridor bounds when converted from the Euclidean coordinates. -/
theorem initial {z a w : ℝ} (h : BoolQ.init z a w) :
    corridor left right (arctan z) (a*√(1+z^2)) w := by
  obtain ⟨hz,ha,hw,hs⟩ := h
  have hr : 1 ≤ √(1+z^2) := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 1+z^2),sqrt_nonneg (1+z^2),sq_nonneg z]
  refine ⟨arctan_mono hz.le,?_,by positivity,hw.le,?_⟩
  · unfold right
    linarith [arctan_lt_pi_div_two z,Real.pi_pos]
  · nlinarith

private theorem right_values :
    0.7 < sin right ∧ cos right = -sin right ∧ sin right = √2 / 2 := by
  rw [show right = π - π/4 by unfold right; ring,sin_pi_sub,cos_pi_sub,
    sin_pi_div_four,cos_pi_div_four]
  exact ⟨by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2],rfl,rfl⟩

private theorem trig {θ : ℝ} (h : θ ∈ Icc left right) :
    (0.0896 ≤ sin θ ∧ 0 ≤ cos θ) ∨ (0.7 < sin θ ∧ -sin θ ≤ cos θ) := by
  rcases le_total θ (π/2) with he|he
  · have le := (arctan_mem_Ioo 0.09).1
    refine Or.inl ⟨?_,cos_nonneg_of_mem_Icc ⟨le.le.trans h.1,he⟩⟩
    apply le_trans _ (sin_le_sin_of_le_of_le_pi_div_two le.le he h.1)
    rw [sin_arctan,le_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ 1+0.09^2),
      sqrt_nonneg (1+0.09^2)]
  · have hs : sin right ≤ sin θ := by
      rw [← sin_pi_sub θ,right_values.2.2,← sin_pi_div_four]
      apply sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      unfold right at h
      linarith [h.2]
    have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ θ)
      (by unfold right; linarith [Real.pi_pos] : right ≤ π) h.2
    rw [right_values.2.1] at hc
    exact Or.inr ⟨right_values.1.trans_le hs,by linarith⟩

set_option maxHeartbeats 750000 in
/-- Uniform bounds for both cross terms on the entire arc. -/
theorem bounds {θ : ℝ} (h : θ ∈ Icc left right) :
    0.10 < k c θ ∧ 0 < g c θ ∧ g c θ ≤ 0.175 + 0.4*k c θ := by
  have hp := c.hp
  have hq := c.hq
  have hu := c.hu
  have hv := c.hv
  rcases hp with ⟨p1,p2⟩
  rcases hq with ⟨q1,q2⟩
  rcases hu with ⟨u1,u2⟩
  rcases hv with ⟨v1,v2⟩
  unfold k g
  have h0 : 0 < sin θ := by rcases trig h with e|e <;> linarith [e.1]
  have upper : c.u * sin θ + c.v * cos θ ≤
      0.175 + 0.4 * (c.p * sin θ + c.q * cos θ) := by
    linarith [mul_nonpos_of_nonpos_of_nonneg (show c.u - 0.4*c.p ≤ 0 by linarith) h0.le,
      mul_le_of_le_one_right (show 0 ≤ c.v - 0.4*c.q by linarith) (cos_le_one θ)]
  rcases trig h with ⟨hs,hc⟩|⟨hs,hc⟩
  · refine ⟨?_,?_,upper⟩
    · have h1 : 1 - sin θ ^ 2 ≤ cos θ := by
        nlinarith [sin_sq_add_cos_sq θ,cos_le_one θ]
      linarith [mul_le_mul_of_nonneg_right p1 h0.le,
        mul_le_mul_of_nonneg_right q1 hc,
        mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (sin_le_one θ))]
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h0)
        (mul_nonneg (by linarith) hc)
  · exact ⟨by linarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ c.q),
        mul_le_mul_of_nonneg_right (show 0.45 ≤ c.p-c.q by linarith) h0.le],
      by linarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ c.v),
        mul_pos (show 0 < c.u-c.v by linarith) h0],upper⟩

/-- At the two angular endpoints the factor multiplying s is strictly
inward, including the case s = 0. -/
theorem endpoints {s w : ℝ} (hs : 0 ≤ s) (hw : 0.715 ≤ w) :
    0 < factor c left s w ∧ factor c right s w < 0 := by
  obtain ⟨p1,p2⟩ := c.hp
  obtain ⟨q1,q2⟩ := c.hq
  obtain ⟨u1,u2⟩ := c.hu
  obtain ⟨v1,v2⟩ := c.hv
  unfold factor dk dg
  constructor
  · apply div_pos _ (by positivity)
    have h : sin left = 0.09 * cos left := by
      unfold left
      rw [sin_arctan,cos_arctan,mul_one_div]
    rw [h]
    have hp : 0 < (c.p - 0.09*c.q)*w - (c.u - 0.09*c.v) := by
      linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ c.p - 0.09*c.q by linarith)]
    linarith [mul_pos hp (show 0 < cos left from cos_arctan_pos _),
      mul_nonneg (show 0 ≤ c.b left by linarith [c.bl]) hs]
  · apply div_neg_of_neg_of_pos _ (by positivity)
    rw [right_values.2.1]
    have hp : 0 < (c.p + c.q)*w - (c.u + c.v) := by
      linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ c.p + c.q by linarith)]
    linarith [mul_pos hp (show 0 < sin right by linarith [right_values.1]),
      mul_nonpos_of_nonpos_of_nonneg (show c.b right ≤ 0 by linarith [c.br]) hs]

/-- On the oblique boundary the common radial term reduces to
1.01 times its linear factor. The bound for g enters with negative sign. -/
theorem oblique {θ s w : ℝ} (h : θ ∈ Icc left right)
    (hs : 0 ≤ s) (hw : 0.715 ≤ w) (he : s + 0.46*w = 1.01) :
    0.003 < 2*(ds c θ s w + 0.46*dw c θ s w) := by
  obtain ⟨hk,_,hg⟩ := bounds c h
  have hl : -0.358 ≤ c.m θ - c.J := by linarith [c.low θ h,c.hJ.2]
  have hj : 0.268 ≤ c.H - c.J := by linarith [c.hH.1,c.hJ.2]
  have hh : 0.47 ≤ c.h := by linarith [c.hh.1]
  have eq := congrArg (fun x => x * (g c θ*s + c.h*w)) he
  have h1 := mul_le_mul_of_nonneg_right hl hs
  have h2 := mul_le_mul_of_nonneg_right hj (by linarith : 0 ≤ w)
  have h3 := mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ 1.01*w-0.46)
  have h4 := mul_le_mul_of_nonpos_right hg (by linarith : 1.01*s-1 ≤ 0)
  have h5 := mul_le_mul_of_nonneg_right hk.le
    (by linarith : 0 ≤ w + 0.46*s + 0.4*(1.01*s-1))
  unfold ds dw
  linarith only [h1,h2,h3,h4,h5,eq,he,hw,hs]

/-- Both lower estimates for the w velocity needed in the time bound. -/
theorem growth {θ s w : ℝ} (h : θ ∈ Icc left right) (hs : 0 ≤ s)
    (hw : 0.715 ≤ w) (he : 1.01 ≤ s + 0.46*w) :
    (w ≤ 1 → 0.016 ≤ 2*dw c θ s w) ∧
      (1 ≤ w → 0.268*w + 0.47*(w^2-1) ≤ 2*dw c θ s w) := by
  obtain ⟨hk,hg,_⟩ := bounds c h
  have h0 : 0 ≤ w := by linarith
  have h1 := mul_le_mul_of_nonneg_right (show 0.268 ≤ c.H - c.J by
    linarith [c.hH.1,c.hJ.2]) h0
  have h2 := mul_le_mul_of_nonneg_right hk.le hs
  have h3 := mul_nonneg h0 (mul_nonneg hg.le hs)
  unfold dw
  constructor
  · intro h4
    have h5 := mul_le_mul_of_nonpos_right (show c.h ≤ 0.471 by linarith [c.hh.2])
      (show w^2 - 1 ≤ 0 by nlinarith)
    have h6 : 0.715^2 ≤ w^2 := by nlinarith
    linarith only [h1,h2,h3,h4,h5,h6,he,hw]
  · intro h4
    have h5 := mul_le_mul_of_nonneg_right (show 0.47 ≤ c.h by linarith [c.hh.1])
      (show 0 ≤ w^2 - 1 by nlinarith)
    linarith only [h1,h2,h3,h5,hs]

/-- The complete face inequalities follow from the closed-form field
and the coefficient and profile enclosures. -/
theorem faces {θ s w : ℝ} (a : corridor left right θ s w) :
    (θ = left → 0 < factor c θ s w) ∧ (θ = right → factor c θ s w < 0) ∧
    (s = 0 → 0 < ds c θ s w) ∧
    (s + 0.46*w = 1.01 → 0 < ds c θ s w + 0.46*dw c θ s w) ∧
    (w ≤ 1 → 0.016 ≤ 2*dw c θ s w) ∧
    (1 ≤ w → 0.268*w + 0.47*(w^2-1) ≤ 2*dw c θ s w) := by
  obtain ⟨hl,hr,hs,hw,he⟩ := a
  have h : θ ∈ Icc left right := ⟨hl,hr⟩
  refine ⟨fun e => e.symm ▸ (endpoints c hs hw).1,fun e => e.symm ▸ (endpoints c hs hw).2,
    ?_,fun e => by linarith [oblique c h hs hw e],growth c h hs hw he⟩
  intro e
  subst s
  obtain ⟨hk,_,hg⟩ := bounds c h
  unfold ds
  linarith [mul_le_mul_of_nonneg_right hk.le (show 0 ≤ w-0.4 by linarith)]

/-- For a putative path remaining forever in the positive chart, the
compact ODE provides every field of BoolQPath.Angular. -/
theorem path {θ s w : ℝ → ℝ} (cb : Continuous c.b)
    (flow : ∀ t, 0 ≤ t →
      HasDerivAt θ (s t * factor c (θ t) (s t) (w t)) t ∧
      HasDerivAt s (ds c (θ t) (s t) (w t)) t ∧
      HasDerivAt w (dw c (θ t) (s t) (w t)) t) :
    Nonempty (Angular left right θ s w) := by
  refine ⟨⟨fun t => factor c (θ t) (s t) (w t),fun t => ds c (θ t) (s t) (w t),
    fun t => dw c (θ t) (s t) (w t),?_,fun _ _ h => faces c h⟩⟩
  intro t ht
  obtain ⟨dθ,ds₀,dw₀⟩ := flow t ht
  refine ⟨?_,dθ,ds₀,dw₀⟩
  have a := dθ.continuousAt
  have b := ds₀.continuousAt
  have e := dw₀.continuousAt
  have tr : Continuous (fun u : ℝ => dk c u) := by
    unfold dk
    fun_prop
  have tr' : Continuous (fun u : ℝ => dg c u) := by
    unfold dg
    fun_prop
  exact ((((cb.continuousAt.comp a).mul b).add ((tr.continuousAt.comp a).mul e)).sub
    (tr'.continuousAt.comp a)).div (continuousAt_const.mul
      ((continuousAt_const.add (continuousAt_const.mul (b.pow 2))).add (e.pow 2)))
    (by dsimp; positivity)

end Divergence.BoolQAngular
