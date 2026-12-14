import Divergence.BoolQField
import Divergence.BoolQEnd

/-! The Euclidean field for the four-coordinate reconstruction loss.
The numerical hypotheses are bounds on the moment functions and on
the five polynomial expressions on the first region. -/
open Set Filter Topology
noncomputable section
namespace Divergence.BoolQGradient
open Divergence.BoolQ Divergence.BoolQField

structure Profile where
  p : ℝ
  u : ℝ
  x : ℝ
  y : ℝ
  H : ℝ
  h : ℝ
  J : ℝ
  M : ℝ → ℝ
  P : ℝ → ℝ
  c : Constants p u x y H h J
  cm : Continuous M
  cp : Continuous P
  top : ∀ z ≥ 0.70, M z ≤ 1.32*(1+z^2)
  atM : 1.16896769 ≤ M 0.70 ∧ M 0.70 ≤ 1.16896770
  atP : 0.84435394 ≤ P 0.70 ∧ P 0.70 ≤ 0.84435395

variable (q : Profile)
def num (z a w : ℝ) := q.M z*a^2+2*a*((q.p*z+q.x)*w-(q.u*z+q.y))+q.H*w^2-2*q.h*w+q.J
def Z (z a w : ℝ) := (q.P z*a+(q.p*w-q.u))*den z a w - z*a*num q z a w
def A (z a w : ℝ) := (q.M z*a+(q.p*z+q.x)*w-(q.u*z+q.y))*den z a w - (1+z^2)*a*num q z a w
def W (z a w : ℝ) := ((q.p*z+q.x)*a+q.H*w-q.h)*den z a w - w*num q z a w
def factor (z a w : ℝ) := Z q z a w / (2*den z a w^2)

def intervals : Prop := ∀ z a w, box z a w →
  0.427 ≤ Z q z a w ∧
  (a = 0.740 - 0.700*z → 0.037 < A q z a w + 0.700*a*Z q z a w) ∧
  (a = 0.640 + 0.750*z → 0.354 < 0.750*a*Z q z a w - A q z a w) ∧
  (w = 0.665 + 0.480*z → 0.033 < W q z a w - 0.480*a*Z q z a w) ∧
  (w = 0.610 + 2.200*z → 0.419 < 2.200*a*Z q z a w - W q z a w)

theorem positive (z a w : ℝ) : 0 < 2*den z a w^2 := by unfold den; positivity

theorem signs {z a w : ℝ} (reg : tail z a w) :
    (a = 0 → 0 < A q z a w) ∧ (w = 1 → 0 < W q z a w) ∧
    (z = 0.70 → 0 < Z q z a w) := by
  let r := Real.sqrt (1+z^2)
  have hr : 0 < r := by unfold r; positivity
  have sq : r^2 = 1+z^2 := Real.sq_sqrt (by positivity)
  let k := (q.p*z+q.x)/r
  let g := (q.u*z+q.y)/r
  let m := q.M z / (1+z^2)
  have hk : r*k = q.p*z+q.x := mul_div_cancel₀ _ hr.ne'
  have hg : r*g = q.u*z+q.y := mul_div_cancel₀ _ hr.ne'
  have hm : m ≤ 1.32 := (div_le_iff₀ (by positivity : 0 < 1+z^2)).mpr (q.top z reg.1)
  obtain ⟨l,b⟩ := tail_signs q.c reg hr sq hk hg hm
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · subst a
    simpa [A] using l
  · subst w
    have mm : q.M z = m*r^2 := by rw [sq]; exact (div_mul_cancel₀ _ (by positivity)).symm
    convert! b using 1
    unfold W num den
    rw [← hk,← hg,← sq,mm]
    ring
  · subst z
    exact side q.c reg.2.1 reg.2.2 q.atM q.atP

variable {z a w : ℝ → ℝ}

/-- Conversion from the scaled field and the interval inequalities
to the hypotheses used in the invariant region proof. -/
def certificate (b : intervals q)
    (flow : ∀ t ≥ (0:ℝ), HasDerivAt z (a t*factor q (z t) (a t) (w t)) t ∧
      HasDerivAt a (A q (z t) (a t) (w t) / (2*den (z t) (a t) (w t)^2)) t ∧
      HasDerivAt w (W q (z t) (a t) (w t) / (2*den (z t) (a t) (w t)^2)) t) :
    Certificate z a w where
  dz t := a t*factor q (z t) (a t) (w t)
  da t := A q (z t) (a t) (w t) / (2*den (z t) (a t) (w t)^2)
  dw t := W q (z t) (a t) (w t) / (2*den (z t) (a t) (w t)^2)
  factor t := factor q (z t) (a t) (w t)
  c := 1/2000
  pos := by norm_num
  derivs := flow
  near := by
    intro t ht
    obtain ⟨v,e,h⟩ := flow t ht
    have cz := v.continuousAt
    have ca := e.continuousAt
    have cw := h.continuousAt
    have cm := q.cm
    have cp := q.cp
    refine ⟨ContinuousAt.div ?_ ?_ (positive _ _ _).ne',rfl⟩
    · unfold Z num den
      fun_prop
    · unfold den
      fun_prop
  onTail := by
    intro t ht reg
    obtain ⟨u,v,i⟩ := signs q reg
    exact ⟨fun e => div_pos (u e) (positive _ _ _),fun e => div_pos (v e) (positive _ _ _),
      fun e => div_pos (i e) (positive _ _ _)⟩
  onBox := by
    intro t _ h
    obtain ⟨l,la,ua,lw,uw⟩ := b _ _ _ h
    have ha : 0 ≤ a t := by linarith [h.2.1,h.2.2.1]
    have hp := (positive (z t) (a t) (w t)).ne'
    apply box_signs h
    · unfold factor
      rw [mul_left_comm,mul_div_cancel₀ _ hp,mul_comm]
      exact mul_le_mul_of_nonneg_left l ha
    all_goals
      intro e
      unfold factor
      have hn : 0 < den (z t) (a t) (w t) := by unfold den; positivity
      first
      | (convert! la e using 1; field_simp)
      | (convert! ua e using 1; field_simp)
      | (convert! lw e using 1; field_simp)
      | (convert! uw e using 1; field_simp)

end Divergence.BoolQGradient
