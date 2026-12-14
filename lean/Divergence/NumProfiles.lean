import Divergence.NumReal
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smooth empirical moments and their exact derivatives. The proofs
apply to either ordering of the two feature coordinates, row by row and
then after taking the finite-sample mean. -/

open Real
noncomputable section
namespace Divergence.NumProfiles
open Num NumReal

theorem smooth_tanh : ContDiff ℝ 2 tanh := by
  rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh]
  exact contDiff_sinh.div contDiff_cosh fun x => (cosh_pos x).ne'

theorem deriv_tanh (u : ℝ) : HasDerivAt tanh (1 - tanh u ^ 2) u := by
  have h := (hasDerivAt_sinh u).div (hasDerivAt_cosh u) (cosh_pos u).ne'
  rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh]
  convert! h using 1
  rw [Pi.div_apply]
  have pos := cosh_pos u
  field_simp

private theorem smooth_value (x y : ℝ) : ContDiff ℝ 2 (value x y) := by
  have h : ContDiff ℝ 2 (response x y) := (contDiff_id.mul contDiff_const).add contDiff_const
  have d : ContDiff ℝ 2 (t x y) := h.div (contDiff_const.add (contDiff_id.pow 2))
    (fun z => by simp; positivity)
  have e : ContDiff ℝ 2 (err x y) :=
    (h.sub (contDiff_id.mul (smooth_tanh.comp (contDiff_id.mul d)))).sub (smooth_tanh.comp d)
  exact (h.pow 2).sub (e.pow 2)

private theorem smooth_ang (x y : ℝ) : ContDiff ℝ 2 (ang x y) := by
  have h : ContDiff ℝ 2 (component x y) :=
    (contDiff_const.mul contDiff_sin).add (contDiff_const.mul contDiff_cos)
  have d := (h.sub (contDiff_sin.mul (smooth_tanh.comp (contDiff_sin.mul h)))).sub
    (contDiff_cos.mul (smooth_tanh.comp (contDiff_cos.mul h)))
  exact (h.pow 2).sub (d.pow 2)

private theorem smooth_mean (xs : Rows) (f : Row → ℝ → ℝ)
    (h : ∀ a, ContDiff ℝ 2 (f a)) :
    ContDiff ℝ 2 (fun z => mean xs fun a => f a z) := by
  have s : ContDiff ℝ 2 (fun z => (xs.map (fun a => f a z)).sum) := by
    induction xs with
    | nil => simpa only [List.map_nil,List.sum_nil] using!
        (contDiff_const (n := 2) (𝕜 := ℝ) (c := (0:ℝ)) (E := ℝ))
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (h a).add ih
  exact s.div_const _

theorem smooth_m (xs : Rows) : ContDiff ℝ 2 (m xs) :=
  smooth_mean xs (fun a => ang (X a) (Y a)) (fun _ => smooth_ang _ _)

theorem smooth_M (xs : Rows) (s : Bool) : ContDiff ℝ 2 (M xs s) :=
  smooth_mean xs (fun a => value (first s a) (second s a)) (fun _ => smooth_value _ _)

theorem periodic (xs : Rows) : Function.Periodic (m xs) (2*π) := by
  intro u
  simp only [m,ang,component,sin_add_two_pi,cos_add_two_pi]

/-- Half of the derivative of m equals the function b used in the
angular equation, including at the missing point of a fixed chart. -/
theorem deriv_m (xs : Rows) (u : ℝ) : HasDerivAt (m xs) (2*b xs u) u := by
  rw [b,mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  exact ((smooth_m xs).differentiable (by decide) u).hasDerivAt

theorem smooth_b (xs : Rows) : ContDiff ℝ 1 (b xs) := by
  have h : ContDiff ℝ (1+1) (m xs) := smooth_m xs
  exact h.deriv'.div_const _

theorem continuous_b (xs : Rows) : Continuous (b xs) := (smooth_b xs).continuous

theorem deriv_t (x y z : ℝ) : HasDerivAt (t x y) (dt x y z) z := by
  have dn : HasDerivAt (response x y) x z := by
    simpa only [one_mul] using! (((hasDerivAt_id' z).mul_const x).add_const y)
  have dd : HasDerivAt (fun t : ℝ => 1+t^2) (2*z) z := by
    simpa using! (((hasDerivAt_id' z).pow 2).const_add 1)
  have hp : 0 < 1+z^2 := by positivity
  convert! dn.div dd hp.ne' using 1
  unfold dt t
  field_simp

theorem deriv_err (x y z : ℝ) : HasDerivAt (err x y) (derr x y z) z := by
  have dn : HasDerivAt (response x y) x z := by
    simpa only [one_mul] using! (((hasDerivAt_id' z).mul_const x).add_const y)
  have dh := deriv_t x y z
  have du := (hasDerivAt_id' z).fun_mul dh
  have dv := (deriv_tanh _).comp z du
  have dw := (deriv_tanh _).comp z dh
  convert! (dn.fun_sub ((hasDerivAt_id' z).fun_mul dv)).fun_sub dw using 1
  simp only [derr,Function.comp_def]
  ring

theorem deriv_value (x y z : ℝ) : HasDerivAt (value x y) (2 * half x y z) z := by
  have dn : HasDerivAt (response x y) x z := by
    simpa only [one_mul] using! (((hasDerivAt_id' z).mul_const x).add_const y)
  convert! (dn.pow 2).fun_sub ((deriv_err x y z).pow 2) using 1
  simp only [half,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

/-- The real moment M has derivative twice the empirical quantity
enclosed by the interval computation. -/
theorem deriv_M (xs : Rows) (s : Bool) (z : ℝ) :
    HasDerivAt (M xs s) (2*P xs s z) z := by
  let f := fun a => value (first s a) (second s a)
  let d := fun a => half (first s a) (second s a) z
  have h : HasDerivAt (fun u => (xs.map (fun a => f a u)).sum)
      (2*(xs.map d).sum) z := by
    induction xs with
    | nil =>
      simp only [List.map_nil,List.sum_nil,mul_zero]
      exact hasDerivAt_const _ _
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons,mul_add]
      exact (deriv_value _ _ _).fun_add ih
  rw [P,mean,← mul_div_assoc]
  exact h.div_const _

theorem smooth_P (xs : Rows) (s : Bool) : ContDiff ℝ 1 (P xs s) := by
  have h : ContDiff ℝ (1+1) (M xs s) := smooth_M xs s
  have e : P xs s = (fun z => deriv (M xs s) z / 2) := by
    funext z
    rw [(deriv_M xs s z).deriv]
    ring
  rw [e]
  exact h.deriv'.div_const _

end Divergence.NumProfiles
