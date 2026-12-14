import Divergence.NumProfiles

/-! Moment identities on the overlapping fixed and swapped charts.
Swapping the two features uses the angle π/2 - arctan z. Its negative
derivative accounts for the sign reversal at the upper endpoint. -/

open Real Set
noncomputable section
namespace Divergence.NumCharts
open Num NumReal NumProfiles BoolQAngular

/-- The nonlinear row error has the same linear scale as the row score. -/
theorem row (x y z : ℝ) :
    value x y z = (1+z^2)*ang x y (arctan z) := by
  let a := arctan z
  let c := cos a
  have ss : sin a = z*c := by
    unfold c a
    rw [sin_arctan,cos_arctan,mul_one_div]
  have hc : c^2 = 1/(1+z^2) := cos_sq_arctan z
  have co : component x y a = c * response x y z := by
    unfold component
    rw [ss]
    unfold response c
    ring
  have left : sin a * component x y a = z * t x y z := by
    rw [ss,co,t,show z*c*(c*response x y z) = z*c^2*response x y z by ring,hc]
    ring
  have right : cos a * component x y a = t x y z := by
    rw [co,t]
    change c*(c*response x y z) = _
    rw [← mul_assoc,← sq c]
    rw [hc]
    ring
  have err' : component x y a - sin a*tanh (sin a*component x y a) -
      cos a*tanh (cos a*component x y a) = c * err x y z := by
    rw [left,right,ss,co,err]
    unfold c
    ring
  change value x y z = (1+z^2)*ang x y a
  unfold ang
  dsimp only
  rw [err',co,mul_pow,mul_pow,← mul_sub,← mul_assoc,hc,mul_div_cancel₀ _ (by positivity)]
  simp [value]

theorem swap (x y u : ℝ) : ang x y (π/2-u) = ang y x u := by
  have e : component x y (π/2-u) = component y x u := by
    rw [component,component,sin_pi_div_two_sub,cos_pi_div_two_sub,add_comm]
  simp only [ang,e,sin_pi_div_two_sub,cos_pi_div_two_sub]
  ring

private theorem scaled (xs : Rows) (d : ℝ) (f g : Row → ℝ) (h : ∀ a, f a = d*g a) :
    mean xs f = d*mean xs g := by
  have e : (xs.map f).sum = d*(xs.map g).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,h,ih,mul_add]
  unfold mean
  rw [e,mul_div_assoc]

theorem chart (xs : Rows) (z : ℝ) : M xs false z = (1+z^2)*m xs (arctan z) :=
  scaled xs _ _ _ fun _ => row _ _ z

theorem swapped (xs : Rows) (z : ℝ) : M xs true z = (1+z^2)*m xs (π/2 - arctan z) := by
  unfold M m
  apply scaled
  intro a
  rw [swap]
  exact row _ _ _

theorem fixed_value (xs : Rows) (z : ℝ) :
    M xs false z/(1+z^2) = m xs (arctan z) := by
  rw [chart,mul_div_cancel_left₀ _ (by positivity)]

theorem swapped_value (xs : Rows) (z : ℝ) :
    M xs true z/(1+z^2) = m xs (π/2 - arctan z) := by
  rw [swapped,mul_div_cancel_left₀ _ (by positivity)]

private theorem derivative (xs : Rows) {s : Bool} (f : ℝ → ℝ) (z σ : ℝ)
    (df : HasDerivAt f (σ/(1+z^2)) z)
    (e : ∀ t, M xs s t = (1+t^2)*m xs (f t)) :
    P xs s z - z * (M xs s z / (1+z^2)) = σ * b xs (f z) := by
  have dr : HasDerivAt (fun t : ℝ => 1+t^2) (2*z) z := by
    simpa using! (((hasDerivAt_id' z).pow 2).const_add 1)
  have dm := (deriv_m xs (f z)).comp z df
  have h := dr.fun_mul dm
  have eq := (deriv_M xs s z).unique (h.congr_of_eventuallyEq (Filter.Eventually.of_forall e))
  have hp : 0 < 1+z^2 := by positivity
  have term : (1+z^2) * (2*b xs (f z)*(σ/(1+z^2))) = 2*σ*b xs (f z) := by
    field_simp
  rw [Function.comp_apply,term] at eq
  rw [e,mul_div_cancel_left₀ _ hp.ne']
  linarith

theorem fixed_derivative (xs : Rows) (z : ℝ) :
    P xs false z - z*(M xs false z/(1+z^2)) = b xs (arctan z) := by
  simpa only [one_mul] using derivative xs arctan z 1 (hasDerivAt_arctan z) (chart xs)

theorem swapped_derivative (xs : Rows) (z : ℝ) :
    P xs true z - z*(M xs true z/(1+z^2)) = -b xs (π/2-arctan z) := by
  have hf : HasDerivAt (fun t => π/2-arctan t) (-1/(1+z^2)) z := by
    rw [neg_div]
    exact (hasDerivAt_arctan z).const_sub _
  simpa only [neg_one_mul] using derivative xs _ z (-1) hf (swapped xs)

/-- Coverage including the midpoint π/4 and the angle π/2 absent from
the first chart. -/
theorem coverage {u : ℝ} (hu : u ∈ Icc left right) :
    (∃ z ∈ Icc (0.09:ℝ) 1, u = arctan z) ∨
    (∃ z ∈ Icc (-1:ℝ) 1, u = π/2 - arctan z) := by
  rcases le_total u (π/4) with h|h
  · have l := (arctan_mem_Ioo 0.09).1.trans_le hu.1
    have e := arctan_tan l (show u < π/2 by linarith [pi_pos])
    refine Or.inl ⟨tan u,⟨?_,?_⟩,e.symm⟩
    · rw [← arctan_le_arctan_iff,e]
      exact hu.1
    · rw [← arctan_le_arctan_iff,e,arctan_one]
      exact h
  · have h' : u ≤ 3*π/4 := hu.2
    have e := arctan_tan (show -(π/2) < π/2-u by linarith [pi_pos])
      (by linarith [pi_pos])
    refine Or.inr ⟨tan (π/2-u),⟨?_,?_⟩,?_⟩
    · rw [← arctan_le_arctan_iff,e,arctan_neg,arctan_one]
      linarith
    · rw [← arctan_le_arctan_iff,e,arctan_one]
      linarith
    · rw [e]
      ring

theorem lower (xs : Rows)
    (fixed : ∀ z ∈ Icc (0.09:ℝ) 1, 0.55 < M xs false z / (1+z^2))
    (other : ∀ z ∈ Icc (-1:ℝ) 1, 0.55 < M xs true z / (1+z^2)) :
    ∀ u ∈ Icc left right, 0.55 < m xs u := by
  intro u hu
  rcases coverage hu with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
  · exact (fixed z hz).trans_eq (fixed_value xs z)
  · exact (other z hz).trans_eq (swapped_value xs z)

theorem endpoints (xs : Rows)
    (hl : 0.080 < P xs false 0.09 - 0.09*(M xs false 0.09/(1+0.09^2)))
    (hr : 0.270 < P xs true (-1) - (-1)*(M xs true (-1)/(1+(-1)^2))) :
    0.080 < b xs left ∧ b xs right < -0.270 := by
  rw [fixed_derivative] at hl
  rw [swapped_derivative,arctan_neg,arctan_one,show π/2- -(π/4) = right by unfold right; ring] at hr
  exact ⟨hl,by linarith⟩

end Divergence.NumCharts
