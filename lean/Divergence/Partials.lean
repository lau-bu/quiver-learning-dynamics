import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional derivatives of the regression loss

The affine preactivations x may follow any differentiable curve.
For a direction in the affine parameters, their velocities are the
evaluations of that direction at the training samples.
-/

noncomputable section
namespace Divergence.Partials
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Regression residual with the sign convention (a,v) = ε(w,z). -/
def residual (ε : ℝ) (σ : ℝ → ℝ) (y : I → ℝ) (w z : J → ℝ) (x : I → ℝ) (i : I) :=
  (∑ j, w j * (ε * σ (ε * z j * x i))) - y i

/-- Half the sum of the squared residuals. -/
def loss (ε : ℝ) (σ : ℝ → ℝ) (y : I → ℝ) (w z : J → ℝ) (x : I → ℝ) :=
  (∑ i, residual ε σ y w z x i ^ 2) / 2

variable {ε t : ℝ} {σ : ℝ → ℝ} {w z : ℝ → J → ℝ} {x : ℝ → I → ℝ}
  {dw dz : J → ℝ} {dx : I → ℝ}


/-- Derivative of the empirical loss along a scalar curve of parameters. -/
theorem directional (hσ : Differentiable ℝ σ) (he : ε ^ 2 = 1) (y : I → ℝ)
    (hw : ∀ j, HasDerivAt (fun s => w s j) (dw j) t)
    (hz : ∀ j, HasDerivAt (fun s => z s j) (dz j) t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t) :
    HasDerivAt (fun s => loss ε σ y (w s) (z s) (x s))
      (∑ i, residual ε σ y (w t) (z t) (x t) i *
        ∑ j, (dw j * (ε * σ (ε * z t j * x t i)) +
          w t j * (deriv σ (ε * z t j * x t i) * (dz j * x t i + z t j * dx i)))) t := by
  let r := fun i s => residual ε σ y (w s) (z s) (x s) i
  let dr := fun i => ∑ j, (dw j * (ε * σ (ε * z t j * x t i)) +
    w t j * (deriv σ (ε * z t j * x t i) * (dz j * x t i + z t j * dx i)))
  have hunit (i : I) (j : J) : HasDerivAt (fun s => ε * σ (ε * z s j * x s i))
      (deriv σ (ε * z t j * x t i) * (dz j * x t i + z t j * dx i)) t := by
    have harg := ((hz j).const_mul ε).fun_mul (hx i)
    have hd := ((hσ _).hasDerivAt.comp t harg).const_mul ε
    convert! hd using 1
    calc
      _ = ε ^ 2 * (deriv σ (ε * z t j * x t i) *
            (dz j * x t i + z t j * dx i)) := by rw [he,one_mul]
      _ = _ := by ring
  have hr (i : I) : HasDerivAt (r i) (dr i) t := by
    unfold r residual dr
    apply HasDerivAt.sub_const
    exact HasDerivAt.fun_sum (fun j _ => (hw j).fun_mul (hunit i j))
  have hs (i : I) : HasDerivAt (fun s => r i s ^ 2) (2 * (r i t * dr i)) t := by
    convert! (hr i).fun_pow 2 using 1
    norm_num
    ring
  have hl := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hs i)).div_const 2
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hl
  exact hl


/-- Partial derivative with respect to a single output weight. -/
theorem output [DecidableEq J] (hσ : Differentiable ℝ σ) (he : ε ^ 2 = 1)
    (y : I → ℝ) (k : J)
    (hw : ∀ j, HasDerivAt (fun s => w s j) (if j = k then 1 else 0) t)
    (hz : ∀ j, HasDerivAt (fun s => z s j) 0 t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) 0 t) :
    HasDerivAt (fun s => loss ε σ y (w s) (z s) (x s))
      (∑ i, residual ε σ y (w t) (z t) (x t) i * (ε * σ (ε * z t k * x t i))) t := by
  have h := directional (dw := fun j => if j = k then 1 else 0) (dz := fun _ => 0)
    (dx := fun _ => 0) hσ he y hw hz hx
  simpa [ite_mul] using h

/-- Partial derivative with respect to a single input scale. -/
theorem input [DecidableEq J] (hσ : Differentiable ℝ σ) (he : ε ^ 2 = 1)
    (y : I → ℝ) (k : J)
    (hw : ∀ j, HasDerivAt (fun s => w s j) 0 t)
    (hz : ∀ j, HasDerivAt (fun s => z s j) (if j = k then 1 else 0) t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) 0 t) :
    HasDerivAt (fun s => loss ε σ y (w s) (z s) (x s))
      (w t k * ∑ i, residual ε σ y (w t) (z t) (x t) i *
        (deriv σ (ε * z t k * x t i) * x t i)) t := by
  have h := directional (dz := fun j => if j = k then 1 else 0) (dw := fun _ => 0)
    (dx := fun _ => 0) hσ he y hw hz hx
  simp only [zero_mul,mul_zero,add_zero,zero_add,ite_mul,one_mul,mul_ite,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  convert! h using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The derivative of the loss when only the affine input varies. -/
theorem affine (hσ : Differentiable ℝ σ) (he : ε ^ 2 = 1) (y : I → ℝ)
    (hw : ∀ j, HasDerivAt (fun s => w s j) 0 t)
    (hz : ∀ j, HasDerivAt (fun s => z s j) 0 t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t) :
    HasDerivAt (fun s => loss ε σ y (w s) (z s) (x s))
      (∑ i, residual ε σ y (w t) (z t) (x t) i *
        ∑ j, w t j * z t j * deriv σ (ε * z t j * x t i) * dx i) t := by
  have h := directional (dz := fun _ => 0) (dw := fun _ => 0) hσ he y hw hz hx
  simp only [zero_mul,zero_add] at h
  convert! h using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Regroup the affine derivative by units instead of observations. -/
theorem affine_by_unit (hσ : Differentiable ℝ σ) (he : ε ^ 2 = 1) (y : I → ℝ)
    (hw : ∀ j, HasDerivAt (fun s => w s j) 0 t)
    (hz : ∀ j, HasDerivAt (fun s => z s j) 0 t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t) :
    HasDerivAt (fun s => loss ε σ y (w s) (z s) (x s))
      (∑ j, w t j * (∑ i, residual ε σ y (w t) (z t) (x t) i *
        (z t j * deriv σ (ε * z t j * x t i) * dx i))) t := by
  convert! affine hσ he y hw hz hx using 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


/-- The affine derivative in the direction of the current affine
parameters equals the sum of the scale partials weighted by the scales. -/
theorem balance (hσ : Differentiable ℝ σ) (he : ε ^ 2 = 1) (y : I → ℝ)
    (hw : ∀ j, HasDerivAt (fun s => w s j) 0 t)
    (hz : ∀ j, HasDerivAt (fun s => z s j) 0 t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (x t i) t) :
    HasDerivAt (fun s => loss ε σ y (w s) (z s) (x s))
      (∑ j, z t j * (w t j * ∑ i, residual ε σ y (w t) (z t) (x t) i *
        (deriv σ (ε * z t j * x t i) * x t i))) t := by
  convert! affine_by_unit (dx := x t) hσ he y hw hz hx using 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

open scoped RealInnerProductSpace
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {u du : ℝ → U} {v dv : J → ℝ → ℝ}

/-- The differential identity for the conserved quantity along the
actual gradient trajectory, with scale velocities dv. -/
theorem invariant_deriv (hu : HasDerivAt u (du t) t)
    (hv : ∀ j, HasDerivAt (v j) (dv j t) t)
    (h : ⟪u t, du t⟫ = ∑ j, v j t * dv j t) :
    HasDerivAt (fun s => ‖u s‖^2 - ∑ j, v j s ^ 2) 0 t := by
  have ha := hu.inner ℝ hu
  simp only [real_inner_self_eq_norm_sq, real_inner_comm (u t) (du t)] at ha
  have hv' (j : J) : HasDerivAt (fun s => v j s ^ 2) (2 * (v j t * dv j t)) t := by
    convert! (hv j).fun_pow 2 using 1
    norm_num
    ring
  have hb := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hv' j)
  rw [← Finset.mul_sum,← h] at hb
  convert! ha.fun_sub hb using 1
  ring

/-- Conservation of the difference of the squared norms at all times. -/
theorem invariant (hu : ∀ t, 0 ≤ t → HasDerivAt u (du t) t)
    (hv : ∀ t, 0 ≤ t → ∀ j, HasDerivAt (v j) (dv j t) t)
    (h : ∀ t, 0 ≤ t → ⟪u t, du t⟫ = ∑ j, v j t * dv j t)
    (ht : 0 ≤ t) :
    ‖u t‖^2 - ∑ j, v j t ^ 2 = ‖u 0‖^2 - ∑ j, v j 0 ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  let I := fun s => ‖u s‖^2 - ∑ j, v j s ^ 2
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt I 0 s :=
    invariant_deriv (hu s hs) (hv s hs) (h s hs)
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope I (fun _ => 0) ht
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => hd s hs.1.le)
  have heq := (eq_div_iff (sub_pos.mpr ht).ne').1 he
  rw [zero_mul] at heq
  exact sub_eq_zero.1 heq.symm

end Divergence.Partials
