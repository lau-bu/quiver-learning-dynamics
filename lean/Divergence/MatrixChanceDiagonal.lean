import Divergence.MatrixChanceGradient
import Divergence.MatrixChanceLaw
import Divergence.SaddleFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
open Set Filter Topology Real
open Divergence.PairedChart Divergence.PairedBound Divergence.MatrixChanceAngles
open Divergence.MatrixChanceGradient
open scoped Matrix.Norms.L2Operator ContDiff RealInnerProductSpace
noncomputable section
namespace Divergence.MatrixChanceDiagonal

set_option maxHeartbeats 1400000
variable {r : ℕ}

def angle (τ u : ℝ) := if π/4 < u then τ + π/2 else τ

/-- Oriented orthonormal pivot and perpendicular axes in each
consecutive pair. The sign convention makes the local slope tan ψ. -/
structure Rotated (a : Axes (Fin (2*r)) (Fin r)) (τ : ℝ) (u : Fin r → ℝ) : Prop where
  support : ∀ i j, i.val / 2 ≠ j.val → a.P j i = 0 ∧ a.N j i = 0
  row : ∀ j,
    a.P j (first j) = cos (angle τ (u j)) ∧
    a.N j (first j) = -sin (angle τ (u j)) ∧
    a.P j (second j) = sin (angle τ (u j)) ∧
    a.N j (second j) = cos (angle τ (u j))

variable {a : Axes (Fin (2*r)) (Fin r)} {τ : ℝ} {u : Fin r → ℝ}
  (rot : Rotated a τ u) (ev : Fin (2*r) → ℝ) (d : ℝ)
include rot

theorem off (z : EuclideanSpace ℝ (Fin r)) (l j : Fin r) (ne : l ≠ j) :
    gradient (loss a ev d) (lift z) (l,j) = 0 := by
  rw [entry]
  apply div_eq_zero_iff.mpr
  left
  apply Finset.sum_eq_zero
  intro i _
  rw [normal_entry,dual_entry]
  by_cases h : i.val / 2 = l.val
  · obtain ⟨p,n⟩ := rot.support i j (fun he => ne (Fin.ext (h.symm.trans he)))
    simp [p,n]
  · obtain ⟨p,n⟩ := rot.support i l h
    simp [p,n]

def gap (ev : Fin (2*r) → ℝ) (d : ℝ) (j : Fin r) :=
  (ev (first j) - ev (second j)) / d

theorem diag (z : EuclideanSpace ℝ (Fin r)) (j : Fin r) :
    gradient (loss a ev d) (lift z) (j,j) =
      2 * gap ev d j *
        ((sin (angle τ (u j)) + cos (angle τ (u j))*z j) *
         (cos (angle τ (u j)) - sin (angle τ (u j))*z j)) / (1+z j^2)^2 := by
  rw [entry]
  let f (i : Fin (2*r)) := ev i * (0 - 2 * (normal a (lift z) i j * dual a (lift z) j i))
  have eq : ∑ i, f i = f (first j) + f (second j) := by
    have ne : first j ≠ second j := by simp [first,second]
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (first j))]
    congr 1
    rw [Finset.sum_eq_single_of_mem (second j) (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)]
    intro i hi h
    have h' := (Finset.mem_erase.mp hi).1
    obtain ⟨p,n⟩ := rot.support i j (by
      have n1 : i.val ≠ 2*j.val := fun e => h' (Fin.ext e)
      have n2 : i.val ≠ 2*j.val+1 := fun e => h (Fin.ext e)
      omega)
    simp [f,normal_entry,dual_entry,p,n]
  change (∑ i, f i) / d = _
  rw [eq]
  obtain ⟨p,n,p',n'⟩ := rot.row j
  simp only [f,gap,normal_entry,dual_entry,p,n,p',n',div_eq_mul_inv,← inv_pow]
  ring

omit rot in
theorem identity (x c τ u : ℝ) :
    (1/(1+x^2)) * (-(2*c*((sin (angle τ u) + cos (angle τ u)*x) *
      (cos (angle τ u) - sin (angle τ u)*x)) / (1+x^2)^2)) =
      speed (coeff c u) τ (arctan x) := by
  have hs : sin (arctan x) = x * cos (arctan x) := by
    rw [sin_arctan,cos_arctan];ring
  have h4 : cos (arctan x)^4 = (1 / (1 + x ^ 2))^2 := by
    rw [← cos_sq_arctan];ring
  unfold speed angle coeff
  have dbl : sin (2*(τ+arctan x)) =
      2 * (sin τ + cos τ*x) * (cos τ - sin τ*x) * (1/(1+x^2)) := by
    rw [sin_two_mul,sin_add,cos_add,hs,←cos_sq_arctan];ring
  rw [h4,dbl]
  split
  · rw [sin_add_pi_div_two,cos_add_pi_div_two]
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  · simp only [div_eq_mul_inv,← inv_pow]
    ring

omit rot in
theorem lift_entry (z : EuclideanSpace ℝ (Fin r)) (i j : Fin r) :
    lift z (i,j) = if i=j then z i else 0 := by
  change Matrix.diagonal (fun k => z k) i j = _
  by_cases h : i=j
  · subst j; simp
  · simp [h]

omit rot in
theorem restrict_gradient (L : Weights (Fin r) → ℝ) (hL : ContDiff ℝ 2 L)
    (z : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    gradient (L ∘ lift) z i = gradient L (lift z) (i,i) := by
  let v : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single i 1
  have h : lift v = EuclideanSpace.single (i,i) 1 := by
    ext ⟨j,k⟩
    rw [lift_entry]
    by_cases e : j=k
    · subst k;simp [v,EuclideanSpace.single, PiLp.single_apply]
    · simp [e,EuclideanSpace.single,show ¬(j=i ∧ k=i) by grind]
  have h1 := ((hL.comp lift.contDiff).differentiable (by decide) z).hasGradientAt.hasFDerivAt
  have h2 := ((hL.differentiable (by decide) (lift z)).hasGradientAt.hasFDerivAt).comp
    z (lift.hasFDerivAt)
  have eq := congrArg (fun f : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ => f v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply,InnerProductSpace.toDual_apply_apply,h,v,
    EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul] at eq
  exact eq

theorem tangent (z : EuclideanSpace ℝ (Fin r)) :
    gradient (loss a ev d) (lift z) = lift (gradient (loss a ev d ∘ lift) z) := by
  ext ⟨i,j⟩
  rw [lift_entry]
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,restrict_gradient _ (loss_smooth a ev d)]
  · rw [if_neg h,off rot ev d z i j h]

end Divergence.MatrixChanceDiagonal
