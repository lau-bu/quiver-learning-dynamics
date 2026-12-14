import Divergence.Coordinates
import Divergence.RegressionFlow

/-! Return to the actual network weights (a,v) = ε(w,z). The change
of variables is an orthogonal involution on parameter space, so it
transports the Euclidean gradient equation and open sets of starts. -/

open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.Transfer
open Divergence.Coordinates Divergence.RegressionFlow

variable {κ J ι : Type*} [Fintype κ] [Fintype J] [Fintype ι]
  {ε Γ : ℝ} {σ : ℝ → ℝ}

local notation "E" => EuclideanSpace ℝ (κ ⊕ (J ⊕ J))
local notation "U" => EuclideanSpace ℝ κ
local notation "Y" => EuclideanSpace ℝ ι

private def factor (ε : ℝ) : κ ⊕ (J ⊕ J) → ℝ
  | .inl _ => 1
  | .inr _ => ε

/-- Change the signs in the two unit blocks and leave the affine block unchanged. -/
def changeSign (ε : ℝ) : E →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ⊕ (J ⊕ J) => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => factor ε i • EuclideanSpace.proj i)

omit [Fintype κ] [Fintype J] in
private theorem entry (ε : ℝ) (θ : E) (i : κ ⊕ (J ⊕ J)) :
    changeSign ε θ i = factor ε i * θ i := rfl

omit [Fintype κ] [Fintype J] in
theorem twice (he : ε ^ 2 = 1) (θ : E) : changeSign ε (changeSign ε θ) = θ := by
  ext i
  rw [entry, entry, ← mul_assoc, ← sq]
  cases i <;> simp [factor, he]

private theorem symmetric (ε : ℝ) (x y : E) : ⟪changeSign ε x, y⟫ = ⟪x, changeSign ε y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, entry]
  apply Finset.sum_congr rfl
  intro i _
  change y i * (factor ε i * x i) = factor ε i * y i * x i
  ring

theorem isometry (he : ε ^ 2 = 1) (x : E) : ‖changeSign ε x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, symmetric, twice he]

/-- The gradient transforms by the same diagonal matrix as the weights. -/
theorem gradient_change (he : ε ^ 2 = 1) (f : E → ℝ) (x : E) :
    gradient (f ∘ changeSign ε) x = changeSign ε (gradient f (changeSign ε x)) := by
  by_cases h : DifferentiableAt ℝ f (changeSign ε x)
  · apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd := h.hasGradientAt.hasFDerivAt.comp x ((changeSign ε).hasFDerivAt)
    convert! hd using 1
    ext v
    exact symmetric ε _ _
  · have hn : ¬ DifferentiableAt ℝ (f ∘ changeSign ε) x := by
      intro hc
      apply h
      have hc' : DifferentiableAt ℝ (f ∘ changeSign ε) (changeSign ε (changeSign ε x)) := by
        rw [twice he]
        exact hc
      simpa only [Function.comp_def, twice he] using
        hc'.comp (changeSign ε x) (changeSign ε).differentiableAt
    rw [gradient_eq_zero_of_not_differentiableAt h,
      gradient_eq_zero_of_not_differentiableAt hn, map_zero]

variable {X : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι} {β : EuclideanSpace ℝ κ} {y r : ι → ℝ}

omit [Fintype κ] [Fintype J] in
private theorem affine (ε : ℝ) (θ : E) : u (changeSign ε θ) = u θ := by
  ext i
  change 1 * θ (.inl i) = θ (.inl i)
  exact one_mul _

omit [Fintype κ] [Fintype J] in
private theorem output (ε : ℝ) (θ : E) (j : J) :
    w j (changeSign ε θ) = ε * w j θ := rfl

omit [Fintype κ] [Fintype J] in
private theorem input (ε : ℝ) (θ : E) (j : J) :
    z j (changeSign ε θ) = ε * z j θ := rfl

omit [Fintype κ] in
/-- In signed coordinates, evaluating the physical network gives the
same training residuals at every parameter value. -/
theorem residual (X : U →L[ℝ] Y) (β : U) (y r : ι → ℝ) (ε : ℝ) (σ : ℝ → ℝ) (θ : E) :
    (model J X β y r 1 σ).R (changeSign ε θ) = (model J X β y r ε σ).R θ := by
  funext i
  simp only [model, Partials.residual, affine, output, input, one_mul]
  apply congrArg (fun a => a - y i)
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype κ] in
private theorem objective (X : U →L[ℝ] Y) (β : U) (y r : ι → ℝ) (ε : ℝ) (σ : ℝ → ℝ) :
    (model J X β y r 1 σ).L ∘ changeSign ε = (model J X β y r ε σ).L := by
  funext θ
  exact congrArg (fun R : ι → ℝ => (∑ i, R i ^ 2) / 2) (residual X β y r ε σ θ)


private theorem push (he : ε ^ 2 = 1) {x : E}
    (hsol : RegressionFlow.Behavior (Coordinates.model J X β y r ε σ) Γ ε x) :
    RegressionFlow.Behavior (Coordinates.model J X β y r 1 σ) Γ 1 (changeSign (κ := κ) (J := J) ε x) := by
  rcases hsol with ⟨θ, hinit, heq, hnorm, hr, T, hp, hlim⟩
  refine ⟨changeSign (κ := κ) (J := J) ε ∘ θ, ?_, ?_, ?_, ?_, T, hp, ?_⟩
  · rw [Function.comp_apply, hinit]
  · intro t ht
    have hd := (changeSign (κ := κ) (J := J) ε).hasFDerivAt.comp_hasDerivAt t (heq t ht)
    rw [← objective, gradient_change he, map_neg, twice he] at hd
    exact hd
  · simpa only [Function.comp_apply, isometry he] using hnorm
  · simp only [Function.comp_apply, residual]
    exact hr
  · intro j
    simpa only [Function.comp_apply, model, input, output, one_mul] using hlim j


/-- An open set of divergent starts in the signed coordinates gives
an open set for the ordinary Euclidean gradient flow of the network. -/
theorem physical (he : ε ^ 2 = 1)
    (h : ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V,
      RegressionFlow.Behavior (Coordinates.model J X β y r ε σ) Γ ε x) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V,
      RegressionFlow.Behavior (Coordinates.model J X β y r 1 σ) Γ 1 x := by
  obtain ⟨V, ho, ⟨x₀, hx₀⟩, hV⟩ := h
  refine ⟨changeSign (κ := κ) (J := J) ε ⁻¹' V, ho.preimage (changeSign (κ := κ) (J := J) ε).continuous,
    ⟨changeSign (κ := κ) (J := J) ε x₀, ?_⟩, ?_⟩
  · rw [mem_preimage, twice he]
    exact hx₀
  intro x hx
  have hphys := push (κ := κ) (J := J) (ι := ι) (X := X) (β := β) (y := y) (r := r) (σ := σ) (Γ := Γ) (x := changeSign ε x) he (hV (changeSign (κ := κ) (J := J) ε x) hx)
  rwa [twice he] at hphys

end Divergence.Transfer
