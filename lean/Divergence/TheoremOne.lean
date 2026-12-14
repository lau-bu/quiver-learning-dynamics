import Divergence.RegressionCase
import Divergence.Transfer
import Divergence.DataBridge

/-! Theorem 1(ii), including genericity and all three individual limits.
The coordinates in the conclusion are the original, unsigned parameters.
The data matrix contains the constant column, so one raw feature requires
two columns in this matrix. Theorem 1(i) is Flow.global_divergence. -/

noncomputable section
namespace Divergence.TheoremOne
open Set Filter Topology MeasureTheory Generic RegressionFlow Coordinates

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The two deterministic tests on a dataset. -/
def good (σ : ℝ → ℝ) (d : Data ι κ) : Prop :=
  Function.Injective (design d).mulVec ∧ gamma (deriv σ 0) (deriv (deriv σ) 0) d ≠ 0

/-- In the original Euclidean coordinates all three parameter blocks train.
A prediction is the residual plus the training label. -/
def physical (J : Type) [Fintype J] (σ : ℝ → ℝ) (d : Data ι κ) :=
  model J (DataBridge.X d) (DataBridge.beta d (deriv σ 0))
    (labels d) (DataBridge.r d) 1 σ

/-- Conditional conclusion for every dataset passing the tests, including
any such dataset lying outside the dimension range for genericity. -/
theorem for_data (J : Type) [Fintype J] [Nonempty J]
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (d : Data ι κ) (hd : good σ d) :
    (∃ V, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V,
      Behavior (physical J σ d) (gamma (deriv σ 0) (deriv (deriv σ) 0) d) 1 x) ∧
    (∃ (u : Option κ → ℝ) (a v : J → ℝ),
      (∑ i, ((∑ j, a j * σ (v j * (design d).mulVec u i)) - labels d i) ^ 2) / 2 <
        (∑ i, (fit d i - labels d i) ^ 2) / 2) := by
  unfold good at hd
  have ht := DataBridge.tests d hb hd.1 hd.2
  let ε := Real.sign (gamma (deriv σ 0) (deriv (deriv σ) 0) d)
  have he : ε ^ 2 = 1 := by
    have hsign : ε = -1 ∨ ε = 1 := Real.sign_apply_eq_of_ne_zero _ hd.2
    rcases hsign with h|h <;> simp [h]
  have h := RegressionCase.divergent J (DataBridge.X d) (DataBridge.beta d (deriv σ 0))
    (labels d) (DataBridge.r d) hσ h0 hb ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2 hd.2 rfl he
  exact ⟨Transfer.physical he h, Improvement.finite_weights J d hσ h0 hb hd.2⟩

/-- Theorem 1(ii). The good-data set is open and dense with null
complement for Lebesgue measure. For every point in that set there is
a nonempty open set of initial weights with the stated divergence,
prediction limit and individual rates, and a finite strict improvement.
We use only two of the three assumed derivatives of the activation. -/
theorem regression (ι κ J : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype J] [Nonempty J] (size : Fintype.card κ + 2 ≤ Fintype.card ι)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 3 σ) (h0 : σ 0 = 0)
    (hb : deriv σ 0 ≠ 0) (hc : deriv (deriv σ) 0 ≠ 0) :
    let S := {d : Data ι κ | good σ d}
    IsOpen S ∧ Dense S ∧ volume Sᶜ = 0 ∧ ∀ d ∈ S,
      (∃ V, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V,
        Behavior (physical J σ d) (gamma (deriv σ 0) (deriv (deriv σ) 0) d) 1 x) ∧
      (∃ (u : Option κ → ℝ) (a v : J → ℝ),
        (∑ i, ((∑ j, a j * σ (v j * (design d).mulVec u i)) - labels d i) ^ 2) / 2 <
          (∑ i, (fit d i - labels d i) ^ 2) / 2) := by
  obtain ⟨opn,dense,full⟩ := generic_data size hb hc
  exact ⟨opn,dense,full,fun d hd => for_data J (hσ.of_le (by decide)) h0 hb d hd⟩

/-- The residual limit in Behavior gives convergence of predictions to
the affine least-squares fit on every training sample. -/
theorem predictions (J : Type) [Fintype J] (σ : ℝ → ℝ) (d : Data ι κ)
    {θ : ℝ → EuclideanSpace ℝ (Option κ ⊕ (J ⊕ J))}
    (h : Tendsto (fun t => (physical J σ d).R (θ t)) atTop (𝓝 (DataBridge.r d))) :
    Tendsto (fun t => (physical J σ d).R (θ t) + labels d) atTop (𝓝 (fit d)) := by
  simpa only [DataBridge.r,sub_add_cancel] using h.add_const (labels d)

end Divergence.TheoremOne
