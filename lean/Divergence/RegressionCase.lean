import Divergence.Starts
import Divergence.RegressionFlow
import Divergence.Static

/-! From the two data tests to an open set of divergent initial
conditions. Here X is any full column rank design, including a
constant column for affine regression. -/

open Set Filter Topology
noncomputable section
namespace Divergence.RegressionCase
open Coordinates Tube RegressionFlow

variable {κ ι : Type} [Fintype κ] [Fintype ι]

/-- Assemble the local bounds using the Euclidean coordinate equations.
The sign ε is fixed before selecting any initial parameter. -/
theorem assemble (J : Type) [Fintype J] [Nonempty J]
    (X : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) (β : EuclideanSpace ℝ κ)
    (y r : ι → ℝ) {σ : ℝ → ℝ} {Γ ε : ℝ}
    (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hX : Function.Injective X) (hβ : β ≠ 0)
    (hr : ∀ i, r i = deriv σ 0 * X β i - y i) (ho : ∀ v, ∑ i, r i * X v i = 0)
    (hΓ : Γ = deriv (deriv σ) 0 * ∑ i, r i * X β i ^ 2) (hn : Γ ≠ 0)
    (hs : ε = Real.sign Γ) (he : ε ^ 2 = 1)
    (eq : Equations (model J X β y r ε σ) X ε σ)
    (conserve : ∀ p, Barrier.along (model J X β y r ε σ).L
        (Tube.balance (model J X β y r ε σ)) p 0)
    (slopeBound : ∀ p v, |∑ j, w j p * (∑ i, (model J X β y r ε σ).R p i *
      (z j p * deriv σ (ε * z j p * X (u p) i) * X v i))| ≤
      ‖gradient (model J X β y r ε σ).L p‖ * ‖v‖) :
    ∃ V, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, Behavior (model J X β y r ε σ) Γ ε x := by
  let m := model J X β y r ε σ
  have hp : 0 < ε * deriv (deriv σ) 0 * ∑ i, r i * X β i ^ 2 := by
    rw [mul_assoc,← hΓ,hs]
    rcases lt_or_gt_of_ne hn with h|h
    · rw [Real.sign_of_neg h]; linarith
    · rw [Real.sign_of_pos h]; linarith
  obtain ⟨d,c,hd,hc,ht⟩ := width (m := m) (X := X) hσ h0 he hp ho
  obtain ⟨K,hK,hest⟩ := Static.estimates J X hX β y r hσ h0 hb hc he hr ho
  have e : Estimates m d c K (growth m X ε σ) := by
    refine ⟨smooth J X β y r ε σ hσ,u_continuous,w_continuous,z_continuous,
      residual_continuous J X β y r ε σ hσ,hβ,hd,hc,hK,conserve,
      fun p _ j => along_unit eq p j,fun p h j => (ht p h j).2,
      unit_norm X β y r ε σ,?_⟩
    intro p hm hw hΔ
    have hd1 : d ≤ 1 := by linarith [hd.2]
    exact hest (m.u p) (fun j => m.w j p) (fun j => m.z j p) ‖gradient m.L p‖
      (hm.1.trans hd1) (hm.2.1.trans hd.2) (hm.2.2.1.trans hd1)
      (fun j => ⟨(hm.2.2.2 j).1.trans hd1,hw j⟩) hΔ (norm_nonneg _) (slopeBound p)
      (fun j => (ht p hm j).1)
  exact open_starts hσ h0 hΓ hn hs eq e (Starts.interior_starts hσ h0 hb he hr e)


/-- The open set for the regression family in the signed coordinates
of the proof. All hypotheses refer only to the activation and the data. -/
theorem divergent (J : Type) [Fintype J] [Nonempty J]
    (X : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) (β : EuclideanSpace ℝ κ)
    (y r : ι → ℝ) {σ : ℝ → ℝ} {Γ ε : ℝ}
    (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hX : Function.Injective X) (hβ : β ≠ 0)
    (hr : ∀ i, r i = deriv σ 0 * X β i - y i) (ho : ∀ v, ∑ i, r i * X v i = 0)
    (hΓ : Γ = deriv (deriv σ) 0 * ∑ i, r i * X β i ^ 2) (hn : Γ ≠ 0)
    (hs : ε = Real.sign Γ) (he : ε ^ 2 = 1) :
    ∃ V, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, Behavior (model J X β y r ε σ) Γ ε x := by
  exact assemble J X β y r hσ h0 hb hX hβ hr ho hΓ hn hs he
    (Coordinates.weights X β y r ε σ hσ he)
    (Coordinates.balance X β y r ε σ hσ he)
    (Coordinates.affine_bound X β y r ε σ hσ he)

end Divergence.RegressionCase
