import Divergence.EnlargedFlow
import Divergence.EnlargedStarts
import Divergence.EnlargedWidth
import Divergence.TheoremOne

/-! The regression region with widths and loss thresholds independent
of the number of units. Both the cap and the small input radius are
specified by a common constant d. -/
open Set Filter Topology
noncomputable section
namespace Divergence.EnlargedAssembly
open Coordinates Tube RegressionFlow EnlargedRegion
variable {κ ι : Type} [Fintype κ] [Fintype ι]
    {X : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι} {β : EuclideanSpace ℝ κ}
    {y r : ι → ℝ} {ε Γ : ℝ} {σ : ℝ → ℝ}

omit [Fintype ι] in
theorem bound {J : Type} [Fintype J] {d : ℝ} {m : Model (EuclideanSpace ℝ (κ ⊕ (J ⊕ J)))
    (EuclideanSpace ℝ κ) J ι} (hd : 0 < d) {p} (hp : p ∈ shell m d) (j : J) :
    |m.z j p| ≤ d := by
  have h : m.z j p^2 ≤ size m p := Finset.single_le_sum (f := fun i => m.z i p ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [h.trans hp.2.2.2.1,sq_abs (m.z j p)]

theorem uniform
    (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hX : Function.Injective X) (hβ : β ≠ 0)
    (hr : ∀ i, r i = deriv σ 0 * X β i - y i) (ho : ∀ v, ∑ i, r i * X v i = 0)
    (hΓ : Γ = deriv (deriv σ) 0 * ∑ i, r i * X β i ^ 2) (hn : Γ ≠ 0)
    (hs : ε = Real.sign Γ) (he : ε ^ 2 = 1) :
    ∃ d δ c K, Cut d c K δ ∧ ∀ (J : Type) [Fintype J],
      let m := model J X β y r ε σ
      EnlargedRegion.Estimates m d c K (growth m X ε σ) := by
  have hp : 0 < ε * deriv (deriv σ) 0 * ∑ i, r i * X β i ^ 2 := by
    rw [mul_assoc,← hΓ,hs]
    rcases lt_or_gt_of_ne hn with h|h
    · rw [Real.sign_of_neg h]; linarith
    · rw [Real.sign_of_pos h]; linarith
  obtain ⟨d,c,hd,hd1,hdβ,hc,ht⟩ := EnlargedWidth.width hσ h0 he hβ hp ho
  have hγ : 0 < ‖β‖/4 := by linarith
  obtain ⟨K,hK,hest⟩ := EnlargedStatic.estimates X hX β y r hσ h0 hγ hb hc he hr ho
  obtain ⟨δ,hδ⟩ := cutoff hd hc hK
  refine ⟨d,δ,c,K,hδ,?_⟩
  intro J _ m
  have eq : Equations m X ε σ := Coordinates.weights X β y r ε σ hσ he
  refine ⟨smooth J X β y r ε σ hσ,u_continuous,w_continuous,z_continuous,
      residual_continuous J X β y r ε σ hσ,⟨hd,hd1,hdβ⟩,hc,hK,
      Coordinates.balance X β y r ε σ hσ he,fun p j => along_unit eq p j,?_,
      unit_norm X β y r ε σ,?_⟩
  · intro p hm hR j
    have hl := (ht (m.u p) (m.R p) (m.z j p) hm.1 hm.2.1 hm.2.2.1 (bound hd hm j)).2 hR
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left hl (hm.2.2.2.2 j)
  · intro p hm hΔ
    exact hest (m.u p) (fun j => m.w j p) (fun j => m.z j p) ‖gradient m.L p‖ hm.2.1
      (fun j => ⟨(bound hd hm j).trans (by linarith),hm.2.2.2.2 j⟩) hΔ
      (norm_nonneg _) (Coordinates.affine_bound X β y r ε σ hσ he p)
      (fun j => (ht (m.u p) (m.R p) (m.z j p) hm.1 hm.2.1 hm.2.2.1 (bound hd hm j)).1)

variable {J : Type} [Fintype J]
local notation "E" => EuclideanSpace ℝ (κ ⊕ (J ⊕ J))

omit [Fintype κ] in
theorem objective (X : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (β : EuclideanSpace ℝ κ) (y r : ι → ℝ) (ε : ℝ) (σ : ℝ → ℝ) :
    (model J X β y r 1 σ).L ∘ Transfer.changeSign ε = (model J X β y r ε σ).L := by
  funext θ
  exact congrArg (fun R : ι → ℝ => (∑ i, R i ^ 2) / 2) (Transfer.residual X β y r ε σ θ)

theorem transform (he : ε ^ 2 = 1) {θ : ℝ → E} {t : ℝ}
    (hs : HasDerivAt θ (-gradient (model J X β y r ε σ).L (θ t)) t) :
    HasDerivAt (Transfer.changeSign ε ∘ θ)
      (-gradient (model J X β y r 1 σ).L (Transfer.changeSign ε (θ t))) t := by
  have hd := (Transfer.changeSign (κ := κ) (J := J) ε).hasFDerivAt.comp_hasDerivAt t hs
  rw [← objective, Transfer.gradient_change he, map_neg, Transfer.twice he] at hd
  exact hd

theorem push (he : ε ^ 2 = 1) {x : E}
    (hsol : Behavior (model J X β y r ε σ) Γ ε x) :
    Behavior (model J X β y r 1 σ) Γ 1 (Transfer.changeSign ε x) := by
  rcases hsol with ⟨θ, hinit, heq, hnorm, hr, T, hp, hlim⟩
  refine ⟨Transfer.changeSign (κ := κ) (J := J) ε ∘ θ, ?_, ?_, ?_, ?_, T, hp, ?_⟩
  · rw [Function.comp_apply,hinit]
  · exact fun t ht => transform he (heq t ht)
  · simpa only [Function.comp_apply, Transfer.isometry he] using hnorm
  · simp only [Function.comp_apply, Transfer.residual]
    exact hr
  · intro j
    simp only [Function.comp_apply, model, one_mul]
    exact hlim j

theorem inv (he : ε ^ 2 = 1) {W : Set E}
    (h : Flow.ForwardInvariant W (fun p => -gradient (model J X β y r ε σ).L p)) :
    Flow.ForwardInvariant (Transfer.changeSign ε ⁻¹' W)
      (fun p => -gradient (model J X β y r 1 σ).L p) := by
  intro θ T ht h0 sol
  refine h (Transfer.changeSign ε ∘ θ) T ht h0 ?_
  intro t h'
  have hd := (Transfer.changeSign (κ := κ) (J := J) ε).hasFDerivAt.comp_hasDerivAt t (sol t h')
  change HasDerivAt _ (-gradient (model J X β y r ε σ).L (Transfer.changeSign ε (θ t))) t
  rw [← objective, Transfer.gradient_change he, Transfer.twice he]
  change HasDerivAt _ (Transfer.changeSign ε (-gradient (model J X β y r 1 σ).L (θ t))) t at hd
  rw [map_neg] at hd
  exact hd

end Divergence.EnlargedAssembly
