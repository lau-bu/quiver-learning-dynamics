import Divergence.EnlargedAssembly

/-! The strengthened regression part of the Divergence Theorem. Constants
d and δ are chosen before the width. The non-pivot output weights can be
prescribed independently, provided their signs agree with Γ. -/
noncomputable section
namespace Divergence.EnlargedRegression
open Set Filter Topology MeasureTheory Generic RegressionFlow Coordinates TheoremOne

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

def region (J : Type) [Fintype J] (σ : ℝ → ℝ) (d : Data ι κ) (D δ : ℝ) :=
  let ε := Real.sign (gamma (deriv σ 0) (deriv (deriv σ) 0) d)
  let m := model J (DataBridge.X d) (DataBridge.beta d (deriv σ 0))
    (labels d) (DataBridge.r d) ε σ
  Transfer.changeSign ε ⁻¹' EnlargedRegion.V m D δ

/-- Full conclusion for one fixed width, in the paper's coordinates.
The residual limit is equivalent to convergence of predictions by
TheoremOne.predictions. The variable k denotes any exceptional unit. -/
def conclusions (J : Type) [Fintype J] (σ : ℝ → ℝ) (d : Data ι κ) (D δ : ℝ) : Prop :=
  let V := region J σ d D δ
  IsOpen V ∧ V.Nonempty ∧ Flow.ForwardInvariant V (fun p => -gradient (physical J σ d).L p) ∧
  (∀ k : J, ∀ η : ℝ, 0 < η → ∃ x ∈ V, ∀ j, j ≠ k → |w j x| < η ∧ z j x = 0) ∧
  (∀ x ∈ V, Behavior (physical J σ d) (gamma (deriv σ 0) (deriv (deriv σ) 0) d) 1 x) ∧
  (∃ (u : Option κ → ℝ) (a v : J → ℝ),
    (∑ i, ((∑ j, a j * σ (v j * (design d).mulVec u i)) - labels d i) ^ 2) / 2 <
      (∑ i, (fit d i - labels d i) ^ 2) / 2)

theorem for_data {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (d : Data ι κ) (hd : good σ d) :
    ∃ D > 0, ∃ δ > 0, ∀ (J : Type) [Fintype J] [Nonempty J], conclusions J σ d D δ := by
  unfold good at hd
  have ht := DataBridge.tests d hb hd.1 hd.2
  let Γ := gamma (deriv σ 0) (deriv (deriv σ) 0) d
  let ε := Real.sign Γ
  have hsign : ε = -1 ∨ ε = 1 := Real.sign_apply_eq_of_ne_zero _ hd.2
  have he : ε ^ 2 = 1 := by rcases hsign with h|h <;> simp [h]
  obtain ⟨D,δ,c,K,hcut,hest⟩ := EnlargedAssembly.uniform (ε := ε)
    hσ h0 hb ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2 hd.2 rfl he
  refine ⟨D,(hest Unit).width.1,δ,hcut.pos,?_⟩
  intro J _ _
  let m := model J (DataBridge.X d) (DataBridge.beta d (deriv σ 0))
    (labels d) (DataBridge.r d) ε σ
  let P := Transfer.changeSign (κ := Option κ) (J := J) ε
  have hsmall (k : J) (η : ℝ) (hη : 0 < η) :
      ∃ x ∈ region J σ d D δ, ∀ j, j ≠ k → |w j x| < η ∧ z j x = 0 := by
    obtain ⟨p,hp,hrest⟩ := EnlargedStarts.starts hσ h0 hb he ht.2.1 ht.2.2.1 hcut.pos
      (hest J).width.1 k (fun _ => η/2) (fun _ => by positivity)
    refine ⟨P p,?_,?_⟩
    · change Transfer.changeSign ε (Transfer.changeSign ε p) ∈ EnlargedRegion.V m D δ
      rwa [Transfer.twice he]
    · intro j hj
      change |ε * w j p| < η ∧ ε * z j p = 0
      rw [(hrest j hj).1,(hrest j hj).2,mul_zero,abs_mul,abs_of_pos (half_pos hη)]
      rcases hsign with h|h <;> simp [h,hη]
  let k := Classical.arbitrary J
  obtain ⟨x₀,hx₀,_⟩ := hsmall k 1 one_pos
  refine ⟨(EnlargedRegion.opened (hest J) δ).preimage P.continuous,⟨x₀,hx₀⟩,
    EnlargedAssembly.inv he (EnlargedInvariant.forward (hest J) hcut),hsmall,?_,
    Improvement.finite_weights J d hσ h0 hb hd.2⟩
  intro x hx
  have eq : Equations m (DataBridge.X d) ε σ := Coordinates.weights _ _ _ _ _ _ hσ he
  have h := EnlargedFlow.behavior hσ h0 ht.2.2.2.2 hd.2 rfl eq (hest J) hcut
    (x := Transfer.changeSign ε x) hx
  have push := EnlargedAssembly.push he h
  rw [Transfer.twice he] at push
  exact push

/-- Theorem 1(ii), including the enlarged forward-invariant region. -/
theorem regression (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (size : Fintype.card κ + 2 ≤ Fintype.card ι)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 3 σ) (h0 : σ 0 = 0)
    (hb : deriv σ 0 ≠ 0) (hc : deriv (deriv σ) 0 ≠ 0) :
    let S := {d : Data ι κ | good σ d}
    IsOpen S ∧ Dense S ∧ volume Sᶜ = 0 ∧ ∀ d ∈ S,
      ∃ D > 0, ∃ δ > 0, ∀ (J : Type) [Fintype J] [Nonempty J], conclusions J σ d D δ := by
  obtain ⟨opn,dense,full⟩ := generic_data size hb hc
  exact ⟨opn,dense,full,fun d hd => for_data (hσ.of_le (by decide)) h0 hb d hd⟩

end Divergence.EnlargedRegression
