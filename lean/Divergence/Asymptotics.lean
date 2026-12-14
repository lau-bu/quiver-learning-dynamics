import Divergence.Jet
import Divergence.Tails

/-!
# Individual rates from the scalar regression equations

The initial input to the units is x(t) = X u(t), with x₀ = X β*.
At the prediction limit x(t) tends to x₀/T. The scalar Γ is the
second activation derivative times the pairing of the affine residual
with the coordinatewise square of x₀.
-/

open Filter Topology
noncomputable section
namespace Divergence.Asymptotics
variable {I J : Type*} [Fintype I] [Fintype J]
  {σ : ℝ → ℝ} {w z : J → ℝ → ℝ} {L Ld : ℝ → ℝ}
  {Γ T ε : ℝ} {x R : ℝ → I → ℝ} {x₀ r : I → ℝ}

private theorem weight_limit {q : ℝ → ℝ} (hq : Continuous q) {v : ℝ → ℝ}
    (hv : Tendsto v atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 (fun i => x₀ i / T)))
    (hR : Tendsto R atTop (𝓝 r)) (ε : ℝ) :
    Tendsto (fun t => Jet.weight q ε (x t) (R t) (v t)) atTop
      (𝓝 (ε * q 0 * (∑ i, r i * x₀ i ^ 2) / T ^ 2)) := by
  let F := fun p : (I → ℝ) × (I → ℝ) × ℝ => Jet.weight q ε p.1 p.2.1 p.2.2
  have hf : Continuous F := by unfold F Jet.weight; fun_prop
  have h := hf.continuousAt.tendsto.comp (hx.prodMk_nhds (hR.prodMk_nhds hv))
  have heq : F ((fun i => x₀ i / T), r, 0) =
      ε * q 0 * (∑ i, r i * x₀ i ^ 2) / T ^ 2 := by
    simp only [F, Jet.weight, mul_zero, zero_mul, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← heq]
  exact h

/-- The signed cube-root law and equal shares follow from the two
scalar gradient equations, the energy inequality and the prediction
limits. The activation is assumed twice continuously differentiable. -/
theorem individual_rates
    (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hT : 0 < T)
    (hΓ : Γ = deriv (deriv σ) 0 * ∑ i, r i * x₀ i ^ 2)
    (hn : Γ ≠ 0) (he : ε = Real.sign Γ)
    (htail : ∀ᶠ t in atTop, 0 ≤ L t ∧ HasDerivAt L (Ld t) t ∧ ∀ j,
      1 ≤ w j t ∧ 1 ≤ w j t ^ 2 - z j t ^ 2 ∧
      HasDerivAt (w j) (-(∑ i, R t i * (ε * σ (ε * z j t * x t i)))) t ∧
      HasDerivAt (z j) (-w j t * (∑ i, R t i * (deriv σ (ε * z j t * x t i) * x t i))) t ∧
      (-w j t * (∑ i, R t i * (deriv σ (ε * z j t * x t i) * x t i))) ^ 2 ≤ -Ld t)
    (hz : ∀ j, Tendsto (z j) atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 (fun i => x₀ i / T)))
    (hR : Tendsto R atTop (𝓝 r))
    (hs : Tendsto (fun t => ∑ j, w j t * z j t) atTop (𝓝 T)) (j : J) :
    Tendsto (fun t => ε * w j t /
      (Real.sign Γ * (3 * |Γ| * t / (2 * (Fintype.card J : ℝ) ^ 2)) ^ ((1:ℝ)/3)))
        atTop (𝓝 1) ∧
    Tendsto (fun t => ε * z j t) atTop (𝓝 0) ∧
    Tendsto (fun t => ε * w j t * (ε * z j t))
      atTop (𝓝 (T / Fintype.card J)) := by
  let κ := |Γ| / T ^ 2
  have hk : 0 < κ := div_pos (abs_pos.2 hn) (sq_pos_of_pos hT)
  have hk' : |Γ| = κ * T^2 := (div_mul_cancel₀ _ (sq_pos_of_pos hT).ne').symm
  have he' : ε^2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero Γ hn with h|h <;> norm_num [he,h]
  have ha : ε * deriv (deriv σ) 0 * (∑ i, r i * x₀ i ^ 2) = |Γ| := by
    rw [mul_assoc,← hΓ,he]
    rcases hn.lt_or_gt with h|h
    · rw [Real.sign_of_neg h,abs_of_neg h,neg_one_mul]
    · rw [Real.sign_of_pos h,abs_of_pos h,one_mul]
  let g := fun t => deriv σ 0 * ∑ i, R t i * x t i
  let wd := fun k t => -(∑ i, R t i * (ε * σ (ε * z k t * x t i)))
  let C := fun k t => Jet.weight (Jet.K σ) ε (x t) (R t) (z k t)
  let D := fun k t => Jet.weight (fun y => Jet.K σ y - Jet.Q σ y) ε (x t) (R t) (z k t)
  obtain ⟨hq,hkσ,q0,k0⟩ := Jet.coefficients hσ h0
  have hC (k : J) : Tendsto (C k) atTop (𝓝 κ) := by
    have h := weight_limit hkσ (hz k) hx hR ε
    rw [k0,ha] at h
    exact h
  have hD (k : J) : Tendsto (D k) atTop (𝓝 (κ/2)) := by
    have h := weight_limit (hkσ.sub hq) (hz k) hx hR ε
    rw [Pi.sub_apply,k0,q0] at h
    convert! h using 2
    unfold κ
    rw [← ha]
    ring
  have hwd (k : J) : Tendsto (wd k) atTop (𝓝 0) := by
    let F := fun p : (I → ℝ) × (I → ℝ) × ℝ =>
      -(∑ i, p.2.1 i * (ε * σ (ε * p.2.2 * p.1 i)))
    have hc := hσ.continuous
    have hf : Continuous F := by unfold F; fun_prop
    have h := hf.continuousAt.tendsto.comp (hx.prodMk_nhds (hR.prodMk_nhds (hz k)))
    have heq : F ((fun i => x₀ i / T), r, 0) = 0 := by simp [F,h0]
    rw [heq] at h
    exact h
  rw [he]
  refine Tails.individual_rates (L := L) (Ld := Ld) (g := g) hk hT ?_ hz hwd hD hC hs hk' j
  filter_upwards [htail] with t ht
  refine ⟨ht.1,ht.2.1,fun k => ?_⟩
  obtain ⟨hw,hh,dw,dz,hb⟩ := ht.2.2 k
  obtain ⟨_,h1,h2⟩ := Jet.pair_expansion h0 he' (x t) (R t) (z k t)
  change _ = g t + C k t * z k t at h1
  change _ = D k t * z k t ^ 2 at h2
  refine ⟨hw,hh,dw,?_,?_,?_⟩
  · rw [← h1]
    exact dz
  · rw [← h1, mul_assoc (w k t) (D k t),← h2]
    dsimp [wd]
    ring
  · rw [← h1]
    exact hb

end Divergence.Asymptotics
