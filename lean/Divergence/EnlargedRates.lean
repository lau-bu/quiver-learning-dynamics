import Divergence.Asymptotics

/-! Rescaling the two unit weights and the energy by one trajectory-dependent
constant allows an arbitrary positive lower bound on the unit balances. -/
open Filter Topology
noncomputable section
namespace Divergence.EnlargedRates
variable {J : Type*} [Fintype J] {w z wd C D : J → ℝ → ℝ}
  {L Ld g : ℝ → ℝ} {κ T : ℝ}
theorem eventual {ρ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hT : 0 < T)
    (htail : ∀ᶠ t in atTop, 0 ≤ L t ∧ HasDerivAt L (Ld t) t ∧ ∀ j,
      0 ≤ w j t ∧ ρ^2 ≤ w j t ^ 2 - z j t ^ 2 ∧
      HasDerivAt (w j) (wd j t) t ∧
      HasDerivAt (z j) (-w j t * (g t + C j t * z j t)) t ∧
      w j t * wd j t - z j t * (-w j t * (g t + C j t * z j t)) =
        w j t * D j t * z j t ^ 2 ∧
      (-w j t * (g t + C j t * z j t)) ^ 2 ≤ -Ld t)
    (hz : ∀ j, Tendsto (z j) atTop (𝓝 0))
    (hwd : ∀ j, Tendsto (wd j) atTop (𝓝 0))
    (hD : ∀ j, Tendsto (D j) atTop (𝓝 (κ/2)))
    (hC : ∀ j, Tendsto (C j) atTop (𝓝 κ))
    (hs : Tendsto (fun t => ∑ j, w j t * z j t) atTop (𝓝 T)) :
    ∀ᶠ t in atTop, ∀ j, 1 ≤ w j t ∧ 1 ≤ w j t ^ 2 - z j t ^ 2 := by
  let a := ρ⁻¹
  have ha : 0 < a := by unfold a; positivity
  have heq : a*ρ = 1 := inv_mul_cancel₀ hρ.ne'
  have hc : 0 < κ / a := by positivity
  have ht : 0 < a^2*T := by positivity
  have hs' : Tendsto (fun t => ∑ j, (a*w j t) * (a*z j t)) atTop (𝓝 (a^2*T)) := by
    refine (hs.const_mul (a^2)).congr' ?_
    filter_upwards with t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hD' (j) : Tendsto (fun t => D j t / a) atTop (𝓝 (κ / a / 2)) := by
    rw [div_right_comm]
    exact (hD j).div_const a
  have hC' (j) : Tendsto (fun t => C j t / a) atTop (𝓝 (κ / a)) := (hC j).div_const a
  have hz' (j) : Tendsto (fun t => a*z j t) atTop (𝓝 0) := by simpa using (hz j).const_mul a
  have hwd' (j) : Tendsto (fun t => a*wd j t) atTop (𝓝 0) := by simpa using (hwd j).const_mul a
  let d := Tails.dynamics (g := g) (L := fun t => a^2 * L t) (Ld := fun t => a^2 * Ld t)
     hc ht (by
       filter_upwards [htail] with t ht'
       refine ⟨mul_nonneg (sq_nonneg _) ht'.1,ht'.2.1.const_mul _,?_⟩
       intro j
       obtain ⟨hw,hh,dw,dz,hid,hb⟩ := ht'.2.2 j
       have hpos : 1 ≤ (a*w j t)^2 - (a*z j t)^2 := by
         rw [mul_pow,mul_pow,← mul_sub]
         exact (show 1 = a^2 * ρ^2 by rw [← mul_pow,heq,one_pow]).le.trans
           (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
       have hzid : -(a*w j t)*(g t + C j t / a * (a*z j t)) =
           a * (-w j t * (g t + C j t * z j t)) := by field_simp
       rw [hzid]
       refine ⟨by nlinarith [mul_nonneg ha.le hw,sq_nonneg (a*z j t)],hpos,
         dw.const_mul a,dz.const_mul a,?_,?_⟩
       · convert! congrArg (fun x => a^2*x) hid using 1
         · ring
         · field_simp
       · rw [mul_pow,← mul_neg]
         exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)) hz' hwd' hD' hC' hs'
  apply eventually_all.mpr
  intro j
  have hw : Tendsto (fun t => a*w j t) atTop atTop := Rates.each_diverges d j
  filter_upwards [hw.eventually (eventually_ge_atTop (a*2)),
    (hz j).eventually (Metric.ball_mem_nhds (0:ℝ) one_pos)] with t hw' hz''
  have h2 := le_of_mul_le_mul_left hw' ha
  rw [Real.dist_eq,sub_zero] at hz''
  exact ⟨by linarith,by nlinarith [sq_abs (z j t),abs_nonneg (z j t)]⟩

section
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
theorem individual_rates {ρ : ℝ} (hρ : 0 < ρ)
    (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hT : 0 < T)
    (hΓ : Γ = deriv (deriv σ) 0 * ∑ i, r i * x₀ i ^ 2)
    (hn : Γ ≠ 0) (he : ε = Real.sign Γ)
    (htail : ∀ᶠ t in atTop, 0 ≤ L t ∧ HasDerivAt L (Ld t) t ∧ ∀ j,
      0 ≤ w j t ∧ ρ^2 ≤ w j t ^ 2 - z j t ^ 2 ∧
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
  have big := eventual (L := L) (Ld := Ld) (g := g) hρ hk hT (by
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
      exact hb) hz hwd hD hC hs
  refine Asymptotics.individual_rates hσ h0 hT hΓ hn he (L := L) (Ld := Ld) ?_ hz hx hR hs j
  filter_upwards [htail,big] with t ht hb
  exact ⟨ht.1,ht.2.1,fun k => ⟨(hb k).1,(hb k).2,(ht.2.2 k).2.2⟩⟩

end
end Divergence.EnlargedRates
