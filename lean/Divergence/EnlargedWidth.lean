import Divergence.EnlargedGeometry
import Divergence.EnlargedStatic

/-! Taylor bounds uniform in the number of units, over a whole cap of
directions rather than a neighborhood of a fixed affine coefficient. -/
open Filter Topology
noncomputable section
namespace Divergence.EnlargedWidth
open EnlargedGeometry

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {ι : Type} [Fintype ι]
  {X : U →L[ℝ] EuclideanSpace ℝ ι} {β : U} {r : ι → ℝ} {σ : ℝ → ℝ} {ε : ℝ}

theorem scaled (q : ℝ → ℝ) (ε : ℝ) (x R : ι → ℝ) {a : ℝ} (ha : 0 < a) (z : ℝ) :
    Jet.weight q ε (fun i => a * x i) R (z/a) = a^2 * Jet.weight q ε x R z := by
  unfold Jet.weight
  rw [mul_left_comm (a^2),Finset.mul_sum (a := a^2)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show ε * (z/a) * (a*x i) = ε*z*x i by field_simp]
  ring

theorem width (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    (he : ε ^ 2 = 1) (hβ : β ≠ 0)
    (hΓ : 0 < ε * deriv (deriv σ) 0 * ∑ i, r i * X β i ^ 2)
    (ho : ∀ u, ∑ i, r i * X u i = 0) :
    ∃ d c : ℝ, 0 < d ∧ d ≤ 1/2 ∧ d ≤ ‖β‖/2 ∧ 0 < c ∧
    ∀ (u : U) (R : ι → ℝ) (z : ℝ), 1 ≤ ‖u‖ → ‖u‖ ≤ 2 →
      angle β u ≤ d*‖u‖ → |z| ≤ d →
      c*z^2 ≤ ∑ i, r i * (ε * σ (ε * z * X u i)) ∧
      (‖R-r‖ ≤ d → c*z^2 ≤ z*(∑ i, R i * (deriv σ (ε*z*X u i) * X u i)) -
        (∑ i, R i * (ε * σ (ε*z*X u i)))) := by
  obtain ⟨b,hb,hne⟩ := Jet.positive_near hσ h0 ε (X β) r hΓ
  let P : U × (ι → ℝ) × ℝ → (ι → ℝ) × (ι → ℝ) × ℝ := fun p => ((X p.1).ofLp,p.2)
  have hp : Continuous P := by unfold P; fun_prop
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp
    ((hp.continuousAt (x := (β,r,0))).tendsto.eventually hne)
  let d := min (δ/2) (min (1/2) (min (‖β‖/2) (δ*‖β‖/4)))
  have hpβ := norm_pos_iff.mpr hβ
  have hd : 0 < d := by unfold d; positivity
  have hsmall : d ≤ δ/2 ∧ d ≤ 1/2 ∧ d ≤ ‖β‖/2 ∧ d ≤ δ*‖β‖/4 := by
    rw [← le_min_iff,← le_min_iff,← le_min_iff]
  have hlt : d < δ := by linarith [hsmall.1]
  let c := b/‖β‖^2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨d,c,hd,hsmall.2.1,hsmall.2.2.1,hc,?_⟩
  intro u R z hu hv hcap hz
  have hu0 : 0 < ‖u‖ := by linarith
  let a := ‖β‖/‖u‖
  have ha : 0 < a := by unfold a; positivity
  have hdist : ‖a • u - β‖ ≤ d := by
    apply le_of_mul_le_mul_left _ hu0
    rw [← Real.norm_of_nonneg hu0.le, ← norm_smul, smul_sub, smul_smul]
    rw [show ‖u‖ * a = ‖β‖ by unfold a; field_simp, Real.norm_of_nonneg hu0.le,mul_comm ‖u‖]
    exact hcap
  have hz' : |z/a| < δ := by
    rw [abs_div,abs_of_pos ha,div_lt_iff₀ ha]
    unfold a
    rw [← mul_div_assoc,lt_div_iff₀ hu0]
    nlinarith only [mul_le_mul_of_nonneg_left hv (abs_nonneg z),hz,hsmall.2.2.2,mul_pos hδ hpβ]
  have hbnd (R : ι → ℝ) (hr : ‖R-r‖ ≤ d) :
      b < a^2 * Jet.weight (Jet.Q σ) ε (X u) r z ∧
      b < a^2 * Jet.weight (fun t => Jet.K σ t - Jet.Q σ t) ε (X u) R z := by
    have hmem : (a • u,R,z/a) ∈ Metric.ball (β,r,(0:ℝ)) δ := by
      rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,
        dist_eq_norm,dist_eq_norm,Real.dist_eq,sub_zero]
      exact ⟨hdist.trans_lt hlt,hr.trans_lt hlt,hz'⟩
    have hh := ball hmem
    rw [← scaled _ _ _ _ ha,← scaled _ _ _ _ ha]
    simp only [P,Set.mem_ofPred_eq,map_smul] at hh
    exact hh
  have low (q : ℝ) (hq : b < a^2 * q) : c ≤ q := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    apply le_trans _ hq.le
    have hab : a ≤ ‖β‖ := div_le_self hpβ.le hu
    calc
      a^2*c ≤ ‖β‖^2*c := by gcongr
      _ = b := by unfold c; field_simp
  constructor
  · have eq := (Jet.pair_expansion h0 he (X u) r z).1
    rw [ho,mul_zero,zero_mul,zero_add] at eq
    rw [eq]
    exact mul_le_mul_of_nonneg_right (low _ (hbnd r (by simpa using hd.le)).1) (sq_nonneg _)
  · intro hr
    rw [(Jet.pair_expansion h0 he (X u) R z).2.2]
    exact mul_le_mul_of_nonneg_right (low _ (hbnd R hr).2) (sq_nonneg _)

end Divergence.EnlargedWidth
