import Divergence.Bounds
import Divergence.JetBounds
import Divergence.Regression
import Divergence.Partials

/-! Pointwise estimates on the regression region of Theorem 1(ii).
The residual in the objective uses the Euclidean norm. The neighborhood
test uses the sup norm on the same finite vector of residuals. -/

open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.Static

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {ι J : Type*} [Fintype ι] [Fintype J]
  {σ : ℝ → ℝ} {ε c : ℝ} {X : U →L[ℝ] EuclideanSpace ℝ ι}

local notation "V" => EuclideanSpace ℝ ι

omit [Fintype ι] in
private theorem lift_sum (f : J → V) (i : ι) :
    (∑ j, f j) i = ∑ j, f j i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private theorem residual_eq {β : U} {y r : ι → ℝ}
    (hr : ∀ i, r i = deriv σ 0 * X β i - y i)
    (ε : ℝ) (u : U) (w z : J → ℝ) :
    (WithLp.toLp 2 (Partials.residual ε σ y w z (X u)) : V) - WithLp.toLp 2 r =
      (∑ j, w j • JetBounds.F σ ε X u (z j)) - (deriv σ 0 • X) β := by
  ext i
  rw [PiLp.sub_apply, PiLp.sub_apply, lift_sum]
  simp only [PiLp.smul_apply, smul_eq_mul, smul_apply,
    JetBounds.F, Partials.residual, hr]
  ring

private theorem loss_gap {β u : U} {y r : ι → ℝ} {w z : J → ℝ}
    (hr : ∀ i, r i = deriv σ 0 * X β i - y i)
    (horth : ∀ v, ∑ i, r i * X v i = 0)
    (hw : ∀ j, 0 ≤ w j)
    (hlower : ∀ j, c * z j ^ 2 ≤ ∑ i, r i * (ε * σ (ε * z j * X u i))) :
    let R := Partials.residual ε σ y w z (X u)
    let Δ := Partials.loss ε σ y w z (X u) - (∑ i, r i ^ 2) / 2
    ‖(WithLp.toLp 2 R : V) - WithLp.toLp 2 r‖ ^ 2 / 2 + c * ∑ j, w j * z j ^ 2 ≤ Δ := by
  let F : ι → J → ℝ := fun i j => ε * σ (ε * z j * X u i)
  have hort : ∑ i, ((r + y) i - y i) * (r + y) i = 0 := by
    calc
      _ = deriv σ 0 * ∑ i, r i * X β i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Pi.add_apply, add_sub_cancel_right, hr]
        ring
      _ = 0 := by rw [horth, mul_zero]
  have h := Regression.gap_lower_bound y (r + y)
    (Partials.residual ε σ y w z (X u)) F w z c (fun _ => rfl) hort hw
    (by simpa only [Pi.add_apply, add_sub_cancel_right] using hlower)
  simp only [Pi.add_apply, add_sub_cancel_right] at h
  intro R Δ
  rw [EuclideanSpace.real_norm_sq_eq]
  exact h


/-- The five uniform estimates needed to preserve the region and prove
convergence of predictions. The scalar G bounds the directional
derivative along the affine coefficient vector. -/
theorem estimates [FiniteDimensional ℝ U] (J : Type*) [Fintype J]
    (X : U →L[ℝ] V) (hX : Function.Injective X) (β : U) (y r : ι → ℝ)
    {σ : ℝ → ℝ} {ε c : ℝ} (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    (hb : deriv σ 0 ≠ 0) (hc : 0 < c) (he : ε ^ 2 = 1)
    (hr : ∀ i, r i = deriv σ 0 * X β i - y i)
    (horth : ∀ v, ∑ i, r i * X v i = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : U) (w z : J → ℝ) (G : ℝ),
      let R := Partials.residual ε σ y w z (X u)
      let Δ := Partials.loss ε σ y w z (X u) - (∑ i, r i ^ 2) / 2
      let T := ∑ j, w j * z j
      let q := ∑ j, w j * z j ^ 2
      ‖u - β‖ ≤ 1 → |T - 1| ≤ 1 / 2 → ‖R - r‖ ≤ 1 →
      (∀ j, |z j| ≤ 1 ∧ 1 ≤ w j) → Δ ≤ 1 → 0 ≤ G →
      (∀ v, |∑ j, w j * (∑ i, R i * (z j * deriv σ (ε * z j * X u i) * X v i))| ≤ G * ‖v‖) →
      (∀ j, c * z j ^ 2 ≤ ∑ i, r i * (ε * σ (ε * z j * X u i))) →
      c * q ≤ Δ ∧ ‖R - r‖ ^ 2 / 2 ≤ Δ ∧
      |‖u‖ ^ 2 - (‖u‖ ^ 2 - ∑ j, z j ^ 2)| ≤ K * Δ ∧
      ‖T • u - β‖ ^ 2 ≤ K * Δ ∧ Δ ^ 2 ≤ K * (q + G ^ 2) := by
  let A := deriv σ 0 • X
  have hi : Function.Injective A := by
    intro u v h
    apply hX
    exact smul_right_injective V hb h
  let rv : V := WithLp.toLp 2 r
  let M := max (1 + ‖β‖) (Real.sqrt (2 + ‖rv‖ ^ 2))
  have hM : 1 ≤ M :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_left _ _)
  obtain ⟨a, ha, hbound⟩ := Bounds.full_column A hi
  obtain ⟨b, _, hjet⟩ := JetBounds.estimates hσ h0 he X M
  let B := max a (max b M)
  have haB : a ≤ B := le_max_left _ _
  have hbB : b ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hMB : M ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K, hK, hstat⟩ := Bounds.estimates (U := U) (Y := V) hc (ha.trans haB)
  refine ⟨max K (1 / c), hK.trans_le (le_max_left _ _), ?_⟩
  intro u w z G R Δ T q hu ht _ hwz hΔ hG hg hlower
  let Rv : V := WithLp.toLp 2 R
  have hw (j : J) := zero_le_one.trans (hwz j).2
  have hq : 0 ≤ q := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hgap : ‖Rv - rv‖ ^ 2 / 2 + c * q ≤ Δ := loss_gap hr horth hw hlower
  have hdef : Δ = (‖Rv‖ ^ 2 - ‖rv‖ ^ 2) / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sub_div]
    rfl
  have huM : ‖u‖ ≤ M := by
    have htri : ‖u‖ ≤ ‖u-β‖ + ‖β‖ := by simpa using norm_add_le (u-β) β
    exact (htri.trans (add_le_add_left hu _)).trans (le_max_left _ _)
  have hRM : ‖Rv‖ ≤ M := by
    apply le_trans _ (le_max_right _ _)
    apply Real.le_sqrt_of_sq_le
    linarith only [hdef, hΔ]
  have hs (j : J) := hjet u Rv (z j) huM hRM ((hwz j).1.trans hM)
  have he₁ : ‖Rv - rv - A (T • u - β)‖ ≤ B * q := by
    refine Bounds.response hw (residual_eq hr ε u w z) ?_
    intro j
    exact (hs j).1.trans (mul_le_mul_of_nonneg_right hbB (sq_nonneg _))
  have he₂ : ∀ v, |T * ⟪Rv, A v⟫| ≤ (G + B * q) * ‖v‖ := by
    refine Bounds.derivative (D := fun j v => JetBounds.D σ ε X u (z j) Rv v) hw hg ?_
    intro j v
    exact ((hs j).2 v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbB (sq_nonneg _)) (norm_nonneg _))
  have hT := abs_le.mp ht
  obtain ⟨hc1, hc2⟩ := hstat A β u rv Rv q T Δ G
    (fun v => (hbound v).trans (mul_le_mul_of_nonneg_right haB (norm_nonneg _)))
    hq (by linarith) (by linarith) hdef hΔ hgap he₁ he₂ hG (hRM.trans hMB)
  have hqΔ : c * q ≤ Δ := (le_add_of_nonneg_left (by positivity)).trans hgap
  have hΔ0 := (mul_nonneg hc.le hq).trans hqΔ
  have hsup : ‖R - r‖ ≤ ‖Rv - rv‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => PiLp.norm_apply_le (Rv - rv) i)
  refine ⟨hqΔ, ?_, ?_, hc1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ0),
    hc2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · linarith only [pow_le_pow_left₀ (norm_nonneg _) hsup 2, hgap, mul_nonneg hc.le hq]
  · rw [sub_sub_cancel, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hz : ∑ j, z j ^ 2 ≤ q := Finset.sum_le_sum fun j _ =>
      le_mul_of_one_le_left (sq_nonneg _) (hwz j).2
    apply hz.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right K (1 / c)) hΔ0)
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact hqΔ

end Divergence.Static
