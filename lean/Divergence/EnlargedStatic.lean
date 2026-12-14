import Divergence.Bounds
import Divergence.JetBounds
import Divergence.Regression
import Divergence.Partials

/-! Pointwise estimates on the regression region of Theorem 1(ii).
The residual in the objective uses the Euclidean norm. The neighborhood
test uses the sup norm on the same finite vector of residuals. -/

open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.EnlargedStatic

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


/-- The uniform estimates needed to preserve the region and prove
convergence of predictions. The scalar G bounds the directional
derivative along the affine coefficient vector. -/
theorem estimates [FiniteDimensional ℝ U]
    (X : U →L[ℝ] V) (hX : Function.Injective X) (β : U) (y r : ι → ℝ)
    {σ : ℝ → ℝ} {ε c : ℝ} (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    {γ : ℝ} (hγ : 0 < γ) (hb : deriv σ 0 ≠ 0) (hc : 0 < c) (he : ε ^ 2 = 1)
    (hr : ∀ i, r i = deriv σ 0 * X β i - y i)
    (horth : ∀ v, ∑ i, r i * X v i = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type} [Fintype J] (u : U) (w z : J → ℝ) (G : ℝ),
      let R := Partials.residual ε σ y w z (X u)
      let Δ := Partials.loss ε σ y w z (X u) - (∑ i, r i ^ 2) / 2
      let T := ∑ j, w j * z j
      let q := ∑ j, w j * z j ^ 2
      ‖u‖ ≤ 2 →
      (∀ j, |z j| ≤ 1 ∧ 0 ≤ w j) → Δ ≤ 1 → 0 ≤ G →
      (∀ v, |∑ j, w j * (∑ i, R i * (z j * deriv σ (ε * z j * X u i) * X v i))| ≤ G * ‖v‖) →
      (∀ j, c * z j ^ 2 ≤ ∑ i, r i * (ε * σ (ε * z j * X u i))) →
      c * q ≤ Δ ∧ ‖R - r‖ ^ 2 / 2 ≤ Δ ∧
      ‖T • u - β‖ ^ 2 ≤ K * Δ ∧ (γ ≤ T → Δ ^ 2 ≤ K * (q + G ^ 2)) := by
  let A := deriv σ 0 • X
  have hi : Function.Injective A := by
    intro u v h
    apply hX
    exact smul_right_injective V hb h
  let rv : V := WithLp.toLp 2 r
  let M := max 2 (Real.sqrt (2 + ‖rv‖ ^ 2))
  have hM : 1 ≤ M :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  obtain ⟨a, ha, hbound⟩ := Bounds.full_column A hi
  obtain ⟨b, hb1, hjet⟩ := JetBounds.estimates hσ h0 he X M
  let B := max a (max (max b M) (b/γ))
  have haB : a ≤ B := le_max_left _ _
  have hbB : b ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hMB : M ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hbγ : b / γ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K, hK, hstat⟩ := Bounds.estimates (U := U) (Y := V) hc (ha.trans haB)
  refine ⟨K + K / γ^2, by positivity, ?_⟩
  intro J _ u w z G R Δ T q hu hwz hΔ hG hg hlower
  let Rv : V := WithLp.toLp 2 R
  have hw (j : J) := (hwz j).2
  have hq : 0 ≤ q := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hgap : ‖Rv - rv‖ ^ 2 / 2 + c * q ≤ Δ := loss_gap hr horth hw hlower
  have hdef : Δ = (‖Rv‖ ^ 2 - ‖rv‖ ^ 2) / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sub_div]
    rfl
  have huM : ‖u‖ ≤ M := hu.trans (le_max_left _ _)
  have hRM : ‖Rv‖ ≤ M := by
    apply le_trans _ (le_max_right _ _)
    apply Real.le_sqrt_of_sq_le
    linarith only [hdef, hΔ]
  have hs (j : J) := hjet u Rv (z j) huM hRM ((hwz j).1.trans hM)
  have he₁ : ‖Rv - rv - A (T • u - β)‖ ≤ B * q := by
    refine Bounds.response hw (residual_eq hr ε u w z) ?_
    intro j
    exact (hs j).1.trans (mul_le_mul_of_nonneg_right hbB (sq_nonneg _))
  have he₂ : ∀ v, |T * ⟪Rv, A v⟫| ≤ (G + b * q) * ‖v‖ := by
    refine Bounds.derivative (D := fun j v => JetBounds.D σ ε X u (z j) Rv v) hw hg ?_
    intro j v
    exact (hs j).2 v
  have hqΔ : c * q ≤ Δ := (le_add_of_nonneg_left (by positivity)).trans hgap
  have hΔ0 := (mul_nonneg hc.le hq).trans hqΔ
  have hsup : ‖R - r‖ ≤ ‖Rv - rv‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => PiLp.norm_apply_le (Rv - rv) i)
  have hB : 0 ≤ B := (zero_le_one.trans ha).trans haB
  have main (H : ℝ) (hH : 0 ≤ H)
      (hp : ∀ v, |⟪Rv, A v⟫| ≤ (H + B * q) * ‖v‖) :
      ‖T • u - β‖^2 ≤ K * Δ ∧ Δ ^ 2 ≤ K * (q + H ^ 2) := by
    simpa only [one_smul] using hstat A β (T • u) rv Rv q 1 Δ H
      (fun v => (hbound v).trans (mul_le_mul_of_nonneg_right haB (norm_nonneg _)))
      hq (by norm_num) (by norm_num) hdef hΔ hgap (by simpa only [one_smul] using he₁)
      (by simpa only [one_mul] using hp) hH (hRM.trans hMB)
  refine ⟨hqΔ, ?_, ?_, ?_⟩
  · linarith only [pow_le_pow_left₀ (norm_nonneg _) hsup 2, hgap, mul_nonneg hc.le hq]
  · have h := main (‖Rv‖ * ‖A‖) (by positivity) (fun v =>
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (A.le_opNorm v)
      (norm_nonneg _)).trans (by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_right (by positivity))))
    exact h.1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hΔ0)
  · intro hT
    have h := main (G/γ) (by positivity) (by
      intro v
      have hh := he₂ v
      rw [abs_mul, abs_of_pos (hγ.trans_le hT)] at hh
      have hh' := (mul_le_mul_of_nonneg_right hT (abs_nonneg ⟪Rv, A v⟫)).trans hh
      have hh'' := (le_div_iff₀' hγ).2 hh'
      refine hh''.trans ?_
      rw [mul_div_right_comm, add_div, mul_div_right_comm]
      gcongr)
    refine h.2.trans ?_
    rw [div_pow]
    have hpos : 0 ≤ K / γ ^ 2 * q := by positivity
    have hpos' : 0 ≤ K * G ^ 2 := by positivity
    linarith only [show K * (G ^ 2 / γ ^ 2) = K / γ ^ 2 * G ^ 2 by ring, hpos, hpos']

end Divergence.EnlargedStatic
