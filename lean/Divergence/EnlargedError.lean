import Divergence.EnlargedRegression

/-! Uniform upper estimate used to place boxes inside the regression
region. A Lipschitz estimate for the loss is enough if the affine ball
radius is proportional to the inverse square root of the width. -/
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.EnlargedError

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


theorem upper [FiniteDimensional ℝ U]
    (X : U →L[ℝ] V) (β : U) (y r : ι → ℝ)
    {σ : ℝ → ℝ} {ε : ℝ} (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    (he : ε ^ 2 = 1) (hr : ∀ i, r i = deriv σ 0 * X β i - y i) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type} [Fintype J] (u : U) (w z : J → ℝ),
      let Δ := Partials.loss ε σ y w z (X u) - (∑ i, r i ^ 2) / 2
      let T := ∑ j, w j * z j
      let q := ∑ j, w j * z j ^ 2
      let s := q + ‖T • u - β‖
      ‖u‖ ≤ 2 → (∀ j, |z j| ≤ 2 ∧ 0 ≤ w j) → s ≤ 1 → Δ ≤ K*s := by
  let A := deriv σ 0 • X
  let rv : V := WithLp.toLp 2 r
  obtain ⟨b, hb1, hjet⟩ := JetBounds.estimates hσ h0 he X 2
  let B := max b ‖A‖
  have hB : 0 < B := zero_lt_one.trans_le (hb1.trans (le_max_left _ _))
  refine ⟨B * (B + 2*‖rv‖)/2,by positivity,?_⟩
  intro J _ u w z Δ T q s hu hwz hs
  let Rv : V := WithLp.toLp 2 (Partials.residual ε σ y w z (X u))
  have hw (j : J) := (hwz j).2
  have hq : 0 ≤ q := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hs0 : 0 ≤ s := add_nonneg hq (norm_nonneg _)
  have he₁ : ‖Rv - rv - A (T • u - β)‖ ≤ b * q := by
    refine Bounds.response hw (residual_eq hr ε u w z) ?_
    intro j
    exact (hjet u 0 (z j) hu (by simp) (hwz j).1).1
  have he₂ : ‖Rv - rv‖ ≤ B * s := by
    calc
      _ ≤ ‖Rv - rv - A (T • u - β)‖ + ‖A (T • u - β)‖ := norm_le_norm_sub_add _ _
      _ ≤ b*q + ‖A‖*‖T • u - β‖ := add_le_add he₁ (A.le_opNorm _)
      _ ≤ B * s := by
        unfold s
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hdef : Δ = (‖Rv‖ ^ 2 - ‖rv‖ ^ 2) / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sub_div]
    rfl
  have hplus : ‖Rv‖ + ‖rv‖ ≤ B + 2*‖rv‖ := by
    linarith only [norm_le_norm_sub_add Rv rv,he₂,mul_le_mul_of_nonneg_left hs hB.le]
  have hminus := (le_abs_self _).trans ((abs_norm_sub_norm_le Rv rv).trans he₂)
  rw [hdef,sq_sub_sq]
  linarith only [mul_le_mul hminus hplus (by positivity) (by positivity)]

end Divergence.EnlargedError
