import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for the local regression argument of Theorem 1(ii).
The map X includes the factor σ′(0). Two Taylor remainders are controlled
by q, the sum of the weighted squares of the unit inputs. -/

open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.Bounds

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem scalar_square {q G D A C Δ : ℝ}
    (hq : 0 ≤ q) (hD : 0 < D) (hδ : 0 ≤ Δ) (hqd : q ≤ D)
    (h : Δ ≤ A * G + C * q) :
    Δ ^ 2 ≤ 2 * (A ^ 2 + C ^ 2 * D) * (q + G ^ 2) := by
  calc
    Δ ^ 2 ≤ (A * G + C * q) ^ 2 := pow_le_pow_left₀ hδ h _
    _ ≤ 2 * (A ^ 2 * G ^ 2 + C ^ 2 * q ^ 2) := by
      nlinarith only [sq_nonneg (A * G - C * q)]
    _ ≤ 2 * (A ^ 2 * G ^ 2 + C ^ 2 * (q * D)) := by
      have hqq : q ^ 2 ≤ q * D := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hqd hq
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hqq (sq_nonneg _))) (by norm_num)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (sq_nonneg A) hq,
        mul_nonneg (mul_nonneg (sq_nonneg C) hD.le) (sq_nonneg G)]

/-- The constants are uniform over all states and all full-column-rank
maps satisfying the specified norm bound. -/
theorem estimates {c B : ℝ} (hc : 0 < c) (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : U →L[ℝ] Y) (β u : U) (r R : Y) (q T Δ G : ℝ),
    (∀ v, ‖v‖ ≤ B * ‖X v‖) → 0 ≤ q → 1 / 2 ≤ T → T ≤ 2 →
    Δ = (‖R‖ ^ 2 - ‖r‖ ^ 2) / 2 → Δ ≤ 1 → ‖R - r‖ ^ 2 / 2 + c * q ≤ Δ →
    ‖R - r - X (T • u - β)‖ ≤ B * q →
    (∀ v, |T * ⟪R, X v⟫| ≤ (G + B * q) * ‖v‖) → 0 ≤ G → ‖R‖ ≤ B →
    ‖T • u - β‖ ^ 2 ≤ K * Δ ∧ Δ ^ 2 ≤ K * (q + G ^ 2) := by
  have hB0 : 0 < B := by linarith
  let D := 1 / c
  let P := B * (2 + B * D)
  let A := 2 * P
  let C := B ^ 2 + 2 * B * P
  let H := 2 * (A ^ 2 + C ^ 2 * D)
  have hD : 0 < D := by unfold D; positivity
  have hP : 0 < P := by unfold P; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨P ^ 2 + H, by positivity, ?_⟩
  intro X β u r R q T Δ G hX hq hT _ hΔ hδ hgap he hg hG hR
  let v := T • u - β
  have hcq := mul_nonneg hc.le hq
  have hΔ0 : 0 ≤ Δ := by linarith only [hgap, hcq, sq_nonneg ‖R - r‖]
  have hsq := Real.sq_sqrt hΔ0
  have hroot : Real.sqrt Δ ≤ 1 := by
    nlinarith only [hsq, hδ, Real.sqrt_nonneg Δ]
  have hsmall : Δ ≤ Real.sqrt Δ := by
    nlinarith only [hsq, mul_nonneg (Real.sqrt_nonneg Δ) (sub_nonneg.mpr hroot)]
  have hqroot : q ≤ D * Real.sqrt Δ := by
    rw [show D * Real.sqrt Δ = Real.sqrt Δ / c by unfold D; ring]
    apply (le_div_iff₀ hc).mpr
    linarith only [hgap, sq_nonneg ‖R - r‖, hsmall]
  have hres : ‖R-r‖ ≤ 2 * Real.sqrt Δ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    nlinarith only [hsq, hgap, hcq, hΔ0]
  have hv : ‖v‖ ≤ P * Real.sqrt Δ := by
    have htri : ‖X v‖ ≤ ‖R-r‖ + ‖R-r-X v‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (R-r) (R-r-X v)
    calc
      ‖v‖ ≤ B * ‖X v‖ := hX v
      _ ≤ B * (2 * Real.sqrt Δ + B * (D * Real.sqrt Δ)) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add hres
          (he.trans (mul_le_mul_of_nonneg_left hqroot hB0.le)))) hB0.le
      _ = P * Real.sqrt Δ := by unfold P; ring
  constructor
  · calc
      ‖v‖ ^ 2 ≤ (P * Real.sqrt Δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv _
      _ = P ^ 2 * Δ := by rw [mul_pow, hsq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hH) hΔ0
  have hv' := hv.trans (mul_le_of_le_one_right hP.le hroot)
  have hpair : ⟪R, X v⟫ ≤ 2 * ((G + B * q) * P) := by
    have h := (hg v).trans (mul_le_mul_of_nonneg_left hv' (by positivity))
    rw [abs_mul, abs_of_pos (show 0 < T by linarith)] at h
    nlinarith only [h, le_abs_self ⟪R, X v⟫,
      mul_nonneg (sub_nonneg.mpr hT) (abs_nonneg ⟪R, X v⟫)]
  have herr : ⟪R, R-r-X v⟫ ≤ B * (B * q) :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hR he (norm_nonneg _) hB0.le))
  rw [inner_sub_right] at herr
  have hupper : Δ ≤ ⟪R, R-r⟫ := by
    rw [hΔ, inner_sub_right, real_inner_self_eq_norm_sq]
    nlinarith only [(le_abs_self _).trans (abs_real_inner_le_norm R r),
      sq_nonneg (‖R‖ - ‖r‖)]
  have hbound : Δ ≤ A * G + C * q := by
    unfold A C
    linarith only [hupper, herr, hpair]
  have hqd := hqroot.trans (mul_le_of_le_one_right hD.le hroot)
  exact (scalar_square hq hD hΔ0 hqd hbound).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg P)) (by positivity))


/-- Full column rank supplies the lower bound on X in finite dimension. -/
theorem full_column [FiniteDimensional ℝ U] (X : U →L[ℝ] Y) (hX : Function.Injective X) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ v, ‖v‖ ≤ B * ‖X v‖ := by
  obtain ⟨b, _, hb⟩ := X.toLinearMap.injective_iff_antilipschitz.mp hX
  refine ⟨max 1 (b : ℝ), le_max_left _ _, fun v => ?_⟩
  have h : ‖v‖ ≤ (b : ℝ) * ‖X v‖ := by
    simpa using hb.le_mul_dist v 0
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

variable {J : Type*} [Fintype J] {B G : ℝ} {w z : J → ℝ}
  {X : U →L[ℝ] Y} {R r : Y} {u β : U}

/-- Sum the individual second-order response estimates. -/
theorem response {F : J → Y} (hw : ∀ j, 0 ≤ w j)
    (hR : R - r = (∑ j, w j • F j) - X β)
    (hF : ∀ j, ‖F j - z j • X u‖ ≤ B * z j ^ 2) :
    ‖R - r - X ((∑ j, w j * z j) • u - β)‖ ≤ B * ∑ j, w j * z j ^ 2 := by
  have he : R - r - X ((∑ j, w j * z j) • u - β) =
      ∑ j, w j • (F j - z j • X u) := by
    rw [hR, map_sub, map_smul, sub_sub_sub_cancel_right]
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [he, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw j), mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hF j) (hw j)

/-- The derivative D j is paired with the current residual, which is
held fixed in each unit. The first bound is the norm estimate on the
full derivative in the input direction. -/
theorem derivative {D : J → U → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hd : ∀ v, |∑ j, w j * D j v| ≤ G * ‖v‖)
    (hD : ∀ j v, |D j v - z j * ⟪R, X v⟫| ≤ B * z j ^ 2 * ‖v‖) :
    ∀ v, |(∑ j, w j * z j) * ⟪R, X v⟫| ≤ (G + B * ∑ j, w j * z j ^ 2) * ‖v‖ := by
  intro v
  let d := ∑ j, w j * D j v
  let e := ∑ j, w j * (D j v - z j * ⟪R, X v⟫)
  have he : d - e = (∑ j, w j * z j) * ⟪R, X v⟫ := by
    simp only [d, e, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, sub_sub_cancel, Finset.sum_mul]
  rw [← he, add_mul]
  refine (abs_sub _ _).trans (add_le_add (hd v) ?_)
  unfold e
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul, abs_of_nonneg (hw j)]
  exact (mul_le_mul_of_nonneg_left (hD j v) (hw j)).trans (by exact le_of_eq (by ring))

end Divergence.Bounds
