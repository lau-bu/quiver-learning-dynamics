import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometry of the lifted model, the BoolQ inequalities, and the
spectral gap for reconstruction in paired principal coordinates. -/
open Set
open scoped RealInnerProductSpace
namespace Divergence.Geometry

/-- In real rank one the normalized tuples form a compact product.
Each vertex is allowed its own number of incoming coordinates. -/
theorem sphere_product_compact {ι : Type*} (m : ι → ℕ) :
    IsCompact {x : (i : ι) → EuclideanSpace ℝ (Fin (m i)) | ∀ i, ‖x i‖ = 1} := by
  simpa [Set.pi, Metric.mem_sphere, dist_zero_right, Set.ofPred_forall] using
    (isCompact_univ_pi (fun i => isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m i))) 1))

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For a root vector v, let A be the map from its free parameters to
the unnormalized path vector. The two inner product identities express
the adjoint update and tangency to the sphere, respectively. -/
theorem root_drift (v : ℝ → E) (A : E →ₗ[ℝ] F) (G : F) (v' : E) (t d Gd : ℝ)
    (hd : 0 < d) (hG : Gd < 0) (hv : HasDerivAt v v' t)
    (hupdate : ∀ u, ⟪u, v'⟫ = d * ⟪A u, G⟫)
    (htan : ⟪d • A (v t), G⟫ + d * Gd = 0) :
    HasDerivAt (fun s => ‖v s‖ ^ 2) (-2 * d * Gd) t ∧ 0 < -2 * d * Gd := by
  rw [real_inner_smul_left] at htan
  constructor
  · have hi := hv.inner ℝ hv
    simp only [real_inner_self_eq_norm_sq, real_inner_comm (v t) v', hupdate] at hi
    convert! hi using 1
    linarith
  · exact mul_pos_of_neg_of_neg (by linarith) hG

/-- Real rank-one tangent projection. -/
theorem projected_tangent (B D : E) (hB : ‖B‖ = 1) :
    ⟪B, D - ⟪B,D⟫ • B⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hB]
  ring

/-- The real rank-one polar update is defined for every step size. -/
theorem step_norm (B T : E) (η : ℝ) (hB : ‖B‖ = 1) (ht : ⟪B,T⟫ = 0) :
    ‖B - η • T‖ ^ 2 = 1 + η ^ 2 * ‖T‖ ^ 2 ∧ B - η • T ≠ 0 := by
  have h : ‖B - η • T‖ ^ 2 = 1 + η ^ 2 * ‖T‖ ^ 2 := by
    rw [norm_sub_sq_real, hB, real_inner_smul_right, ht, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  refine ⟨h, fun hz => ?_⟩
  rw [hz, norm_zero] at h
  nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg ‖T‖)]

/-- Membership of the two triples printed in Section 10. These are
exact decimals. Membership of the binary checkpoints is checked separately. -/
theorem boolq_membership :
    (let z : ℝ := 0.095395
     let a : ℝ := 0.680931
     let w : ℝ := 0.715969
     0.09 ≤ z ∧ z ≤ 0.70 ∧ 0.740 - 0.700*z ≤ a ∧ a ≤ 0.640 + 0.750*z ∧
       0.665 + 0.480*z ≤ w ∧ w ≤ 0.610 + 2.200*z) ∧
    ((0.70 : ℝ) ≤ 4.443859 ∧ (0 : ℝ) ≤ 1.920800 ∧ (1 : ℝ) ≤ 9.221592) := by
  norm_num

/-- Positive inward component on w = 1, given the coefficient bounds
from the data in Appendix A. -/
theorem boolq_inward (s k g H h J m : ℝ) (hs : 0 ≤ s) (hk : 0.33 ≤ k)
    (hg : 0.19 ≤ g) (hc : -0.615 ≤ H - h - m) (hj : 0.26 ≤ H - J) :
    0 < k*s^3 + (H-h-m)*s^2 + 2*g*s + H-J := by
  have hq : 0 < 0.33*s^2 - 0.615*s + 0.38 := by
    nlinarith [sq_nonneg (s - 41/44)]
  linarith only [hj, mul_nonneg hs hq.le, mul_le_mul_of_nonneg_right hk (pow_nonneg hs 3),
    mul_le_mul_of_nonneg_right hc (sq_nonneg s), mul_le_mul_of_nonneg_right hg hs]

/-- Negative normal speed at the missing face. -/
theorem boolq_normal (α β g h : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hunit : α^2 + β^2 = 1) (hg : 0.19 ≤ g) (hh : 0.47 ≤ h) :
    -(g*α+h*β)/2 ≤ -0.095 := by
  have hp : 1 ≤ α + β := by nlinarith [mul_nonneg ha hb]
  linarith [mul_le_mul_of_nonneg_right hg ha, mul_le_mul_of_nonneg_right hh hb]

/-- Appendix A. Once w ≥ 1 the comparison inequality precludes a
finite positive chart coordinate throughout the next 8 units of time.
Apply the mean value theorem to the reciprocal. -/
theorem boolq_chart_time (w v : ℝ → ℝ) (a : ℝ)
    (h : ∀ t ∈ Icc a (a + 8), 1 ≤ w t ∧ HasDerivAt w (v t) t ∧
      0.268*w t + 0.47*((w t)^2-1) ≤ 2*v t) : False := by
  have hder (t : ℝ) (ht : t ∈ Icc a (a + 8)) :
      HasDerivAt (fun x => (w x)⁻¹) (-v t / (w t)^2) t :=
    (h t ht).2.1.inv (by linarith [(h t ht).1])
  have hlt : a < a + 8 := by linarith
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun x => (w x)⁻¹)
    (fun x => -v x / (w x)^2) hlt
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder x (Ioo_subset_Icc_self hx))
  obtain ⟨hw, _, hv⟩ := h t (Ioo_subset_Icc_self ht)
  have hp : 0 < w t := by linarith
  have hd : -v t / (w t)^2 ≤ -(1/8) := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (w t - 1)]
  have h0 : (w a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (h a (left_mem_Icc.mpr hlt.le)).1
  have h1 : 0 < (w (a + 8))⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le zero_lt_one (h _ (right_mem_Icc.mpr hlt.le)).1)
  rw [he, show a + 8 - a = 8 by ring] at hd
  linarith

/-- Spectral gap in Corollary 10. With zero-based indices, the smaller
eigenvalue of pair j has index 2j+1. Compare the omitted directions of
the leading plane with any omission of one direction from each pair. -/
theorem pair_gap (ev omitted : ℕ → ℝ) (r : ℕ) (hr : 2 ≤ r)
    (hs : StrictAntiOn ev (Iio (2*r)))
    (ho : ∀ j < r, omitted j = ev (2*j) ∨ omitted j = ev (2*j+1)) :
    (∑ j ∈ Finset.range r, ev (r+j)) / (2*r : ℝ) <
      (∑ j ∈ Finset.range r, ev (2*j+1)) / (2*r : ℝ) ∧
    (∑ j ∈ Finset.range r, ev (2*j+1)) / (2*r : ℝ) ≤
      (∑ j ∈ Finset.range r, omitted j) / (2*r : ℝ) := by
  have hp : 0 < (2*r : ℝ) := by
    have : 0 < r := by omega
    positivity
  constructor
  · apply (div_lt_div_iff_of_pos_right hp).2
    apply Finset.sum_lt_sum
    · intro j hj
      have := Finset.mem_range.mp hj
      apply hs.antitoneOn <;> first | omega | (rw [Set.mem_Iio]; omega)
    · exact ⟨0, Finset.mem_range.mpr (by omega), hs (show 2*0+1 < 2*r by omega) (show r+0 < 2*r by omega) (by omega)⟩
  · apply (div_le_div_iff_of_pos_right hp).2
    apply Finset.sum_le_sum
    intro j hj
    rcases ho j (Finset.mem_range.mp hj) with he | he
    · rw [he]
      have := Finset.mem_range.mp hj
      apply hs.antitoneOn <;> first | omega | (rw [Set.mem_Iio]; omega)
    · exact he.ge

end Divergence.Geometry
