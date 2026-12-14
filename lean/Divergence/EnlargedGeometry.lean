import Divergence.RegressionFlow

/-! The spherical cap controls the sign of the total strength. The cubic
estimate converts a single loss tolerance into a width-uniform barrier. -/
open Set Filter Topology
noncomputable section
namespace Divergence.EnlargedGeometry
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

def angle (β u : U) := ‖‖β‖ • u - ‖u‖ • β‖

theorem recover {β u : U} {T d : ℝ} (hβ : d ≤ ‖β‖/2)
    (hu : 1 ≤ ‖u‖) (hu' : ‖u‖ ≤ 2)
    (hcap : angle β u ≤ d * ‖u‖) (he : ‖T • u - β‖ < d/4) :
    ‖β‖/4 ≤ T ∧ angle β u < d * ‖u‖ := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hp : 0 < T := by
    have h : |‖β‖ - ‖u‖ * T| * ‖u‖ ≤ angle β u + ‖u‖ * ‖T • u - β‖ := by
      have e := norm_sub_le (‖β‖ • u - ‖u‖ • β) (‖u‖ • (T • u - β))
      rw [smul_sub,smul_smul,sub_sub_sub_cancel_right,← sub_smul,norm_smul,
        Real.norm_eq_abs] at e
      rw [← smul_smul,← smul_sub,norm_smul ‖u‖,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg u)] at e
      exact e
    have h' : |‖β‖ - ‖u‖ * T| ≤ d + ‖T • u - β‖ := by
      apply le_of_mul_le_mul_right _ hu0
      linarith only [h,hcap]
    nlinarith [(le_abs_self _).trans h',norm_nonneg (T • u - β)]
  have h := abs_norm_sub_norm_le (T • u) β
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos hp] at h
  constructor
  · nlinarith [(abs_le.mp h).1,norm_nonneg β]
  · have e := norm_add_le ((‖β‖ - T * ‖u‖) • u) (‖u‖ • (T • u - β))
    rw [show (‖β‖ - T * ‖u‖) • u + ‖u‖ • (T • u - β) =
      ‖β‖ • u - ‖u‖ • β by rw [sub_smul,smul_sub,smul_smul,mul_comm ‖u‖ T]; abel,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg u),abs_sub_comm] at e
    apply e.trans_lt
    have h' : 2 * ‖T • u - β‖ < d := by linarith [norm_nonneg (T • u - β)]
    nlinarith only [mul_le_mul_of_nonneg_right h hu0.le,mul_lt_mul_of_pos_right h' hu0]

theorem cubes {J : Type*} [Fintype J] [Nonempty J]
    (w z : J → ℝ) {d : ℝ} (hd : 0 < d) (hw : ∀ j, |z j| ≤ w j)
    (hq : (∑ j, w j * z j ^ 2) < d^3 / Real.sqrt (Fintype.card J)) :
    ∑ j, z j ^ 2 < d^2 := by
  let m := (Fintype.card J : ℝ)
  let a := d / Real.sqrt m
  have ha : 0 < a := by unfold a m; positivity
  have h (j : J) : 3*a*z j^2 ≤ 2*(w j * z j^2) + a^3 := by
    have ht := mul_nonneg (sq_nonneg (|z j| - a))
      (show 0 ≤ 2*|z j| + a by positivity)
    have h := mul_le_mul_of_nonneg_right (hw j) (sq_nonneg (z j))
    nlinarith only [ht,h,sq_abs (z j),congrArg (fun x => |z j| * x) (sq_abs (z j)),
      congrArg (fun x => a*x) (sq_abs (z j))]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at ht
  have eq : m*a^3 = d^3 / Real.sqrt m := by
    have hm : 0 < m := by unfold m; positivity
    unfold a
    field_simp
    rw [Real.sq_sqrt hm.le]
  change 3*a* _ ≤ _ + m*a^3 at ht
  rw [eq] at ht
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3*a by positivity)
  linarith only [ht,hq,show 3*a*d^2 = 3*(d^3 / Real.sqrt m) by unfold a; ring]

end Divergence.EnlargedGeometry
