import Divergence.LanguageCertified

/-! Quantitative bounds on the inner sublevel boundary. The squared
Frobenius norm of T is the sum of squared Euclidean row norms. The
squared inequalities avoid division by a vanishing perturbation bound. -/
open Set Metric Real
noncomputable section
namespace Divergence.LanguageWidth
open LanguageBall LanguageCandidate LanguageCertified FaceSmoothField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ℝ × (ι → ℝ) → ℝ}
local notation "Y" => ι → ℝ
local notation "E" => EuclideanSpace ℝ ι

def frobeniusSq (T : E →L[ℝ] (ι → ℝ)) := ∑ i, ‖row T i‖^2

/-- Transfer a differential bound from the coordinates v to angles. -/
theorem transfer (h : ContDiff ℝ 2 F) (y₀ : Y) (T : E →L[ℝ] (ι → ℝ)) (x : E) :
    ‖fderiv ℝ (W y₀ T (slice F)) x‖^2 ≤
      frobeniusSq T * ∑ i, (part F (0,y₀+T x) i)^2 := by
  let q := part F (0,y₀+T x)
  have bd : ‖fderiv ℝ (W y₀ T (slice F)) x‖ ≤ ∑ i, ‖row T i‖ * |q i| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [LanguageCandidate.differential y₀ T (smooth_slice h),ContinuousLinearMap.comp_apply,
      FaceSmoothField.differential h,Real.norm_eq_abs,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,mul_right_comm ‖row T i‖]
    have hi := (row T i).le_opNorm v
    rw [Real.norm_eq_abs] at hi
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖row T i‖)
    (fun i => |q i|)
  simp only [sq_abs] at cs
  exact (pow_le_pow_left₀ (norm_nonneg _) bd 2).trans cs

theorem level (h : ContDiff ℝ 2 F) (y₀ : Y) (T : E →L[ℝ] (ι → ℝ))
    {r m ε : ℝ} (hm : 0 < m) (H : Curvature (W y₀ T (slice F)) r m)
    {x : E} (hx : x ∈ closedBall 0 r)
    (eq : slice F (y₀+T x) = slice F y₀ + ε) :
    2*m*ε ≤ frobeniusSq T * ∑ i, (part F (0,y₀+T x) i)^2 := by
  have hr := (dist_nonneg.trans (mem_closedBall.mp hx))
  have s := slope (smooth y₀ T (smooth_slice h)) H hm hx (mem_closedBall_self hr)
  have e : W y₀ T (slice F) x - W y₀ T (slice F) 0 = ε := by
    simp [W,eq]
  rw [e] at s
  exact s.trans (transfer h y₀ T x)

private theorem coordinate {d b : ℝ} (hd : 0 < d) (hb : b ∈ Icc d 1) (x y : ℝ) :
    d^2*x^2 - (y-x)^2 ≤ 2*d*(b*x*y) := by
  have bs : b^2 ≤ 1 := by nlinarith [hb.1,hb.2]
  linarith only [sq_nonneg (d*x+b*(y-x)),
    mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hb.1)) (sq_nonneg x),
    mul_le_mul_of_nonneg_right bs (sq_nonneg (y-x))]

omit [DecidableEq ι] in
theorem positive {d : ℝ} (hd : 0 < d) (w q v : Y) (hw : ∀ i, w i ∈ Icc d 1)
    (err : ∑ i, (v i - q i)^2 < d^2 * ∑ i, q i ^ 2) :
    0 < ∑ i, w i * q i * v i := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => coordinate hd (hw i) (q i) (v i))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  exact pos_of_mul_pos_right ((sub_pos.mpr err).trans_le h) (by positivity : 0 ≤ 2*d)

end Divergence.LanguageWidth
