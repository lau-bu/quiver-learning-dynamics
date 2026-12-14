import Divergence.ChanceNormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Certified Gaussian probabilities. We enclose the integral on [0,x] for
0 ≤ x ≤ 1 by integrating eight Taylor terms. The uniform error follows
from Mathlib's bound on the real exponential. -/
open Real Set Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace Divergence.ChanceTail
open ChanceNormal

def primitive (x : ℝ) : ℝ :=
  x - x^3/6 + x^5/40 - x^7/336 + x^9/3456 - x^11/42240 + x^13/599040 - x^15/9676800

private def poly (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 8, (-x^2 / 2)^n / (n.factorial:ℝ)

private theorem deriv_poly (x : ℝ) : HasDerivAt primitive (poly x) x := by
  have h := hasDerivAt_id' x
  have h₁ := h.fun_sub ((h.fun_pow 3).div_const 6)
  have h₂ := h₁.fun_add ((h.fun_pow 5).div_const 40)
  have h₃ := h₂.fun_sub ((h.fun_pow 7).div_const 336)
  have h₄ := h₃.fun_add ((h.fun_pow 9).div_const 3456)
  have h₅ := h₄.fun_sub ((h.fun_pow 11).div_const 42240)
  have h₆ := h₅.fun_add ((h.fun_pow 13).div_const 599040)
  have h₇ := h₆.fun_sub ((h.fun_pow 15).div_const 9676800)
  convert! h₇ using 1
  norm_num [poly,Finset.sum_range_succ,Nat.factorial]
  ring

def radius : ℝ := 0.00000011

private theorem approx_pdf {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |exp (-x^2/2) - poly x| ≤ radius := by
  have h : |-x^2/2| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> nlinarith [hx.1,hx.2]
  have h' := Real.exp_bound (x := -x^2/2) (h.trans (by norm_num)) (n := 8) (by decide)
  unfold poly
  refine h'.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 8)
    (by positivity)).trans ?_)
  norm_num [radius,Nat.factorial]

def mass (x : ℝ) := ∫ y in (0:ℝ)..x, exp (-y^2 / 2)

theorem integral_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    primitive x - radius ≤ mass x ∧ mass x ≤ primitive x + radius := by
  have hp : Continuous poly := by unfold poly; fun_prop
  have he : Continuous (fun t : ℝ => exp (-t^2/2)) := by fun_prop
  have ep := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc 0 x) => deriv_poly t) (hp.intervalIntegrable _ _)
  rw [show primitive 0 = 0 by norm_num [primitive],sub_zero] at ep
  have hh : IntervalIntegrable (fun _ => radius) volume 0 x := intervalIntegrable_const
  have h (t : ℝ) (ht : t ∈ Icc 0 x) := abs_le.mp (approx_pdf ⟨ht.1,ht.2.trans hx.2⟩)
  have hlo := intervalIntegral.integral_mono_on hx.1 ((hp.intervalIntegrable _ _).sub hh)
    (he.intervalIntegrable _ _) (fun t ht => by
      change poly t - radius ≤ _
      linarith [(h t ht).1])
  have hhi := intervalIntegral.integral_mono_on hx.1 (he.intervalIntegrable _ _)
    ((hp.intervalIntegrable _ _).add hh) (fun t ht => by
      change _ ≤ poly t + radius
      linarith [(h t ht).2])
  simp only [intervalIntegral.integral_sub (hp.intervalIntegrable _ _) hh,
    intervalIntegral.integral_add (hp.intervalIntegrable _ _) hh,ep,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at hlo hhi
  unfold mass
  have hr : 0 < radius := by norm_num [radius]
  constructor <;> nlinarith [hx.2]

theorem tail_eq {x : ℝ} (hx : 0 ≤ x) :
    Φ (-x) = 1/2 - mass x / √(2*π) := by
  have hn : normal 1 = gaussianReal 0 1 := by simp [normal]
  have symm (y : ℝ) : (gaussianReal 0 1).real (Ioi y) = Φ (-y) := by
    simpa [hn] using upper_tail zero_lt_one (-y)
  have half : (gaussianReal 0 1).real (Ioi 0) = 1/2 := by
    have hh := measureReal_compl (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0:ℝ)))
    rw [compl_Iic,probReal_univ,← cdf_eq_real,symm,neg_zero] at hh
    rw [symm,neg_zero]
    unfold Φ at *
    linarith
  rw [← Ioc_union_Ioi_eq_Ioi hx,measureReal_union
    (show Disjoint (Ioc (0:ℝ) x) (Ioi x) from Set.disjoint_left.mpr
      (fun _ hy hz => not_le.mpr hz hy.2)) measurableSet_Ioi,symm] at half
  have mass_eq : (gaussianReal 0 1).real (Ioc 0 x) = mass x / √(2*π) := by
    rw [measureReal_def,gaussianReal_apply_eq_integral 0 one_ne_zero,ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc (fun y _ => gaussianPDFReal_nonneg _ _ _)),
      ← intervalIntegral.integral_of_le hx]
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    rw [intervalIntegral.integral_const_mul]
    unfold mass
    ring
  rw [mass_eq] at half
  linarith

theorem tail_gt {x q : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hq : q < 1/2)
    (h : primitive x + radius < (1/2-q)*2.506627) : q < Φ (-x) := by
  have lo : 2.506627 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith [Real.pi_gt_d6])
  rw [tail_eq hx.1]
  have hm : mass x / √(2*π) < 1/2-q := (div_lt_iff₀ (by positivity)).mpr
    (((integral_bounds hx).2.trans_lt h).trans_le (mul_le_mul_of_nonneg_left lo (by linarith)))
  linarith

theorem tail_lt {x q : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hq : q < 1/2)
    (h : (1/2-q)*2.506629 < primitive x - radius) : Φ (-x) < q := by
  have hi : √(2*π) ≤ 2.506629 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d6]⟩
  rw [tail_eq hx.1]
  have hm : 1/2-q < mass x / √(2*π) := (lt_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ 1/2-q)).trans_lt
      (h.trans_le (integral_bounds hx).1))
  linarith

end Divergence.ChanceTail
