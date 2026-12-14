import Divergence.EnlargedMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Real.Pi.Bounds

/-! An elementary Gaussian sector estimate for the unequal-variance
regime of Proposition 1, avoiding polar coordinates. -/
open Set Filter Real MeasureTheory ProbabilityTheory
noncomputable section
namespace Divergence.MatrixChanceSector
open EnlargedMeasure ChanceNormal

theorem pdf (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one,mul_one,sub_zero]
  have hpi : 1 ≤ √(2 * π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  exact mul_le_one₀ (inv_le_one_of_one_le₀ hpi) (Real.exp_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))

theorem section_bound {s : ℝ} (hs : 0 < s) (x : ℝ) :
    normal 1 {z | |z| < x} ≤ ENNReal.ofReal (s + x^2 / s) := by
  by_cases hx : 0 < x
  · have eq : normal 1 = gaussianReal 0 1 := by
      unfold normal; congr 1; ext; simp
    rw [eq,show {z | |z| < x} = Ioo (-x) x by ext z; simp [abs_lt],
      gaussianReal_apply_eq_integral _ one_ne_zero]
    apply ENNReal.ofReal_le_ofReal
    have h0 : volume (Ioo (-x) x) ≠ ⊤ := by rw [volume_Ioo]; finiteness
    have h := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (C := (1:ℝ)) h0) measurableSet_Ioo (fun y _ => pdf y)
    rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)] at h
    refine h.trans ?_
    field_simp
    nlinarith [sq_nonneg (x-s)]
  · rw [show {z : ℝ | |z| < x} = ∅ by
          exact Set.eq_empty_of_forall_notMem fun z h =>
            hx ((abs_nonneg z).trans_lt h),measure_empty]
    exact bot_le

theorem second (s : ℝ) : (∫ x, x ^ 2 ∂normal s) = s ^ 2 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := NNReal.mk (s^2) (sq_nonneg _))
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [normal,integral_id_gaussianReal,sub_zero,NNReal.coe_mk] using h

/-- Conditioning on the first coordinate and then averaging the
quadratic majorant gives an O(s) bound independent of the width. -/
theorem mixed {s : ℝ} (hs : 0 < s) : (law s 1).real {p | |p.2| < p.1} ≤ 2*s := by
  have hm : MeasurableSet {p : ℝ × ℝ | |p.2| < p.1} :=
    measurableSet_lt measurable_snd.abs measurable_fst
  have integr : Integrable (fun x : ℝ => x^2) (normal s) :=
    (memLp_id_gaussianReal' (μ:=0) (v:=NNReal.mk (s^2) (sq_nonneg _)) 2
      (by norm_num)).integrable_sq
  have total : (∫ x, (s + x^2 / s) ∂normal s) = 2*s := by
    rw [integral_add (integrable_const _) (integr.div_const _),
      integral_div,second,integral_const,probReal_univ,one_smul]
    field_simp
    ring
  have h : law s 1 {p | |p.2| < p.1} ≤ ENNReal.ofReal (2*s) := by
    rw [law,Measure.prod_apply hm,← total,ofReal_integral_eq_lintegral_ofReal (f:=fun x => s+x^2/s)
      ((integrable_const _).add (integr.div_const _))
      (Filter.Eventually.of_forall fun x => add_nonneg hs.le (div_nonneg (sq_nonneg x) hs.le))]
    exact lintegral_mono (fun x => section_bound hs x)
  rw [measureReal_def]
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*s)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end Divergence.MatrixChanceSector
