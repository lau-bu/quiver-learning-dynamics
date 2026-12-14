import Divergence.ChanceNormal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Width-dependent Gaussian estimates for Proposition 1. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Divergence.EnlargedNormal
open ChanceNormal

theorem tail {s : ℝ} (hs : 0 < s) :
    (normal s).real (Ioi 1) = Φ (-1/s) ∧ Φ (-1/s) ≤ exp (-1/(2*s^2)) := by
  have he := upper_tail hs (-1)
  rw [neg_neg] at he
  refine ⟨he,?_⟩
  rw [← he]
  let v := NNReal.mk (s^2) (sq_nonneg _)
  have h := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 v) 1
    (show 0 ≤ (s^2)⁻¹ by positivity) (integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal,← exp_add] at h
  refine (measureReal_mono (μ := normal s) (show Ioi (1:ℝ) ⊆ Ici 1 from Ioi_subset_Ici_self)).trans ?_
  convert! h using 2
  change _ = _ + (0 * _ + s^2 * _ / 2)
  field_simp
  ring

/-- A fixed positive interval after scaling retains mass proportional
to the ratio of the interval scale and the standard deviation. -/
theorem interval {l u B : ℝ} (hl : 0 < l) (hu : l < u) (hB : 0 < B) :
    ∃ q > 0, ∀ {s t : ℝ}, 0 < s → 0 < t → t/s ≤ B →
      q*(t/s) ≤ (normal s).real (Ioo (t*l) (t*u)) := by
  let f := gaussianPDFReal 0 1
  have hf : Continuous f := by unfold f; rw [gaussianPDFReal_def]; fun_prop
  have hp := hl.trans hu
  obtain ⟨x,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show 0 ≤ B*u by positivity)) hf.continuousOn
  have hx : 0 < f x := gaussianPDFReal_pos 0 1 x one_ne_zero
  refine ⟨(u-l)*f x, mul_pos (sub_pos.mpr hu) hx,?_⟩
  intro s t hs ht hts
  have hn : normal s = (gaussianReal 0 1).map (s * ·) := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    rfl
  have he : (s * ·) ⁻¹' (Ioo (t*l) (t*u)) = Ioo (t/s*l) (t/s*u) := by
    ext y
    simp only [mem_preimage,mem_Ioo,div_mul_eq_mul_div,div_lt_iff₀' hs,lt_div_iff₀' hs]
  let D := Ioo (t/s*l) (t/s*u)
  have hb : ∀ y ∈ D, f x ≤ f y := by
    intro y hy
    exact hmin (show y ∈ Icc (0:ℝ) (B*u) from
      ⟨(by positivity : 0 ≤ t/s*l).trans hy.1.le,hy.2.le.trans (mul_le_mul_of_nonneg_right hts hp.le)⟩)
  rw [hn,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Ioo,he,
    gaussianReal_apply_eq_integral 0 one_ne_zero,ENNReal.toReal_ofReal
      (integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ _))]
  have hi := setIntegral_mono_on (integrableOn_const (C := f x) (by simp))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioo hb
  refine le_trans ?_ hi
  rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hu.le (by positivity)))]
  exact le_of_eq (by ring)

variable {κ : Type} [Fintype κ]
local notation "U" => EuclideanSpace ℝ κ

/-- The affine law only needs a strictly positive continuous density.
This includes every Gaussian with positive definite covariance. -/
def positiveDensity (μ : Measure U) :=
  ∃ f : U → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧ Integrable f ∧
    ∀ D, MeasurableSet D → μ.real D = ∫ x in D, f x

theorem affine_mass {μ : Measure U} (hμ : positiveDensity μ) {a : ℝ} (ha : 0 < a) :
    ∃ q > 0, ∀ x : U, ‖x‖ ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      q * t ^ (Module.finrank ℝ U) ≤ μ.real (Metric.ball x (a*t)) := by
  obtain ⟨f,hc,hp,hi,hf⟩ := hμ
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:U) (a+2)).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self (by positivity)⟩ hc.continuousOn
  have hvol : 0 < volume.real (Metric.ball (0:U) 1) := by
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨a^(Module.finrank ℝ U) * volume.real (Metric.ball (0:U) 1) * f y,
    mul_pos (by positivity) (hp y),?_⟩
  intro x hx t ht h1
  have hD (z : U) (hz : z ∈ Metric.ball x (a*t)) : f y ≤ f z := by
    apply hy
    rw [Metric.mem_closedBall,dist_zero_right]
    rw [Metric.mem_ball,dist_eq_norm] at hz
    exact (norm_le_norm_sub_add z x).trans (add_le_add
      (hz.le.trans (mul_le_of_le_one_right ha.le h1)) hx)
  rw [hf _ measurableSet_ball]
  refine le_trans ?_ (setIntegral_mono_on
    (integrableOn_const (C := f y) measure_ball_lt_top.ne)
    hi.integrableOn measurableSet_ball hD)
  rw [setIntegral_const,smul_eq_mul,measureReal_def,measureReal_def,
    Measure.addHaar_ball_of_pos volume _ (mul_pos ha ht),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),mul_pow]
  exact le_of_eq (by ring)

end Divergence.EnlargedNormal
