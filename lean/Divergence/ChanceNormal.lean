import Divergence.ChanceFlow
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF

/-! Gaussian and uniform angular initialization for the two-coordinate line. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
noncomputable section
namespace Divergence.ChanceNormal
open ChanceFlow Line

/-- Standard normal distribution function. -/
def Φ : ℝ → ℝ := cdf (gaussianReal 0 1)

/-- Centered Gaussian of standard deviation s when s is positive. -/
def normal (s : ℝ) := gaussianReal 0 (NNReal.mk (s^2) (sq_nonneg _))

instance (s : ℝ) : IsProbabilityMeasure (normal s) := by unfold normal; infer_instance

theorem phi_lt {u v : ℝ} (h : u < v) : Φ u < Φ v := by
  let μ := gaussianReal 0 1
  have pos : μ (Ioc u v) ≠ 0 := by
    intro hn
    have hz : volume (Ioc u v) = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero hn
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hz
    linarith
  have hpos : 0 < μ.real (Ioc u v) :=
    ENNReal.toReal_pos pos (measure_ne_top μ _)
  unfold Φ
  rw [cdf_eq_real,cdf_eq_real,← Iic_union_Ioc_eq_Iic h.le,measureReal_union
    (show Disjoint (Iic u) (Ioc u v) from Set.disjoint_left.mpr
      (fun _ ha hb => hb.1.not_ge ha)) measurableSet_Ioc]
  exact lt_add_of_pos_right _ hpos

theorem standard (x : ℝ) : (gaussianReal 0 1).real (Iio x) = Φ x := by
  let _ : NullSingletonClass (gaussianReal 0 1) :=
    ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  unfold Φ
  rw [cdf_eq_real]
  exact measureReal_congr Iio_ae_eq_Iic

theorem lower_tail {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (normal s).real (Iio x) = Φ (x / s) := by
  have hn : normal s = (gaussianReal 0 1).map (s * ·) := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    rfl
  have he : (s * ·) ⁻¹' (Iio x) = Iio (x/s) := by
    ext y
    simp only [mem_preimage, mem_Iio, lt_div_iff₀ hs,mul_comm]
  rw [hn,← standard,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iio,he]
  rfl

theorem upper_tail {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (normal s).real (Ioi (-x)) = Φ (x / s) := by
  have hn : (normal s).map Neg.neg = normal s := by
    unfold normal
    simpa using gaussianReal_map_neg (μ := 0) (v := NNReal.mk (s^2) (sq_nonneg _))
  have he : Neg.neg ⁻¹' (Iio x) = Ioi (-x) := by
    ext y
    simp only [mem_preimage,mem_Iio,mem_Ioi]
    exact neg_lt
  have hmap := Measure.map_apply (μ := normal s) (f := Neg.neg) (by fun_prop) (measurableSet_Iio (a := x))
  rw [hn,he] at hmap
  rw [← lower_tail hs,measureReal_def,measureReal_def,hmap]

/-- Exact probability for the original slope coordinate. -/
theorem gaussian_line {a b c s : ℝ} (hac : a < c) (hb : 0 < b) (hs : 0 < s) :
    (normal s).real {x | blows a b c x} = Φ (threshold a b c / s) ∧
      Φ (-1/s) < Φ (threshold a b c / s) := by
  have he : {x | blows a b c x} = Iio (threshold a b c) :=
    Set.ext (fun _ => exact_event hac hb)
  rw [he,lower_tail hs]
  exact ⟨rfl,phi_lt (div_lt_div_of_pos_right (threshold_interval hac hb).1 hs)⟩

/-- Along covariances (1,1,c) with c decreasing to one, the bound is approached. -/
theorem sharp {s : ℝ} (hs : 0 < s) :
    Tendsto (fun c => (normal s).real {x | blows 1 1 c x})
      (𝓝[>] (1:ℝ)) (𝓝 (Φ (-1/s))) := by
  have hc : ContinuousAt (fun c => threshold 1 1 c / s) 1 := by
    unfold threshold
    fun_prop (disch := norm_num)
  have h1 : threshold 1 1 1 = -1 := by
    have hp : Real.sqrt (4:ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num [threshold,hp]
  have ht : Tendsto (fun c => threshold 1 1 c / s) (𝓝[>] (1:ℝ)) (𝓝[≥] (-1/s)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · rw [← h1]
      exact hc.continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with c h
      exact (div_lt_div_of_pos_right (threshold_interval h zero_lt_one).1 hs).le
  apply ((cdf (gaussianReal 0 1)).right_continuous (-1/s)).tendsto.comp ht |>.congr'
  filter_upwards [self_mem_nhdsWithin] with c h
  exact (gaussian_line h zero_lt_one hs).1.symm

/-- Represent a uniform angle modulo π in [-π/4,3π/4). The first half uses
the initial pivot, the second half exchanges the two axes. -/
def angles (a b c : ℝ) : Set ℝ :=
  {θ | θ ∈ Ico (-(π/4)) (3*π/4) ∧
    if θ < π/4 then blows a b c (tan θ) else blows c b a (tan (π/2-θ))}

theorem angle_event {a b c : ℝ} (hac : a < c) (hb : 0 < b) :
    angles a b c = Ico (-(π/4)) (arctan (threshold a b c)) := by
  have hpi := Real.pi_pos
  have hz := arctan_strictMono (threshold_interval hac hb).2
  rw [Real.arctan_zero] at hz
  ext θ
  change (θ ∈ Ico _ _ ∧ _) ↔ _
  by_cases ht : θ < π/4
  · rw [if_pos ht,exact_event hac hb,← arctan_lt_arctan_iff]
    constructor
    · rintro ⟨⟨ha,hb⟩,h⟩
      rw [arctan_tan (by linarith) (by linarith)] at h
      exact ⟨ha,h⟩
    · rintro ⟨ha,h⟩
      rw [arctan_tan (by linarith) (by linarith)]
      exact ⟨⟨ha,by linarith⟩,h⟩
  · rw [if_neg ht]
    constructor
    · rintro ⟨⟨_,ha⟩,h⟩
      have hx : -1 ≤ tan (π/2-θ) := by
        rw [← arctan_strictMono.le_iff_le,arctan_neg,arctan_one,
          arctan_tan (by linarith) (by linarith)]
        linarith
      exact (swapped hac hb hx h).elim
    · rintro ⟨_,h⟩
      exfalso
      linarith

theorem uniform_angle {a b c : ℝ} (hac : a < c) (hb : 0 < b) :
    volume.real (angles a b c) / volume.real (Ico (-(π/4)) (3*π/4)) =
      (arctan (threshold a b c) + π/4)/π := by
  have h := arctan_strictMono (threshold_interval hac hb).1
  rw [arctan_neg,arctan_one] at h
  rw [angle_event hac hb,Real.volume_real_Ico,Real.volume_real_Ico,
    max_eq_left (by linarith),max_eq_left (by linarith [pi_pos]),sub_neg_eq_add]
  ring

end Divergence.ChanceNormal
