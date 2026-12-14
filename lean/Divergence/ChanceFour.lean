import Divergence.ChanceTail
import Mathlib.MeasureTheory.Constructions.Pi

/-! The Gaussian comparison event at width four in Proposition 1.
Sixteen terms of the exponential handle the longer interval [0,2]. -/
open Real Set Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace Divergence.ChanceFour
open ChanceNormal

set_option maxHeartbeats 2200000

private def primitive (x : ℝ) : ℝ :=
  x - x^3/6 + x^5/40
    - x^7/336 + x^9/3456 - x^11/42240
    + x^13/599040 - x^15/9676800 + x^17/175472640
    - x^19/3530096640 + x^21/78033715200 - x^23/1880240947200
    + x^25/49049763840000 - x^27/1377317368627200 + x^29/41421544567603200
    - x^31/1328346084409344000

private def poly (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 16, (-x^2 / 2)^n / (n.factorial:ℝ)

private theorem deriv_poly (x : ℝ) : HasDerivAt primitive (poly x) x := by
  have h₀ := hasDerivAt_id' x
  have term1 := h₀.fun_sub ((h₀.fun_pow 3).div_const 6)
  have term2 := term1.fun_add ((h₀.fun_pow 5).div_const 40)
  have term3 := term2.fun_sub ((h₀.fun_pow 7).div_const 336)
  have term4 := term3.fun_add ((h₀.fun_pow 9).div_const 3456)
  have term5 := term4.fun_sub ((h₀.fun_pow 11).div_const 42240)
  have term6 := term5.fun_add ((h₀.fun_pow 13).div_const 599040)
  have term7 := term6.fun_sub ((h₀.fun_pow 15).div_const 9676800)
  have term8 := term7.fun_add ((h₀.fun_pow 17).div_const 175472640)
  have term9 := term8.fun_sub ((h₀.fun_pow 19).div_const 3530096640)
  have term10 := term9.fun_add ((h₀.fun_pow 21).div_const 78033715200)
  have term11 := term10.fun_sub ((h₀.fun_pow 23).div_const 1880240947200)
  have term12 := term11.fun_add ((h₀.fun_pow 25).div_const 49049763840000)
  have term13 := term12.fun_sub ((h₀.fun_pow 27).div_const 1377317368627200)
  have term14 := term13.fun_add ((h₀.fun_pow 29).div_const 41421544567603200)
  have term15 := term14.fun_sub ((h₀.fun_pow 31).div_const 1328346084409344000)
  convert! term15 using 1
  norm_num [poly,Finset.sum_range_succ,Nat.factorial]
  ring

private def radius : ℝ := 0.000000007

private theorem approx_pdf {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) :
    |exp (-x^2/2) - poly x| ≤ radius := by
  have h : |-x^2/2| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hx.1,hx.2]
  let y := -x^2/2
  have h' : ‖(y:ℂ)‖ / (↑(16:ℕ).succ : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold y
    norm_num
    linarith
  have he : |exp y - ∑ n ∈ Finset.range 16, y^n / (n.factorial:ℝ)| ≤
      |y|^16 / ((16:ℕ).factorial:ℝ) * 2 := by
    convert Complex.exp_bound' h' <;> norm_cast
  refine he.trans ?_
  calc
    _ ≤ 2^16 / ((16:ℕ).factorial:ℝ) * 2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) h 16
      unfold y
      gcongr
    _ ≤ radius := by norm_num [radius,Nat.factorial]

private theorem integral_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) :
    primitive x - 2*radius ≤ ChanceTail.mass x ∧ ChanceTail.mass x ≤ primitive x + 2*radius := by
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
  unfold ChanceTail.mass
  have hr : 0 < radius := by norm_num [radius]
  constructor <;> nlinarith [hx.2]


theorem tail_two : 0.0227501 < Φ (-2) ∧ Φ (-2) < 0.02275016 := by
  have hp := integral_bounds (x := 2) (by norm_num [Set.mem_Icc])
  have ha : 1.19628799 < ChanceTail.mass 2 :=
    lt_of_lt_of_le (by norm_num [primitive,radius]) hp.1
  have hb : ChanceTail.mass 2 < 1.19628803 :=
    lt_of_le_of_lt hp.2 (by norm_num [primitive,radius])
  have lo : 2.50662827 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith [Real.pi_gt_d20])
  have hi : √(2*π) ≤ 2.50662828 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d20]⟩
  rw [ChanceTail.tail_eq (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · have he : ChanceTail.mass 2 / √(2*π) < 1/2-0.0227501 :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · have he : 1/2-0.02275016 < ChanceTail.mass 2 / √(2*π) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith

/-- For independent signed output weights of standard deviation one half. -/
theorem width_four :
    let p := (Measure.pi (fun _ : Fin 4 => normal (1/2))).real
      {w : Fin 4 → ℝ | ∀ j, 1 < w j}
    0.00000026787 < p ∧ p < 0.00000026789 := by
  let A := Set.univ.pi (fun _ : Fin 4 => Ioi (1:ℝ))
  have ha : {w : Fin 4 → ℝ | ∀ j, 1 < w j} = A := by ext w; simp [A,Set.mem_pi]
  have hn : (normal (1/2)).real (Ioi 1) = Φ (-2) := by
    simpa using upper_tail (by norm_num : (0:ℝ) < 1/2) (-1)
  have he : (Measure.pi (fun _ : Fin 4 => normal (1/2))).real A = (Φ (-2))^4 := by
    unfold A
    rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
    simp only [← measureReal_def,hn,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  dsimp only
  rw [ha,he]
  exact ⟨lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) tail_two.1.le 4),
    lt_of_le_of_lt (pow_le_pow_left₀ (by linarith [tail_two.1]) tail_two.2.le 4) (by norm_num)⟩

end Divergence.ChanceFour
