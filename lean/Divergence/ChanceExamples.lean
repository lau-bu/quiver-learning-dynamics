import Divergence.ChancePairs
import Divergence.ChanceBatch
import Divergence.ChanceProduct

/-! Numerical values in the line and interacting-line examples. The same
Gaussian integral bounds used for Proposition 17 suffice at these thresholds. -/
open MeasureTheory
noncomputable section
namespace Divergence.ChanceExamples
open ChanceNormal ChanceTail ChancePairs ChanceBatch ChanceFlow

set_option maxHeartbeats 1400000

theorem sharp_probability : 0.15865 < Φ (-1) ∧ Φ (-1) < 0.15875 := by
  exact ⟨tail_gt (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num [primitive,radius]),
    tail_lt (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num [primitive,radius])⟩

theorem four_points :
    let p := (normal 1).real {x | blows 1 (5/2) (13/2) x}
    0.34952 < p ∧ p < 0.34953 := by
  let r : Row := ⟨2^80,5*2^79,13*2^79⟩
  have he : prob r = (normal 1).real {x | blows 1 (5/2) (13/2) x} := by
    norm_num [prob,r,realEntry]
  dsimp only
  rw [← he]
  apply precision (n := 386606) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by norm_num) (by norm_num) <;>
    norm_num [primitive,radius]

theorem four_points_sgd :
    let p := (normal 1).real {x | guaranteed x}
    0.30853 < p ∧ p < 0.30854 := by
  dsimp only
  rw [every_schedule zero_lt_one,mul_one,neg_div]
  exact ⟨tail_gt (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num [primitive,radius]),
    tail_lt (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num [primitive,radius])⟩

theorem eight_lines :
    let p := (Measure.pi (fun _ : Fin 8 => normal 1)).real
      {z : Fin 8 → ℝ | ∃ j, z j ≤ -0.52}
    0.94335 < p ∧ p < 0.94345 := by
  have hn : normal 1 = ProbabilityTheory.gaussianReal 0 1 := by simp [normal]
  have symm : Φ 0.52 = 1-Φ (-0.52) := by
    have h := measureReal_compl (μ := normal 1) (measurableSet_Iic (a := (0.52:ℝ)))
    have hl := upper_tail zero_lt_one (-0.52)
    rw [neg_neg,div_one] at hl
    rw [Set.compl_Iic,probReal_univ,hl,hn,← ProbabilityTheory.cdf_eq_real] at h
    change Φ (-0.52) = 1-Φ 0.52 at h
    linarith
  have lo : 0.301531 < Φ (-0.52) :=
    tail_gt (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num [primitive,radius])
  have hi : Φ (-0.52) < 0.301532 :=
    tail_lt (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num [primitive,radius])
  dsimp only
  rw [ChanceProduct.union_probability (fun _ : Fin 8 => 1) (fun _ => 0.52) (by simp)]
  simp only [div_one,Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h₁ : 1-0.301532 ≤ Φ 0.52 := by linarith
  have h₂ : Φ 0.52 ≤ 1-0.301531 := by linarith
  have h₃ := pow_le_pow_left₀ (by norm_num) h₁ 8
  have h₄ := pow_le_pow_left₀ (by linarith) h₂ 8
  constructor <;> linarith only [h₃,h₄]

end Divergence.ChanceExamples
