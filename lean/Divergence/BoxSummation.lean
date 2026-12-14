import Divergence.BoxIntegral
import Divergence.BoxPaperGrid

/-! Integrate both inequalities through each original cell of Appendix E.3
and add them with outward rounding. The section integral is continuous
because the four-corner difference vanishes when the interval collapses. -/
open Real Set MeasureTheory
noncomputable section
namespace Divergence.BoxSummation
open BoxGrid BoxSection BoxIntegral NumSound

def profile (z : ℝ) := area (A z * radius z) (B z * radius z)
    (min (U z) (V z)) (V z) * (1+z*z)⁻¹

theorem continuous_profile : Continuous profile := by
  have h (z : ℝ) : 1 + z*z ≠ 0 := by nlinarith [sq_nonneg z]
  have ha : Continuous (fun p : ℝ × ℝ => BoxAngle.angle p.1 p.2) := by
    unfold BoxAngle.angle
    apply Real.continuous_arctan.comp
    apply Continuous.mul (by fun_prop)
    apply Continuous.inv₀ (by fun_prop)
    intro p
    exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1,sq_nonneg p.2])).ne'
  have hc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun z => BoxAngle.angle (f z) (g z)) := ha.comp (hf.prodMk hg)
  unfold profile area
  refine Continuous.mul (((hc ?_ ?_).add (hc ?_ ?_)).sub (hc ?_ ?_) |>.sub (hc ?_ ?_))
    (Continuous.inv₀ (by fun_prop) h)
  all_goals first | (unfold V; fun_prop) | (simp only [A,B,U,V,radius]; fun_prop)

theorem a_bounds {z : ℝ} (hz : 0.09 ≤ z) : A z ≤ B z := by
  unfold A B
  exact le_min (by linarith) (by linarith)

theorem profile_eq {z : ℝ} (hz : 0.09 ≤ z) : profile z = 2 * π^2 * mass z z z := by
  rw [four_corners z z (a_bounds hz)]
  unfold profile
  split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h)]
    unfold area
    ring

theorem cell_bounds {x z y : ℝ} (hx : 0.09 ≤ x) (hz : z ∈ Icc x y) :
    BoxPaperGrid.value x y ≤ profile z ∧ profile z ≤ BoxPaperGrid.value y x := by
  obtain ⟨h₁,h₂⟩ := bounds (by linarith : 0 ≤ x) hz
  have hv (a b : ℝ) (h : 0.09 ≤ a) :
      BoxPaperGrid.value a b = 2 * π^2 * mass b a b := (four_corners a b (a_bounds h)).symm
  rw [hv x y hx,hv y x ((hx.trans hz.1).trans hz.2),profile_eq (hx.trans hz.1)]
  exact ⟨mul_le_mul_of_nonneg_left h₁ (by positivity),mul_le_mul_of_nonneg_left h₂ (by positivity)⟩

def partialMass (n : ℕ) := (∫ z in edge 0..edge n, profile z) / (0.61 / 4096)

theorem fit (n : ℕ) (hn : n ≤ 4096) :
    Fits (BoxPaperGrid.strips n) (partialMass n) := by
  induction n with
  | zero =>
    rw [partialMass,intervalIntegral.integral_same,zero_div]
    exact NumSound.zero
  | succ n ih =>
    have hleft : 0.09 ≤ edge n := by unfold edge; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have he := BoxSection.partition.2.2 n
    have hxy : edge n ≤ edge (n+1) := by linarith
    have ci (a b : ℝ) : IntervalIntegrable profile volume a b :=
      continuous_profile.intervalIntegrable _ _
    have hi : (∫ z in edge 0..edge (n+1), profile z) =
        (∫ z in edge 0..edge n, profile z) + (∫ z in edge n..edge (n+1), profile z) :=
      (intervalIntegral.integral_add_adjacent_intervals (ci _ _) (ci _ _)).symm
    rw [partialMass,hi,add_div,BoxPaperGrid.strips]
    refine NumSound.add (ih (by omega)) (NumSound.span (BoxPaperGrid.lower_ok hn)
      (BoxPaperGrid.upper_ok hn) ?_ ?_)
    · have h := intervalIntegral.integral_mono_on hxy intervalIntegrable_const
        (ci _ _) (fun z hz => (cell_bounds hleft hz).1)
      rw [intervalIntegral.integral_const,smul_eq_mul,he,mul_comm] at h
      exact (le_div_iff₀ (by norm_num)).mpr h
    · have h := intervalIntegral.integral_mono_on hxy (ci _ _) intervalIntegrable_const
        (fun z hz => (cell_bounds hleft hz).2)
      rw [intervalIntegral.integral_const,smul_eq_mul,he,mul_comm] at h
      exact (div_le_iff₀ (by norm_num)).mpr h

end Divergence.BoxSummation
