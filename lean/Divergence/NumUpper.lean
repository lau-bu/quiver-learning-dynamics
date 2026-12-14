import Divergence.NumCoefficients

/-! The strict upper estimate on the complete angular moment.
The proof works for every angle, including chart boundaries. -/
noncomputable section
namespace Divergence.NumUpper
open Real NumReal NumSound

theorem second (xs : Num.Rows) (u : ℝ) :
    m xs u ≤ sin u ^ 2 * NumReal.dot xs X X + (2*sin u*cos u)*NumReal.dot xs X Y +
      cos u ^ 2 * NumReal.dot xs Y Y := by
  let L (a : Num.Row) := ang (X a) (Y a) u
  let F (f g : Num.Row → ℝ) (a : Num.Row) := f a*g a
  have h : (xs.map L).sum ≤ sin u ^ 2 * (xs.map (F X X)).sum +
      (2*sin u*cos u) * (xs.map (F X Y)).sum + cos u ^ 2 * (xs.map (F Y Y)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have l : L a ≤ sin u ^ 2 * F X X a + (2*sin u*cos u)*F X Y a +
          cos u ^ 2 * F Y Y a := by
        unfold L F ang
        dsimp
        apply le_trans (sub_le_self _ (sq_nonneg _))
        unfold component
        exact le_of_eq (by ring)
      simp only [List.map_cons,List.sum_cons]
      linarith only [ih,l]
  unfold m NumReal.dot mean
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem upper {xs : Num.Rows} (hn : 0 < xs.length) (c : Num.covariance xs = true)
    (u : ℝ) : m xs u < 1.32 := by
  simp only [Num.covariance,Bool.and_eq_true] at c
  obtain ⟨⟨aa,bb⟩,ab⟩ := c
  have x : NumReal.dot xs X X < 1.294 := by
    convert! below (NumMoments.dot hn (fun t => t.1) (fun t => t.1)) aa using 1
    norm_num
  have y : NumReal.dot xs Y Y < 1.294 := by
    convert! below (NumMoments.dot hn (fun t => t.2.1) (fun t => t.2.1)) bb using 1
    norm_num
  have b : -0.024 ≤ NumReal.dot xs X Y ∧ NumReal.dot xs X Y ≤ 0.024 := by
    convert! enclosed (NumMoments.dot hn (fun t => t.1) (fun t => t.2.1))
      (by norm_num : 0 < ((1000:ℤ):ℝ)) ab using 2 <;> norm_num
  have e : |2*sin u*cos u| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [sin_sq_add_cos_sq u,sq_nonneg (sin u - cos u),
      sq_nonneg (sin u + cos u)]
  have g := mul_le_mul e (abs_le.mpr b) (abs_nonneg _) zero_le_one
  rw [← abs_mul] at g
  refine lt_of_le_of_lt (second xs u) ?_
  linarith only [mul_le_mul_of_nonneg_left x.le (sq_nonneg (sin u)),
    mul_le_mul_of_nonneg_left y.le (sq_nonneg (cos u)),(abs_le.mp g).2,sin_sq_add_cos_sq u]

end Divergence.NumUpper
