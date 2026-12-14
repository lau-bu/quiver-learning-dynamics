import Divergence.NumMoments

/-! Second moments for the empirical reconstruction loss.
They determine all seven coefficients in the root equations and a
uniform upper bound for the angular moment. -/
noncomputable section
namespace Divergence.NumCoefficients
open Divergence.NumReal Divergence.NumSound Divergence.NumMoments

variable {xs : Num.Rows}

structure Contains (c : Num.Coef) (p u x y H h J : ℝ) : Prop where
  cp : Fits c.p p
  cu : Fits c.u u
  cx : Fits c.x x
  cy : Fits c.y y
  cH : Fits c.H H
  ch : Fits c.h h
  cJ : Fits c.J J

theorem coeff (hn : 0 < xs.length) :
    Contains (Num.coeff xs) (-(NumReal.dot xs X U)) (-(NumReal.dot xs X V))
      (-(NumReal.dot xs Y U)) (-(NumReal.dot xs Y V))
      (NumReal.dot xs U U) (NumReal.dot xs U V) (NumReal.dot xs V V) := by
  have neg {a : Num.I} {x : ℝ} (h : Fits a x) : Fits (Num.number 0-a) (-x) := by
    rw [← zero_sub x]
    exact sub zero h
  let a := fun t : Num.Row => t.1
  let b := fun t : Num.Row => t.2.1
  let u := fun t : Num.Row => t.2.2.1
  let v := fun t : Num.Row => t.2.2.2
  exact ⟨neg (NumMoments.dot hn a u),neg (NumMoments.dot hn a v),
    neg (NumMoments.dot hn b u),neg (NumMoments.dot hn b v),
    NumMoments.dot hn u u,NumMoments.dot hn u v,NumMoments.dot hn v v⟩

theorem constants {c : Num.Coef} {p u x y H h J : ℝ}
    (e : Contains c p u x y H h J) (t : Num.constants c = true) :
    BoolQField.Constants p u x y H h J := by
  simp only [Num.constants,Bool.and_eq_true] at t
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,f⟩,d⟩,i⟩,j⟩,k⟩ := t
  have hd : 0 < ((1000000:ℤ):ℝ) := by norm_num
  constructor
  · convert! enclosed e.cp hd a using 2 <;> norm_num
  · convert! enclosed e.cu hd b using 2 <;> norm_num
  · convert! enclosed e.cx hd f using 2 <;> norm_num
  · convert! enclosed e.cy hd d using 2 <;> norm_num
  · convert! enclosed e.cH hd i using 2 <;> norm_num
  · convert! enclosed e.ch hd j using 2 <;> norm_num
  · convert! enclosed e.cJ hd k using 2 <;> norm_num

theorem second_moment (xs : Num.Rows) (z : ℝ) :
    M xs false z ≤ z^2 * NumReal.dot xs X X + 2*z * NumReal.dot xs X Y +
      NumReal.dot xs Y Y := by
  let L (a : Num.Row) := value (X a) (Y a) z
  let F (f g : Num.Row → ℝ) (a : Num.Row) := f a*g a
  have h : (xs.map L).sum ≤ z^2*(xs.map (F X X)).sum + 2*z*(xs.map (F X Y)).sum +
      (xs.map (F Y Y)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have l : L a ≤ z^2*F X X a+2*z*F X Y a+F Y Y a := by
        unfold L value F response
        linarith only [sq_nonneg (err (X a) (Y a) z)]
      simp only [List.map_cons,List.sum_cons]
      linarith only [ih,l]
  unfold M NumReal.dot mean
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem top (hn : 0 < xs.length) (c : Num.covariance xs = true) (z : ℝ) (hz : 0.70 ≤ z) :
    M xs false z ≤ 1.32*(1+z^2) := by
  simp only [Num.covariance,Bool.and_eq_true] at c
  obtain ⟨⟨aa,bb⟩,ab⟩ := c
  have x : NumReal.dot xs X X < 1.294 := by
    convert! below (NumMoments.dot hn (fun t => t.1) (fun t => t.1)) aa using 1
    norm_num
  have y : NumReal.dot xs Y Y < 1.294 := by
    convert! below (NumMoments.dot hn (fun t => t.2.1) (fun t => t.2.1)) bb using 1
    norm_num
  have u : NumReal.dot xs X Y ≤ 0.024 := by
    convert! (enclosed (NumMoments.dot hn (fun t => t.1) (fun t => t.2.1))
      (by norm_num : 0 < ((1000:ℤ):ℝ)) ab).2 using 1
    norm_num
  refine (second_moment xs z).trans ?_
  linarith only [mul_le_mul_of_nonneg_left x.le (sq_nonneg z),y,
    mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ 2*z),sq_nonneg (z-1),sq_nonneg z]

theorem atPivot (hn : 0 < xs.length) (h : Num.tail xs = true) :
    (1.16896769 ≤ M xs false 0.70 ∧ M xs false 0.70 ≤ 1.16896770) ∧
    (0.84435394 ≤ P xs false 0.70 ∧ P xs false 0.70 ≤ 0.84435395) := by
  simp only [Num.tail,Bool.and_eq_true] at h
  obtain ⟨⟨u,v⟩,w⟩ := h
  have d : 0 < ((100000000:ℤ):ℝ) := by norm_num
  have f : Fits (Num.milli 700) 0.70 := by convert! milli 700 using 1; norm_num
  have g := moments hn false f u
  constructor
  · convert! enclosed g.1 d v using 2 <;> norm_num
  · convert! enclosed g.2 d w using 2 <;> norm_num

end Divergence.NumCoefficients
