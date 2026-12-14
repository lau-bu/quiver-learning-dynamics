import Divergence.NumFaces

/-! Verification on the entire closed region B. On an a-face the
parameter in [0,1] describes the remaining w coordinate, and on
a w-face it describes a. The cubic bound is uniform in a. -/
open Set
noncomputable section
namespace Divergence.NumRegion
open Divergence.NumSound Divergence.NumGrid Divergence.NumFaces
open Divergence.BoolQGradient Divergence.BoolQ

set_option maxHeartbeats 800000 in
theorem slice {q : Profile} {c : Num.Coef} (co : same c q)
    {i j k : Num.I} {z a w : ℝ}
    (hz : Fits i z) (hm : Fits j (q.M z)) (hp : Fits k (q.P z))
    (good : Num.onGrid (Num.number 0) Num.one 128 (Num.sides c i j k) = true)
    (reg : box z a w) :
    0.427 < Z q z a w ∧
    (a = 0.740 - 0.700*z → 0.037 < A q z a w + 0.700*a*Z q z a w) ∧
    (a = 0.640 + 0.750*z → 0.354 < 0.750*a*Z q z a w - A q z a w) ∧
    (w = 0.665 + 0.480*z → 0.033 < W q z a w - 0.480*a*Z q z a w) ∧
    (w = 0.610 + 2.200*z → 0.419 < 2.200*a*Z q z a w - W q z a w) := by
  obtain ⟨_,_,lb,ub,lw,uw⟩ := reg
  have p := decimal 700 0.700 (by norm_num)
  have r := decimal 750 0.750 (by norm_num)
  have s := decimal 480 0.480 (by norm_num)
  have v := decimal 2200 2.200 (by norm_num)
  have b := sub (decimal 740 0.740 (by norm_num)) (mul p hz)
  have u := add (decimal 640 0.640 (by norm_num)) (mul r hz)
  have l := add (decimal 665 0.665 (by norm_num)) (mul s hz)
  have e := add (decimal 610 0.610 (by norm_num)) (mul v hz)
  obtain ⟨x,hx,ex⟩ := parameter (show a ∈ Icc _ _ from ⟨lb,ub⟩)
  obtain ⟨y,hy,ey⟩ := parameter (show w ∈ Icc _ _ from ⟨lw,uw⟩)
  obtain ⟨t,ht,tx⟩ := cover zero one (by decide : 0 < (128:ℕ)) good hx
  obtain ⟨m,h,ty⟩ := cover zero one (by decide : 0 < (128:ℕ)) good hy
  have av := segment b u ht
  have wv := segment l e h
  rw [← ex] at av
  rw [← ey] at wv
  simp only [Num.sides,Bool.and_eq_true] at tx ty
  obtain ⟨⟨⟨_,c1⟩,c2⟩,_⟩ := tx
  obtain ⟨⟨⟨⟨a1,a2⟩,_⟩,_⟩,z1⟩ := ty
  refine ⟨?_,fun ha => ?_,fun ha => ?_,fun hw => ?_,fun hw => ?_⟩
  · have f := above (cubic co hz hm hp (span b u lb ub) wv) z1
    convert! f using 1
    norm_num
  · rw [ha]
    convert! above (add (aField co hz hm b wv)
      (mul (mul p b) (zField co hz hm hp b wv))) a1 using 1
    norm_num
  · rw [ha]
    convert! above (sub (mul (mul r u) (zField co hz hm hp u wv))
      (aField co hz hm u wv)) a2 using 1
    norm_num
  · rw [hw]
    convert! above (sub (wField co hz hm av l)
      (mul (mul s av) (zField co hz hm hp av l))) c1 using 1
    norm_num
  · rw [hw]
    convert! above (sub (mul (mul v av) (zField co hz hm hp av e))
      (wField co hz hm av e)) c2 using 1
    norm_num

theorem region {xs : Num.Rows} {q : Profile}
    (hn : 0 < xs.length) (co : same (Num.coeff xs) q)
    (hm : q.M = NumReal.M xs false) (hp : q.P = NumReal.P xs false)
    (good : Num.onGrid (Num.milli 90) (Num.milli 700) 128 (Num.boxTest xs (Num.coeff xs)) = true) :
    intervals q ∧ (∀ z a w, box z a w → 0.427 < Z q z a w) := by
  suffices h : ∀ z a w, box z a w → 0.427 < Z q z a w ∧
      ((a = 0.740 - 0.700*z → 0.037 < A q z a w + 0.700*a*Z q z a w) ∧
       (a = 0.640 + 0.750*z → 0.354 < 0.750*a*Z q z a w - A q z a w) ∧
       (w = 0.665 + 0.480*z → 0.033 < W q z a w - 0.480*a*Z q z a w) ∧
       (w = 0.610 + 2.200*z → 0.419 < 2.200*a*Z q z a w - W q z a w)) by
    exact ⟨fun z a w r => ⟨(h z a w r).1.le,(h z a w r).2⟩, fun z a w r => (h z a w r).1⟩
  intro z a w reg
  obtain ⟨i,hi,test⟩ := cover (decimal 90 0.09 (by norm_num)) (decimal 700 0.70 (by norm_num))
    (by decide : 0 < (128:ℕ)) good (show z ∈ Icc _ _ from ⟨reg.1,reg.2.1⟩)
  simp only [Num.boxTest,Bool.and_eq_true] at test
  have t := NumMoments.moments hn false hi test.1
  rw [← hm,← hp] at t
  exact slice co hi t.1 t.2 test.2 reg

theorem arc {xs : Num.Rows} (hn : 0 < xs.length)
    {a b : Num.I} {l h : ℝ} (ha : Fits a l) (hb : Fits b h)
    {n : ℕ} (hpos : 0 < n) {s : Bool} (g : Num.onGrid a b n (Num.angular xs s) = true) :
    ∀ z ∈ Icc l h, 0.55 < NumReal.M xs s z/(1+z^2) := by
  intro z hz
  obtain ⟨i,hi,u⟩ := cover ha hb hpos g hz
  simp only [Num.angular,Bool.and_eq_true] at u
  have t := (NumMoments.moments hn s hi u.1).1
  rw [div_eq_mul_inv]
  convert! above (mul t (inverse (NumMoments.denominator hi) u.1)) u.2 using 1
  norm_num

theorem endpoint {xs : Num.Rows} (hn : 0 < xs.length) {s : Bool}
    {a : Num.I} {z : ℝ} (h : Fits a z) (e : Num.endpoint xs s a = true) :
    (if s then 0.270 else 0.080) <
      NumReal.P xs s z-z*(NumReal.M xs s z/(1+z^2)) := by
  simp only [Num.endpoint,Bool.and_eq_true] at e
  have t := NumMoments.moments hn s h e.1
  rw [div_eq_mul_inv]
  convert! above (sub t.2 (mul h (mul t.1 (inverse (NumMoments.denominator h) e.1)))) e.2 using 1
  cases s <;> norm_num

end Divergence.NumRegion
