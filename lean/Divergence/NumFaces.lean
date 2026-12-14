import Divergence.NumCoefficients
import Divergence.NumGrid

/-! Each interval polynomial here is connected to its real gradient
component. For the interior test the cubic is expanded first, so
the free coordinate a may range over the whole slice. -/
noncomputable section
namespace Divergence.NumFaces
open Divergence.NumSound Divergence.NumCoefficients Divergence.NumGrid
open Divergence.BoolQGradient
variable {c : Num.Coef} {q : Profile} {Z₀ M₀ P₀ A₀ W₀ : Num.I} {z a w : ℝ}

abbrev same (c : Num.Coef) (q : Profile) := Contains c q.p q.u q.x q.y q.H q.h q.J

theorem den (k : Fits Z₀ z) (u : Fits A₀ a) (v : Fits W₀ w) :
    Fits (Num.den Z₀ A₀ W₀) (BoolQField.den z a w) := by
  unfold BoolQField.den
  rw [sq a,sq w]
  exact add (add one (mul (mul u u) (NumMoments.denominator k))) (mul v v)

theorem numerator (h : same c q) (k : Fits Z₀ z) (m : Fits M₀ (q.M z))
    (u : Fits A₀ a) (v : Fits W₀ w) : Fits (Num.num c Z₀ M₀ A₀ W₀) (num q z a w) := by
  have t := sub (mul (add (mul h.cp k) h.cx) v) (add (mul h.cu k) h.cy)
  unfold num
  rw [sq a,sq w,← mul_assoc (q.M z),← mul_assoc q.H]
  exact add (sub (add (add (mul (mul m u) u) (mul (mul two u) t))
    (mul (mul h.cH v) v)) (mul (mul two h.ch) v)) h.cJ

theorem zField (h : same c q) (k : Fits Z₀ z) (m : Fits M₀ (q.M z))
    (p : Fits P₀ (q.P z)) (u : Fits A₀ a) (v : Fits W₀ w) :
    Fits (Num.Z c Z₀ M₀ P₀ A₀ W₀) (Z q z a w) :=
  sub (mul (add (mul p u) (sub (mul h.cp v) h.cu)) (den k u v))
    (mul (mul k u) (numerator h k m u v))

theorem aField (h : same c q) (k : Fits Z₀ z) (m : Fits M₀ (q.M z))
    (u : Fits A₀ a) (v : Fits W₀ w) :
    Fits (Num.A c Z₀ M₀ A₀ W₀) (A q z a w) :=
  sub (mul (sub (add (mul m u) (mul (add (mul h.cp k) h.cx) v))
    (add (mul h.cu k) h.cy)) (den k u v))
    (mul (mul (NumMoments.denominator k) u) (numerator h k m u v))

theorem wField (h : same c q) (k : Fits Z₀ z) (m : Fits M₀ (q.M z))
    (u : Fits A₀ a) (v : Fits W₀ w) :
    Fits (Num.W c Z₀ M₀ A₀ W₀) (W q z a w) :=
  sub (mul (sub (add (mul (add (mul h.cp k) h.cx) u) (mul h.cH v)) h.ch) (den k u v))
    (mul v (numerator h k m u v))

theorem cubic (h : same c q) (k : Fits Z₀ z) (m : Fits M₀ (q.M z))
    (p : Fits P₀ (q.P z)) (u : Fits A₀ a) (v : Fits W₀ w) :
    Fits (Num.cubic c Z₀ M₀ P₀ A₀ W₀) (Z q z a w) := by
  have r := NumMoments.denominator k
  have c3 := sub (mul r p) (mul k m)
  have c2 := sub (mul r (sub (mul h.cp v) h.cu)) (mul (mul two k)
    (sub (mul (add (mul h.cp k) h.cx) v) (add (mul h.cu k) h.cy)))
  have c1 := sub (add (add (mul (mul (sub p (mul k h.cH)) v) v)
    (mul (mul (mul two k) h.ch) v)) p) (mul k h.cJ)
  have c0 := mul (sub (mul h.cp v) h.cu) (add (mul v v) one)
  have eq := add (add (add (mul (mul (mul c3 u) u) u) (mul (mul c2 u) u)) (mul c1 u)) c0
  convert! eq using 1
  unfold Z num BoolQField.den
  ring

theorem segment {l h t : ℝ} {a b i : Num.I} (u : Fits a l) (v : Fits b h) (w : Fits i t) :
    Fits (Num.segment a b i) (l+(h-l)*t) := add u (mul (sub v u) w)

theorem decimal (n : ℤ) (x : ℝ) (e : x = (n:ℝ)/1000) : Fits (Num.milli n) x :=
  e.symm ▸ milli n

end Divergence.NumFaces
