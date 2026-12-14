import Divergence.NumReal
import Divergence.NumExp

/-! Soundness for the nonlinear sample averages, including the derivative.
The fold is simultaneous so each activation enclosure is evaluated only once. -/
open Real
noncomputable section
namespace Divergence.NumMoments
open Divergence.Num Divergence.NumSound Divergence.NumReal

theorem denominator {z : I} {v : ℝ} (h : Fits z v) : Fits (r z) (1+v^2) := by
  rw [sq]
  exact add NumSound.one (mul h h)

theorem pair {x y z : I} {l u v : ℝ} (hx : Fits x l) (hy : Fits y u) (hz : Fits z v)
    (p : pos (r z) = true) :
    let out := Num.pair z (recip (r z)) x y
    Fits out.1 (value l u v) ∧ Fits out.2 (half l u v) := by
  have di := inverse (denominator hz) p
  have Y : Fits (z*x+y) (response l u v) := add (mul hz hx) hy
  have et : Fits ((z*x+y)*recip (r z)) (t l u v) := by
    unfold t
    rw [div_eq_mul_inv]
    exact mul Y di
  have de : Fits (x-Num.two*z*((z*x+y)*recip (r z))) (l-2*v*t l u v) :=
    sub hx (mul (mul NumSound.two hz) et)
  have dt' := mul de di
  rw [← div_eq_mul_inv] at dt'
  have f := NumExp.tanh (mul hz et)
  have g := NumExp.tanh et
  have E := sub (sub Y (mul hz f)) g
  have dE := sub (sub (sub hx f) (mul (mul hz (sub NumSound.one (mul f f)))
    (add et (mul hz dt')))) (mul (sub NumSound.one (mul g g)) dt')
  unfold value half derr
  simp only [sq]
  exact ⟨sub (mul Y Y) (mul E E),sub (mul Y hx) (mul E dE)⟩

theorem joint (xs : Rows) (F : Row → I × I) (f g : Row → ℝ)
    (h : ∀ a, Fits (F a).1 (f a) ∧ Fits (F a).2 (g a)) :
    Fits (sums xs F).1 (xs.map f).sum ∧ Fits (sums xs F).2 (xs.map g).sum := by
  let step (b : I × I) (a : Row) := (b.1+(F a).1,b.2+(F a).2)
  have aux (ys : Rows) (b : I × I) (x y : ℝ) (hx : Fits b.1 x) (hy : Fits b.2 y) :
      Fits (ys.foldl step b).1 (x+(ys.map f).sum) ∧ Fits (ys.foldl step b).2 (y+(ys.map g).sum) := by
    induction ys generalizing b x y with
    | nil => simpa using And.intro hx hy
    | cons a ys ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons,← add_assoc]
      exact ih _ _ _ (add hx (h a).1) (add hy (h a).2)
  have t := aux xs (Num.number 0,Num.number 0) 0 0 NumSound.zero NumSound.zero
  rw [zero_add,zero_add] at t
  exact t

theorem moments {xs : Rows} (hn : 0 < xs.length) (s : Bool) {z : I} {v : ℝ}
    (hz : Fits z v) (p : pos (r z) = true) :
    Fits (Num.moments xs s z).1 (M xs s v) ∧ Fits (Num.moments xs s z).2 (P xs s v) := by
  have a (w : Row) : Fits (inputs s w).1 (first s w) ∧ Fits (inputs s w).2 (second s w) := by
    cases s
    · exact ⟨NumSound.point _,NumSound.point _⟩
    · exact ⟨NumSound.point _,NumSound.point _⟩
  have h := joint xs _ _ _ (fun w => pair (a w).1 (a w).2 hz p)
  exact ⟨NumSound.divN h.1 hn,NumSound.divN h.2 hn⟩

theorem dot {xs : Rows} (hn : 0 < xs.length) (f g : Row → ℤ) :
    Fits (Num.dot xs f g) (NumReal.dot xs (fun a => (f a:ℝ)/S) (fun a => (g a:ℝ)/S)) := by
  let step := fun (b : I) (a : Row) => b+Num.point (f a)*Num.point (g a)
  let F := fun a => ((f a:ℝ)/S)*((g a:ℝ)/S)
  have aux (ys : Rows) (b : I) (x : ℝ) (h : Fits b x) :
      Fits (ys.foldl step b) (x+(ys.map F).sum) := by
    induction ys generalizing b x with
    | nil => simpa using h
    | cons a ys ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons,← add_assoc]
      exact ih _ _ (add h (mul (NumSound.point (f a)) (NumSound.point (g a))))
  have b := aux xs _ 0 NumSound.zero
  rw [zero_add] at b
  exact NumSound.divN b hn

end Divergence.NumMoments
