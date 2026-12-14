import Divergence.Num
import Divergence.BoolQCompact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The real-valued sample functions and the two fixed charts.
Every saved coordinate is an exact integer multiple of 2⁻¹⁰⁰. -/
open Real
noncomputable section
namespace Divergence.NumReal
open Divergence.Num

def X (a : Row) := (a.1:ℝ)/S
def Y (a : Row) := (a.2.1:ℝ)/S
def U (a : Row) := (a.2.2.1:ℝ)/S
def V (a : Row) := (a.2.2.2:ℝ)/S
def mean (xs : Rows) (f : Row → ℝ) := (xs.map f).sum / xs.length
def dot (xs : Rows) (f g : Row → ℝ) := mean xs fun a => f a * g a
def first (s : Bool) (a : Row) := if s then Y a else X a
def second (s : Bool) (a : Row) := if s then X a else Y a
def response (x y z : ℝ) := z*x+y
def t (x y z : ℝ) := response x y z / (1+z^2)
def dt (x y z : ℝ) := (x-2*z*t x y z)/(1+z^2)
def err (x y z : ℝ) := response x y z-z*tanh (z*t x y z)-tanh (t x y z)
def derr (x y z : ℝ) :=
  x-tanh (z*t x y z)-z*(1-(tanh (z*t x y z))^2)*(t x y z+z*dt x y z)-
    (1-(tanh (t x y z))^2)*dt x y z

def value (x y z : ℝ) := response x y z ^ 2 - err x y z ^ 2
def half (x y z : ℝ) := response x y z*x - err x y z*derr x y z
def M (xs : Rows) (s : Bool) (z : ℝ) := mean xs fun a => value (first s a) (second s a) z
def P (xs : Rows) (s : Bool) (z : ℝ) := mean xs fun a => half (first s a) (second s a) z
def component (x y u : ℝ) := x*sin u+y*cos u
def ang (x y u : ℝ) :=
  let v := component x y u
  v^2 - (v - sin u*tanh (sin u*v) - cos u*tanh (cos u*v))^2
def m (xs : Rows) (u : ℝ) := mean xs fun a => ang (X a) (Y a) u
def b (xs : Rows) (u : ℝ) := deriv (m xs) u / 2

end Divergence.NumReal
