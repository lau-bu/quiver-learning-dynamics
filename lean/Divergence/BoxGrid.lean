import Divergence.BoxAngle
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
open Real Filter Topology MeasureTheory
namespace Divergence.BoxGrid
open Num BoxAngle NumSound

def count : ℕ := 8192
def zi (i : ℕ) := Num.ratio (216*(count:ℤ)+1459*(i:ℤ)) (2400*(count:ℤ))
noncomputable def z (i : ℕ) : ℝ := (216*(count:ℝ)+1459*(i:ℝ)) / (2400*(count:ℝ))
noncomputable def radius (x : ℝ) := √(1+x*x)
noncomputable def A (x : ℝ) := 0.740 - 0.700*x
noncomputable def B (x : ℝ) := min 1 (0.640 + 0.750*x)
noncomputable def U (x : ℝ) := 0.665 + 0.480*x
noncomputable def V (x : ℝ) := min 1 (0.610 + 2.200*x)

def ai (x : I) := Num.milli 740 - Num.milli 700 * x
def bi (x : I) := cap (Num.milli 640 + Num.milli 750 * x)
def ui (x : I) := Num.milli 665 + Num.milli 480 * x
def vi (x : I) := cap (Num.milli 610 + Num.milli 2200 * x)
def ri (x : I) := root (Num.one + x*x)

def rect (a b c d : I) := corner b d + corner a c - corner b c - corner a d
noncomputable def area (a b c d : ℝ) :=
  angle b d + angle a c - angle b c - angle a d

/-- With x < y this is the inner box on a grid strip. With y < x
it is the outer box, evaluated with reversed arguments. -/
def tile (x y : I) :=
  rect (ai x * ri y) (bi x * ri x) (ui y) (vi x) * inv1 (Num.one + y*y)
noncomputable def value (x y : ℝ) :=
  area (A x * radius y) (B x * radius x) (U y) (V x) * (1+y*y)⁻¹

def strips : ℕ → I
  | 0 => Num.number 0
  | n+1 =>
    let x := zi n
    let y := zi (n+1)
    strips n + Num.span (tile x y) (tile y x)

def passed : Bool :=
  decide (34887 * (2*3141593^2) * (2400*(count:ℤ)) * S <
            10^8 * 10^12 * 1459 * (strips count).l ∧
          10^8 * 10^12 * 1459 * (strips count).h <
            34941 * (2*3141592^2) * (2400*(count:ℤ)) * S)

theorem zi_ok (i : ℕ) : Fits (zi i) (z i) := by
  simpa only [z,zi,Int.cast_add, Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    using NumSound.ratio (216*(count:ℤ)+1459*(i:ℤ)) (2400*(count:ℤ)) (by norm_num [count])

theorem ri_ok {x : I} {t : ℝ} (h : Fits x t) : Fits (ri x) (radius t) :=
  root_ok (NumSound.add NumSound.one (NumSound.mul h h)) (by nlinarith [sq_nonneg t])

theorem ai_ok {x : I} {t : ℝ} (h : Fits x t) : Fits (ai x) (A t) := by
  unfold A
  convert NumSound.sub (NumSound.milli 740) (NumSound.mul (NumSound.milli 700) h) using 1
  all_goals norm_num [ai,ui]

theorem bi_ok {x : I} {t : ℝ} (h : Fits x t) : Fits (bi x) (B t) := by
  unfold B
  apply cap_ok
  convert NumSound.add (NumSound.milli 640) (NumSound.mul (NumSound.milli 750) h) using 1
  all_goals norm_num [ai,ui]

theorem ui_ok {x : I} {t : ℝ} (h : Fits x t) : Fits (ui x) (U t) := by
  unfold U
  convert NumSound.add (NumSound.milli 665) (NumSound.mul (NumSound.milli 480) h) using 1
  all_goals norm_num [ai,ui]

theorem vi_ok {x : I} {t : ℝ} (h : Fits x t) : Fits (vi x) (V t) := by
  unfold V
  apply cap_ok
  convert NumSound.add (NumSound.milli 610) (NumSound.mul (NumSound.milli 2200) h) using 1
  all_goals norm_num [ai,ui]

theorem tile_ok {x y : I} {t u : ℝ} (h : Fits x t) (k : Fits y u)
    (a : t ∈ Set.Icc (0.09:ℝ) (67/96)) (b : u ∈ Set.Icc (0.09:ℝ) (67/96)) :
    Fits (tile x y) (value t u) := by
  have h₁ := NumSound.mul (ai_ok h) (ri_ok k)
  have h₂ := NumSound.mul (bi_ok h) (ri_ok h)
  have h₃ := ui_ok k
  have h₄ := vi_ok h
  have ha : 0 ≤ A t * radius u := mul_nonneg (by unfold A; linarith [a.2]) (sqrt_nonneg _)
  have hb : 0 ≤ B t * radius t := mul_nonneg
    (le_min zero_le_one (by linarith [a.1])) (sqrt_nonneg _)
  have hc : 0 ≤ U u := by unfold U; linarith [b.1]
  have hd : 0 ≤ V t := le_min zero_le_one (by linarith [a.1])
  have ht : V t ≤ 1 := min_le_left _ _
  have hu' : U u ≤ 1 := by unfold U; linarith [b.2]
  exact NumSound.mul (NumSound.sub (NumSound.sub (NumSound.add
    (corner_ok h₂ h₄ hb hd ht) (corner_ok h₁ h₃ ha hc hu'))
    (corner_ok h₂ h₃ hb hc hu')) (corner_ok h₁ h₄ ha hd ht))
    (inv_ok (NumSound.add NumSound.one (NumSound.mul k k)) (by nlinarith [sq_nonneg u]))

end Divergence.BoxGrid
