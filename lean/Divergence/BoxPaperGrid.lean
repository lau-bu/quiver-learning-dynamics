import Divergence.BoxSection

/-! Appendix E.3. On each of the 4096 cells we evaluate both horizontal
bounds in the same scale, namely the radius at the density endpoint.
The vertical interval may be empty, even on a cell that has positive mass. -/
open Real
namespace Divergence.BoxPaperGrid
open BoxGrid BoxAngle BoxSection NumSound

/-- The integral over a rectangle, without the common factor 1/(2π²).
The endpoint x sets both a bounds and the upper w bound. The endpoint y
sets the lower w bound and the argument of the density. -/
noncomputable def value (x y : ℝ) : ℝ :=
  if U y ≤ V x then
    area (A x * radius y) (B x * radius y) (U y) (V x) * (1+y*y)⁻¹
  else 0

def endpoint (i : ℕ) : Num.I :=
  Num.ratio (9 * 4096 + 61 * (i : ℤ)) (100 * 4096)

theorem endpoint_ok (i : ℕ) : Fits (endpoint i) (edge i) := by
  unfold endpoint edge
  convert NumSound.ratio (9 * 4096 + 61 * (i : ℤ)) (100 * 4096) (by norm_num) using 1
  push_cast
  ring

/-- For adjacent edges the sloping upper bound in w is always larger
than the lower bound. Only the cap at one can make the interval empty.
Edge 4082 precedes the cutoff 67/96, and edge 4083 follows it. -/
theorem nonempty_iff (i j : ℕ) (hj : j ≤ i+1) :
    U (edge j) ≤ V (edge i) ↔ j ≤ 4082 := by
  have h : (j:ℝ) ≤ i + 1 := by exact_mod_cast hj
  have hn := Nat.cast_nonneg (α := ℝ) i
  unfold U V edge
  rw [le_min_iff]
  constructor
  · rintro ⟨h₁,_⟩
    by_contra! hh
    have : (4083:ℝ) ≤ j := by exact_mod_cast (show 4083 ≤ j from hh)
    linarith
  · intro hh
    have : (j:ℝ) ≤ 4082 := by exact_mod_cast hh
    constructor <;> linarith

def cell (i j : ℕ) : Num.I :=
  if j ≤ 4082 then
    let x := endpoint i
    let y := endpoint j
    BoxGrid.rect (ai x * ri y) (bi x * ri y) (ui y) (vi x) * inv1 (Num.one + y*y)
  else Num.number 0

theorem cell_ok (i j : ℕ) (hi : i ≤ 4096) (hj : j ≤ i+1) :
    Fits (cell i j) (value (edge i) (edge j)) := by
  unfold cell value
  by_cases h : j ≤ 4082
  · rw [if_pos h,if_pos ((nonempty_iff i j hj).mpr h)]
    have hx := endpoint_ok i
    have hy := endpoint_ok j
    have h₁ := NumSound.mul (ai_ok hx) (ri_ok hy)
    have h₂ := NumSound.mul (bi_ok hx) (ri_ok hy)
    have h₃ := ui_ok hy
    have h₄ := vi_ok hx
    have hi' : (i:ℝ) ≤ 4096 := by exact_mod_cast hi
    have ha : 0 ≤ A (edge i) * radius (edge j) := mul_nonneg
      (by unfold A edge; linarith) (sqrt_nonneg _)
    have hb : 0 ≤ B (edge i) * radius (edge j) := mul_nonneg
      (le_min zero_le_one (by unfold edge; positivity)) (sqrt_nonneg _)
    have hc : 0 ≤ U (edge j) := by unfold U edge; positivity
    have hd : 0 ≤ V (edge i) := le_min zero_le_one (by unfold edge; positivity)
    have ht : V (edge i) ≤ 1 := min_le_left _ _
    have hu := ((nonempty_iff i j hj).mpr h).trans ht
    exact NumSound.mul (NumSound.sub (NumSound.sub (NumSound.add
      (corner_ok h₂ h₄ hb hd ht) (corner_ok h₁ h₃ ha hc hu))
      (corner_ok h₂ h₃ hb hc hu)) (corner_ok h₁ h₄ ha hd ht))
      (inv_ok (NumSound.add NumSound.one (NumSound.mul hy hy)) (by nlinarith [sq_nonneg (edge j)]))
  · rw [if_neg h,if_neg (mt (nonempty_iff i j hj).mp h)]
    exact NumSound.zero

def lower (k : ℕ) := cell k (k+1)
def upper (k : ℕ) := cell (k+1) k

theorem lower_ok {k : ℕ} (hk : k < 4096) :
    Fits (lower k) (value (edge k) (edge (k+1))) :=
  cell_ok k (k+1) hk.le le_rfl

theorem upper_ok {k : ℕ} (hk : k < 4096) :
    Fits (upper k) (value (edge (k+1)) (edge k)) :=
  cell_ok (k+1) k hk (by omega)

def strips : ℕ → Num.I
  | 0 => Num.number 0
  | k+1 => strips k + Num.span (lower k) (upper k)

/-- Clear denominators for the cell width 61/(100·4096), the two bounds
on π, and the fixed-point scale. -/
def passed : Bool :=
  decide (34887 * (2*3141593^2) * (100*4096) * Num.S <
            10^8 * 10^12 * 61 * (strips 4096).l ∧
          10^8 * 10^12 * 61 * (strips 4096).h <
            34941 * (2*3141592^2) * (100*4096) * Num.S)

private theorem conversion {l u : ℤ} {p : ℝ} (hp : 0 ≤ p)
    (ok : 34887 * (2*3141593^2) * (100*4096) * Num.S <
            10^8 * 10^12 * 61 * l ∧
          10^8 * 10^12 * 61 * u <
            34941 * (2*3141592^2) * (100*4096) * Num.S)
    (hb : Fits ⟨l,u⟩ (2*π^2 / (0.61 / 4096) * p)) :
    0.00034887 < p ∧ p < 0.00034941 := by
  have lo : (34887:ℝ) * (2*3141593^2) * (100*4096) * Num.S <
            10^8 * 10^12 * 61 * l := by exact_mod_cast ok.1
  have hi : (10:ℝ)^8 * 10^12 * 61 * u <
            34941 * (2*3141592^2) * (100*4096) * Num.S := by exact_mod_cast ok.2
  have pi₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.141592) pi_gt_d6.le 2) hp
  have pi₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2) hp
  unfold Fits at hb
  norm_num [Num.S] at hb lo hi
  constructor
  · linarith only [pi₂,lo,hb.1]
  · linarith only [pi₁,hi,hb.2]

theorem convert_bounds {p : ℝ} (hp : 0 ≤ p) (ok : passed = true)
    (hb : Fits (strips 4096) (2*π^2 / (0.61 / 4096) * p)) :
    0.00034887 < p ∧ p < 0.00034941 :=
  conversion (l := (strips 4096).l) (u := (strips 4096).h) hp (of_decide_eq_true ok) hb

end Divergence.BoxPaperGrid
