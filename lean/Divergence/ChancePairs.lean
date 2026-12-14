import Divergence.ChanceTail

/-! Integer comparisons suffice to enclose each threshold, so the 303
covariances can be checked without evaluating an irrational square root.
All three entries of each row use the common denominator 2^80. -/
open MeasureTheory Filter
noncomputable section
namespace Divergence.ChancePairs
open ChanceNormal ChanceTail ChanceFlow Line

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def realEntry (n : ℕ) := (n : ℝ) / 2^80

def root (r : Row) : ℝ := -threshold (realEntry r.a) (realEntry r.b) (realEntry r.c)

def prob (r : Row) : ℝ :=
  (normal 1).real {x | blows (realEntry r.a) (realEntry r.b) (realEntry r.c) x}

def test (r : Row) : Bool :=
  decide (0 < r.a ∧ r.a < r.c ∧ 0 < r.b ∧
    9*r.a*r.c ≤ 100*r.b*r.b ∧ r.b*r.b ≤ r.a*r.c)

def upper (r : Row) (n : ℕ) : Bool :=
  decide (r.a*n*1000000 + r.b*1000000*1000000 ≤ r.b*n*n + r.c*n*1000000)

def lower (r : Row) (n : ℕ) : Bool :=
  decide (r.b*n*n + r.c*n*1000000 ≤ r.a*n*1000000 + r.b*1000000*1000000)

theorem formula {r : Row} (h : test r = true) : prob r = Φ (-root r) := by
  obtain ⟨_,ha,hb,_⟩ := of_decide_eq_true h
  have hac : realEntry r.a < realEntry r.c :=
    div_lt_div_of_pos_right (by exact_mod_cast ha) (by positivity)
  have hp : 0 < realEntry r.b := by unfold realEntry; positivity
  unfold prob root
  rw [(gaussian_line hac hp zero_lt_one).1,div_one,neg_neg]

private theorem equation {r : Row} (h : test r = true) :
    0 < root r ∧ (r.b:ℝ)*(root r)^2 + (r.c-r.a:ℝ)*root r = r.b := by
  obtain ⟨_,ha,hb,_⟩ := of_decide_eq_true h
  have hac : realEntry r.a < realEntry r.c :=
    div_lt_div_of_pos_right (by exact_mod_cast ha) (by positivity)
  have hp : 0 < realEntry r.b := by unfold realEntry; positivity
  have hz := threshold_zero hac hp
  have hz' : (realEntry r.a-realEntry r.c)*(-root r)+realEntry r.b*((-root r)^2-1)=0 := by
    unfold Line.slope at hz
    unfold root
    rw [neg_neg]
    have hw := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    linarith
  unfold realEntry at hz'
  constructor
  · exact neg_pos.mpr (threshold_interval hac hp).2
  · linarith only [hz']

private theorem strict {r : Row} (h : test r = true) {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) :
    (r.b:ℝ)*x^2 + (r.c-r.a:ℝ)*x < (r.b:ℝ)*y^2 + (r.c-r.a:ℝ)*y := by
  obtain ⟨_,ha,hb,_⟩ := of_decide_eq_true h
  have hd : 0 < (r.c-r.a:ℝ) := sub_pos.mpr (by exact_mod_cast ha)
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy.le _) (by positivity))
    (mul_lt_mul_of_pos_left hy hd)

theorem root_le {r : Row} {n : ℕ} (h : test r = true) (hi : upper r n = true) :
    root r ≤ (n:ℝ)/1000000 := by
  have hb : (r.a:ℝ)*n*1000000 + r.b*1000000*1000000 ≤ (r.b:ℝ)*n*n + r.c*n*1000000 :=
    by exact_mod_cast of_decide_eq_true hi
  by_contra! hg
  have he := strict h (by positivity) hg
  linarith only [he,hb,(equation h).2]

theorem le_root {r : Row} {n : ℕ} (h : test r = true) (lo : lower r n = true) :
    (n:ℝ)/1000000 ≤ root r := by
  have hb : (r.b:ℝ)*n*n + r.c*n*1000000 ≤ (r.a:ℝ)*n*1000000 + r.b*1000000*1000000 :=
    by exact_mod_cast of_decide_eq_true lo
  by_contra! hg
  have he := strict h (equation h).1.le hg
  linarith only [he,hb,(equation h).2]

theorem above {r : Row} {n : ℕ} {p : ℝ} (h : test r = true) (hi : upper r n = true)
    (low : p < Φ (-(n:ℝ)/1000000)) : p < prob r := by
  rw [formula h]
  rcases (root_le h hi).eq_or_lt with he|he
  · rw [he,← neg_div]
    exact low
  exact low.trans (phi_lt (by linarith))

theorem below {r : Row} {n : ℕ} {p : ℝ} (h : test r = true) (lo : lower r n = true)
    (high : Φ (-(n:ℝ)/1000000) < p) : prob r < p := by
  rw [formula h]
  rcases (le_root h lo).eq_or_lt with he|he
  · rw [← he,← neg_div]
    exact high
  exact (phi_lt (by linarith)).trans high

theorem precision {r : Row} {n : ℕ} {p q : ℝ}
    (h : test r = true) (hl : lower r n = true) (hu : upper r (n+1) = true)
    (hn : n+1 ≤ 1000000) (hp : p < 1/2) (hq : q < 1/2)
    (u : primitive (((n+1:ℕ):ℝ)/1000000) + radius < (1/2-p)*2.506627)
    (l : (1/2-q)*2.506629 < primitive ((n:ℝ)/1000000) - radius) :
    p < prob r ∧ prob r < q := by
  constructor
  · apply above h hu
    rw [neg_div]
    apply tail_gt _ hp u
    exact ⟨by positivity,by rw [div_le_iff₀ (by norm_num),one_mul]; exact_mod_cast hn⟩
  · apply below h hl
    rw [neg_div]
    apply tail_lt _ hq l
    exact ⟨by positivity,by rw [div_le_iff₀ (by norm_num),one_mul]; exact_mod_cast (show n ≤ 1000000 by omega)⟩

end Divergence.ChancePairs
