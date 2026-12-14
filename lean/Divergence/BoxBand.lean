import Divergence.BoxSection
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Divergence.BoxBand
open BoxGrid

def hit (z s w : ℝ) : Prop :=
  |z| ≤ 1 ∧ |s/radius z| ≤ 1 ∧ |w| ≤ 1 ∧
    (BoolQ.box z (s/radius z) w ∨ BoolQ.tail z (s/radius z) w)

def slab (x y s w : ℝ) :=
  s ∈ Icc (A x * radius y) (B x * radius x) ∧ w ∈ Icc (U y) (V x)

def valid (x y : ℝ) :=
  0.09 ≤ x ∧ x ≤ y ∧ y ≤ 67/96 ∧ y - x ≤ 0.0001

theorem mesh (i : ℕ) (hi : i < count) : valid (z i) (z (i+1)) := by
  have hh : (i:ℝ)+1 ≤ 8192 := by exact_mod_cast (show i+1 ≤ 8192 from hi)
  unfold valid z count
  push_cast
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) i]
  constructor
  · linarith
  constructor <;> linarith

theorem rad (x : ℝ) : 1 ≤ radius x := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
theorem rad_pos (x : ℝ) : 0 < radius x := one_pos.trans_le (rad _)

theorem rad_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : radius x ≤ radius y := by
  apply Real.sqrt_le_sqrt; nlinarith

theorem widths {x y : ℝ} (h : valid x y) :
    A x * radius y ≤ B x * radius x ∧ U y ≤ V x ∧
    A y * radius x ≤ B y * radius y ∧ U x ≤ V y := by
  obtain ⟨hx,hxy,hy,hw⟩ := h
  have h₁ : 0 ≤ x := by linarith
  have h₂ := rad_le h₁ hxy
  have h₃ : radius y ≤ radius x + 0.001 := by
    have hu : y*y-x*x ≤ 0.0001*2 := by
      nlinarith only [mul_le_mul hw (show y+x ≤ 2 by linarith) (by linarith) (by norm_num)]
    have ex : radius x ^ 2 = 1+x*x := sq_sqrt (by nlinarith [sq_nonneg x])
    have ey : radius y ^ 2 = 1+y*y := sq_sqrt (by nlinarith [sq_nonneg y])
    apply le_of_sq_le_sq _ (by linarith [rad x])
    nlinarith only [ex,ey,hu,rad x]
  have h₄ : A x + 0.02 ≤ B x := by unfold A B; apply le_min <;> linarith
  have h₅ : 0 ≤ A x := by unfold A; linarith
  have ha : A x * radius y ≤ B x * radius x := by
    have hx' : A x ≤ 1 := by unfold A; linarith
    nlinarith only [mul_le_mul_of_nonneg_left h₃ h₅,
      mul_le_mul_of_nonneg_right h₄ (rad_pos x).le,hx',rad x]
  refine ⟨ha,?_,?_,?_⟩
  · unfold U V; apply le_min <;> linarith
  · refine (mul_le_mul (show A y ≤ A x by unfold A; linarith) h₂
      (rad_pos _).le h₅).trans (ha.trans ?_)
    exact mul_le_mul (show B x ≤ B y by unfold B; gcongr) h₂ (rad_pos x).le
      (le_min zero_le_one (by linarith))
  · unfold U V; apply le_min <;> linarith

theorem inner {x y t s w : ℝ} (h : valid x y) (ht : t ∈ Ico x y)
    (hs : slab x y s w) : hit t s w := by
  obtain ⟨hx,hxy,hy,_⟩ := h
  obtain ⟨hl,hr⟩ := ht
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hs
  have hp : 0 ≤ t := by linarith
  have hrect : (s/radius t,w) ∈ BoxSection.rect x y := by
    refine ⟨⟨(le_div_iff₀ (rad_pos _)).mpr ?_,(div_le_iff₀ (rad_pos _)).mpr ?_⟩,hc,hd⟩
    · exact (mul_le_mul_of_nonneg_left (rad_le hp hr.le) (by unfold A; linarith)).trans ha
    · exact hb.trans (mul_le_mul_of_nonneg_left (rad_le (by linarith) hl)
        (le_min zero_le_one (by linarith)))
  have hz : t ∈ Icc (0.09:ℝ) 0.70 := ⟨hx.trans hl,by linarith⟩
  obtain ⟨ht',ha',hw',hb'⟩ := (BoxSection.slice hz).mp
    ((BoxSection.rectangles (show t ∈ Icc x y from ⟨hl,hr.le⟩)).1 hrect)
  exact ⟨ht',ha',hw',Or.inl hb'⟩

theorem outer {x y t s w : ℝ} (h : valid x y) (ht : t ∈ Ico x y)
    (hs : hit t s w) : slab y x s w := by
  obtain ⟨hx,hxy,hy,_⟩ := h
  obtain ⟨hl,hr⟩ := ht
  obtain ⟨ht',ha,hw,hb|ht⟩ := hs
  · have hz : t ∈ Icc (0.09:ℝ) 0.70 := ⟨hx.trans hl,by linarith⟩
    have hrect := (BoxSection.slice hz).mpr ⟨ht',ha,hw,hb⟩
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ :=
      (BoxSection.rectangles (show t ∈ Icc x y from ⟨hl,hr.le⟩)).2 hrect
    refine ⟨⟨?_,?_⟩,h₃,h₄⟩
    · exact (mul_le_mul_of_nonneg_left (rad_le (by linarith) hl)
        (show 0 ≤ A y by unfold A; linarith)).trans
        ((le_div_iff₀ (rad_pos _)).mp h₁)
    · exact ((div_le_iff₀ (rad_pos _)).mp h₂).trans
        (mul_le_mul_of_nonneg_left (rad_le (by linarith) hr.le)
          (show 0 ≤ B y from le_min zero_le_one (by linarith)))
  · exfalso; linarith [ht.1]

theorem support {t s w : ℝ} (h : hit t s w) (he : w ≠ 1) : t ∈ Ico (z 0) (z count) := by
  obtain ⟨_,_,hw,hb|ht⟩ := h
  · have hu := lt_of_le_of_ne (abs_le.mp hw).2 he
    unfold z count
    norm_num
    constructor <;> linarith [hb.1,hb.2.2.2.2.1]
  · exact False.elim (he (le_antisymm (abs_le.mp hw).2 ht.2.2))

end Divergence.BoxBand
