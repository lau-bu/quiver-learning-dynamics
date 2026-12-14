import Divergence.NumSound
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
open Real Finset Filter Topology
namespace Divergence.BoxAngle
open Num NumSound

def root (a : I) : I :=
  ⟨(a.l*S).toNat.sqrt, ((a.h*S).toNat.sqrt : ℤ) + 1⟩

def inv1 (a : I) := recip ⟨max S a.l, a.h⟩
def cap (a : I) : I := ⟨min S a.l, min S a.h⟩

theorem cap_ok {a : I} {x : ℝ} (h : Fits a x) : Fits (cap a) (min 1 x) := by
  unfold Fits cap
  have eq : min 1 x * (S:ℝ) = min (S:ℝ) (x*S) := by
    rcases le_total 1 x with g|g
    · rw [min_eq_left g,one_mul,min_eq_left (le_mul_of_one_le_left scale.le g)]
    · rw [min_eq_right g,min_eq_right (mul_le_of_le_one_left scale.le g)]
  simp only [Int.cast_min,eq]
  exact ⟨min_le_min le_rfl h.1,min_le_min le_rfl h.2⟩

theorem inv_ok {a : I} {x : ℝ} (h : Fits a x) (hx : 1 ≤ x) : Fits (inv1 a) x⁻¹ := by
  apply NumSound.inverse
  · refine ⟨?_,h.2⟩
    simp only [Int.cast_max]
    exact max_le (le_mul_of_one_le_left scale.le hx) h.1
  · exact decide_eq_true (lt_of_lt_of_le (by decide : 0 < S) (le_max_left _ a.l))

theorem root_ok {a : I} {x : ℝ} (h : Fits a x) (hx : 0 ≤ x) : Fits (root a) (√x) := by
  have hh := mul_le_mul_of_nonneg_right h.2 scale.le
  have hl := mul_le_mul_of_nonneg_right h.1 scale.le
  have hu : (0:ℤ) ≤ a.h*S := by
    have ht := (mul_nonneg (mul_nonneg hx scale.le) scale.le).trans hh
    exact_mod_cast ht
  have eq : (√x * (S:ℝ)) ^ 2 = x*S*S := by rw [mul_pow,Real.sq_sqrt hx]; ring
  unfold Fits root
  constructor
  · rw [Int.cast_natCast]
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) scale.le)
    rw [eq]
    by_cases hneg : a.l*S < 0
    · rw [Int.toNat_of_nonpos hneg.le]
      simpa using mul_nonneg (mul_nonneg hx scale.le) scale.le
    have t : (((a.l*S).toNat.sqrt:ℕ):ℤ)^2 ≤ a.l*S := by
      simpa [sq,Int.toNat_of_nonneg (not_lt.mp hneg)] using
        (Int.ofNat_le.mpr (Nat.sqrt_le (a.l*S).toNat))
    exact le_trans (by exact_mod_cast t : (((a.l*S).toNat.sqrt:ℕ):ℝ)^2 ≤ (a.l:ℝ)*S) hl
  · push_cast
    apply le_of_sq_le_sq _ (by positivity)
    rw [eq]
    have t : a.h*S < ((((a.h*S).toNat.sqrt:ℕ):ℤ) + 1)^2 := by
      simpa [sq,Int.toNat_of_nonneg hu] using
        (Int.ofNat_lt.mpr (Nat.lt_succ_sqrt (a.h*S).toNat))
    exact hh.trans (by exact_mod_cast t.le)

/-- Keep the sum and the next signed power. -/
def approx (a : I) : ℕ → I × I
  | 0 => (Num.number 0,a)
  | n+1 =>
    let p := approx a n
    (p.1 + Num.divN p.2 (2*n+1), (Num.number 0 - p.2)*a*a)

noncomputable def terms (x : ℝ) (n : ℕ) : ℝ := x^(2*n+1) / ((2*n+1:ℕ):ℝ)

theorem approx_ok {a : I} {x : ℝ} (h : Fits a x) (n : ℕ) :
    Fits (approx a n).1 (∑ i ∈ range n, (-1)^i * terms x i) ∧
    Fits (approx a n).2 ((-1)^n * x^(2*n+1)) := by
  induction n with
  | zero => simpa [approx] using And.intro NumSound.zero h
  | succ n ih =>
    rw [approx,sum_range_succ]
    constructor
    · rw [terms,← mul_div_assoc]
      exact NumSound.add ih.1 (NumSound.divN ih.2 (by omega))
    · have hh := NumSound.mul (NumSound.mul (NumSound.sub NumSound.zero ih.2) h) h
      rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,pow_succ (-1:ℝ),pow_succ x (2*n+1+1),
          pow_succ x (2*n+1)]
      convert hh using 1
      ring

def enclosure (a : I) :=
  let p := approx a 24
  Num.span p.1 (p.1 + Num.divN p.2 49)

theorem angle_ok {a : I} {x : ℝ} (h : Fits a x) (hx : 0 ≤ x) (hu : x < 1) :
    Fits (enclosure a) (Real.arctan x) := by
  have ha : Antitone (terms x) := by
    intro m n hmn
    unfold terms
    apply div_le_div₀ (by positivity)
    · exact pow_le_pow_of_le_one hx hu.le (by omega)
    · positivity
    · gcongr
  have hs : Tendsto (fun n ↦ ∑ i ∈ range n, (-1)^i * terms x i) atTop (𝓝 (arctan x)) := by
    simpa only [terms,mul_div_assoc] using
      (Real.hasSum_arctan (show ‖x‖ < 1 by rwa [Real.norm_of_nonneg hx])).tendsto_sum_nat
  exact NumSound.span (approx_ok h (2*12)).1 (approx_ok h (2*12+1)).1
    (ha.alternating_series_le_tendsto hs 12) (ha.tendsto_le_alternating_series hs 12)

def corner (s w : I) := enclosure ((s*w)*inv1 (root (Num.one+s*s+w*w)))
noncomputable def angle (s w : ℝ) := arctan ((s*w)*(√(1+s*s+w*w))⁻¹)

theorem corner_ok {s w : I} {a b : ℝ} (hs : Fits s a) (hw : Fits w b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : b ≤ 1) : Fits (corner s w) (angle a b) := by
  have hr : 1 ≤ √(1+a*a+b*b) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a,sq_nonneg b])
  refine angle_ok (NumSound.mul (NumSound.mul hs hw) (inv_ok (root_ok
    (NumSound.add (NumSound.add NumSound.one (NumSound.mul hs hs)) (NumSound.mul hw hw))
    (by positivity)) hr)) (by positivity) ?_
  rw [← div_eq_mul_inv,div_lt_one (by positivity)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right ha hu) (Real.lt_sqrt_of_sq_lt (by nlinarith))

end Divergence.BoxAngle
