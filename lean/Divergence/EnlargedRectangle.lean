import Divergence.EnlargedStarts

/-! A rectangular event for the scaled pairs. The affine coefficients
will be drawn separately, from balls whose centers depend on these pairs. -/
open Set
noncomputable section
namespace Divergence.EnlargedRectangle
variable {J : Type} [Fintype J] [Nonempty J]

def scale (J : Type) [Fintype J] := (Real.sqrt (Fintype.card J))⁻¹

theorem sizes (J : Type) [Fintype J] [Nonempty J] :
    0 < scale J ∧ scale J ≤ 1 ∧ (Fintype.card J : ℝ) * scale J ^ 2 = 1 := by
  have hn : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have hs : 1 ≤ Real.sqrt (Fintype.card J) := by simpa using Real.sqrt_le_sqrt hn
  unfold scale
  refine ⟨by positivity,inv_le_one_of_one_le₀ hs,?_⟩
  rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

def box (b a : ℝ) (w z : J → ℝ) : Prop :=
  ∀ j, w j ∈ Ioo (3*b/4/a) (4*b/5/a) ∧ z j ∈ Ioo a (21*a/20)

theorem bounds {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (ha1 : a ≤ 1/20)
    (hab : a ≤ b) {w z : J → ℝ} (h : box b a w z) :
    let u := fun j => scale J * w j
    let v := fun j => scale J * z j
    let T := ∑ j, u j * v j
    3*b/4 ≤ T ∧ T ≤ 21*b/25 ∧ (∀ j, |v j| < u j ∧ |v j| ≤ 2 ∧ 0 ≤ u j) ∧
    (∑ j, v j ^ 2) ≤ 4*a^2 ∧ (∑ j, u j * v j ^ 2) ≤ 2*b*a*scale J := by
  intro u v T
  obtain ⟨hs,hs1,he⟩ := sizes J
  have hz (j) : 0 < z j ∧ z j ≤ 2*a :=
    ⟨ha.trans (h j).2.1,by linarith [(h j).2.2]⟩
  have hw (j) : 3/4 < w j := by
    apply lt_of_le_of_lt _ (h j).1.1
    rw [le_div_iff₀ ha]
    linarith
  have hprod (j) : 3*b/4 ≤ w j * z j ∧ w j * z j ≤ 21*b/25 := by
    have hp : 0 < w j := by linarith [hw j]
    constructor
    · exact ((div_lt_iff₀ ha).mp (h j).1.1).le.trans (mul_le_mul_of_nonneg_left (h j).2.1.le hp.le)
    · have hh := mul_le_mul_of_nonneg_left (h j).2.2.le hp.le
      nlinarith only [hh,(lt_div_iff₀ ha).mp (h j).1.2]
  have hconst (x : ℝ) : (∑ _ : J, scale J ^ 2 * x) = x := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,he,one_mul]
  have huv (j) : u j * v j = scale J ^ 2 * (w j * z j) := by unfold u v; ring
  have hT : 3*b/4 ≤ T ∧ T ≤ 21*b/25 := by
    unfold T
    simp_rw [huv]
    constructor
    · exact (hconst _).ge.trans (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hprod j).1 (sq_nonneg _))
    · exact (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hprod j).2 (sq_nonneg (scale J))).trans (hconst _).le
  have hp (j) : 0 ≤ v j := mul_nonneg hs.le (hz j).1.le
  have hu (j) : 0 ≤ u j := mul_nonneg hs.le (by linarith [hw j])
  refine ⟨hT.1,hT.2,?_,?_,?_⟩
  · intro j
    rw [abs_of_nonneg (hp j)]
    exact ⟨mul_lt_mul_of_pos_left (by linarith [(hz j).2,hw j]) hs,
      (mul_le_of_le_one_left (hz j).1.le hs1).trans (by linarith [(hz j).2]),hu j⟩
  · apply le_trans _ (hconst (4*a^2)).le
    apply Finset.sum_le_sum
    intro j _
    unfold v
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(hz j).1,(hz j).2]) (sq_nonneg _)
  · calc
      _ ≤ ∑ j, u j*v j * (scale J * (2*a)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [sq,← mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz j).2 hs.le)
          (mul_nonneg (hu j) (hp j))
      _ = T * (scale J * (2*a)) := (Finset.sum_mul _ _ _).symm
      _ ≤ b * (scale J * (2*a)) := mul_le_mul_of_nonneg_right (by linarith [hT.2]) (by positivity)
      _ = _ := by ring

end Divergence.EnlargedRectangle
