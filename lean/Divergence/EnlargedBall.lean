import Divergence.EnlargedRectangle
import Divergence.EnlargedError

/-! A tube of conditional affine balls contained in the enlarged region.
Radius a/√m suffices for the exponential and logarithmic rates. -/
open Set
noncomputable section
namespace Divergence.EnlargedBall
open EnlargedRectangle EnlargedGeometry EnlargedStarts EnlargedRegion Coordinates
variable {κ ι : Type} [Fintype κ] [Fintype ι]

local notation "U" => EuclideanSpace ℝ κ

theorem affine {β u : U} {T d a s : ℝ}
    (hb : 0 < ‖β‖) (ha : 0 < a) (_hs : 0 < s) (hs1 : s ≤ 1) (ha1 : a ≤ 1/20)
    (had : 2*‖β‖*a < d)
    (hT : 3*‖β‖/4 ≤ T) (hT' : T ≤ 21*‖β‖/25)
    (hu : ‖u - T⁻¹ • β‖ < a*s) :
    11/10 < ‖u‖ ∧ ‖u‖ < 7/5 ∧ angle β u < d*‖u‖ ∧
    ‖T • u - β‖ ≤ ‖β‖*a*s := by
  have ht : 0 < T := by linarith
  have heq : ‖T⁻¹ • β‖ = ‖β‖/T := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),div_eq_inv_mul]
  have hlo : 25/21 ≤ ‖T⁻¹ • β‖ := by rw [heq,le_div_iff₀ ht]; linarith
  have hhi : ‖T⁻¹ • β‖ ≤ 4/3 := by rw [heq,div_le_iff₀ ht]; linarith
  have hdist := abs_norm_sub_norm_le u (T⁻¹ • β)
  have hbnd := abs_lt.mp (hdist.trans_lt (hu.trans_le ((mul_le_of_le_one_right ha.le hs1).trans ha1)))
  have hprod : ‖T • u - β‖ ≤ ‖β‖*a*s := by
    rw [show T • u - β = T • (u - T⁻¹ • β) by rw [smul_sub,smul_inv_smul₀ ht.ne'],
      norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_assoc ‖β‖]
    exact mul_le_mul (by linarith) hu.le (norm_nonneg _) hb.le
  refine ⟨by linarith,by linarith,?_,hprod⟩
  have e := norm_add_le (‖β‖ • (u - T⁻¹ • β)) ((‖T⁻¹ • β‖ - ‖u‖) • β)
  rw [show ‖β‖ • (u - T⁻¹ • β) + (‖T⁻¹ • β‖ - ‖u‖) • β =
      ‖β‖ • u - ‖u‖ • β by
        rw [smul_sub,smul_smul,heq,div_eq_mul_inv,sub_smul]; abel,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hb.le,abs_sub_comm] at e
  have hdist' := hu.trans_le (mul_le_of_le_one_right ha.le hs1)
  have hdpos : 0 < d := (by positivity : 0 < 2*‖β‖*a).trans had
  exact e.trans_lt (by
    nlinarith only [mul_le_mul_of_nonneg_right hdist hb.le, mul_lt_mul_of_pos_left hdist' hb,
      had,le_mul_of_one_le_right hdpos.le (by linarith : 1 ≤ ‖u‖)])

def strength {J : Type} [Fintype J] (w z : J → ℝ) :=
  ∑ j, (scale J*w j) * (scale J*z j)

theorem inclusion (X : U →L[ℝ] EuclideanSpace ℝ ι) (β : U) (y r : ι → ℝ)
    {σ : ℝ → ℝ} {ε d δ : ℝ} (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    (he : ε ^ 2 = 1) (hr : ∀ i, r i = deriv σ 0 * X β i - y i)
    (hβ : β ≠ 0) (hd : 0 < d) (hδ : 0 < δ) :
    ∃ a > 0, ∀ {J : Type} [Fintype J] [Nonempty J] (w z : J → ℝ),
      box ‖β‖ a w z →
      ‖(strength w z)⁻¹ • β‖ ≤ 2 ∧
      ∀ u : U, ‖u - (strength w z)⁻¹ • β‖ < a * scale J →
      point u (fun j => scale J*w j) (fun j => scale J*z j) ∈ V (model J X β y r ε σ) d δ := by
  obtain ⟨K,hK,he'⟩ := EnlargedError.upper X β y r hσ h0 he hr
  have hb := norm_pos_iff.mpr hβ
  let b := min (1/20) (min ‖β‖ (min (d/2) (min (d/(2*‖β‖))
    (min (1/(3*‖β‖)) (δ/(K*(3*‖β‖)))))))
  have hb' : 0 < b := by unfold b; positivity
  obtain ⟨a,ha,hle⟩ := exists_between hb'
  unfold b at hle
  simp only [lt_min_iff] at hle
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hle
  have ha1 : 2*‖β‖*a < d := (lt_div_iff₀' (by positivity)).mp h4
  have ha2 : 3*‖β‖*a < 1 := (lt_div_iff₀' (by positivity)).mp h5
  have ha3 : K*(3*‖β‖)*a < δ := (lt_div_iff₀' (by positivity)).mp h6
  refine ⟨a,ha,?_⟩
  intro J _ _ w z hbox
  let A := fun j => scale J * w j
  let B := fun j => scale J * z j
  let T := strength w z
  obtain ⟨hs,hs1,_⟩ := sizes J
  obtain ⟨hT,hT',hwz,hsize,hq⟩ := bounds hb ha h1.le h2.le hbox
  change 3*‖β‖/4 ≤ T at hT
  change T ≤ 21*‖β‖/25 at hT'
  have ht : 0 < T := by linarith
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),← div_eq_inv_mul,
      div_le_iff₀ ht]
    linarith
  intro u hu
  obtain ⟨hlo,hhi,hcap,hprod⟩ := affine hb ha hs hs1 h1.le ha1 hT hT' hu
  have htot : (∑ j, A j * (B j)^2) + ‖T • u - β‖ ≤ 3*‖β‖*a*scale J := by
    change (∑ j, A j * (B j)^2) ≤ 2*‖β‖*a*scale J at hq
    linarith only [hprod,hq]
  change (∑ j, B j^2) ≤ 4*a^2 at hsize
  refine ⟨?_,?_,hcap,?_,fun j => (hwz j).1,?_⟩
  · change 1 < ‖u‖^2 - ∑ j, B j^2
    nlinarith
  · change ‖u‖^2 - (∑ j, B j^2) < 2
    have hn : 0 ≤ ∑ j, B j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · change (∑ j, B j^2) < d^2
    nlinarith
  · have hn := he' u A B (by linarith) (fun j => (hwz j).2)
      (htot.trans ((mul_le_of_le_one_right (by positivity) hs1).trans ha2.le))
    apply lt_of_le_of_lt (hn.trans (mul_le_mul_of_nonneg_left htot hK.le))
    rw [div_eq_mul_inv]
    change K * (3*‖β‖*a*scale J) < δ*scale J
    linarith only [mul_lt_mul_of_pos_right ha3 hs]

end Divergence.EnlargedBall
