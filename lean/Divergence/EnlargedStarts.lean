import Divergence.Starts
import Divergence.EnlargedRegion

/-! One active unit suffices for the fit. All the other output
coordinates are free to take any strictly positive oriented value. -/
open Filter Set Topology
noncomputable section
namespace Divergence.EnlargedStarts
open Coordinates Tube EnlargedRegion EnlargedGeometry
variable {κ ι J : Type} [Fintype κ] [Fintype ι] [Fintype J] [Nonempty J]
    {X : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι} {β : EuclideanSpace ℝ κ}
    {y r : ι → ℝ} {ε : ℝ} {σ : ℝ → ℝ} {δ d : ℝ}

def point (u : EuclideanSpace ℝ κ) (w z : J → ℝ) :
    EuclideanSpace ℝ (κ ⊕ (J ⊕ J)) :=
  WithLp.toLp 2 (Sum.elim (fun i => u i) (Sum.elim w z))

theorem starts (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (he : ε^2 = 1) (hβ : β ≠ 0) (hr : ∀ i, r i = deriv σ 0 * X β i - y i)
    (hδ : 0 < δ) (hd : 0 < d) (k : J) (a : J → ℝ) (ha : ∀ j, 0 < a j) :
    ∃ p ∈ V (model J X β y r ε σ) d δ, ∀ j, j ≠ k → w j p = a j ∧ z j p = 0 := by
  classical
  let m := model J X β y r ε σ
  let T := ‖β‖ / (6/5)
  have hp : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hT : 0 < T := by unfold T; positivity
  let u₀ := T⁻¹ • β
  have hu₀ : ‖u₀‖ = 6/5 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hT)]
    unfold T
    field_simp
  have ha₀ : angle β u₀ = 0 := by
    unfold angle
    rw [hu₀,show ‖β‖ • u₀ = (6/5:ℝ) • β by
      unfold u₀ T; rw [smul_smul]; congr 1; field_simp,sub_self,norm_zero]
  let ψ := fun t => ε * σ (ε * t)
  let fit := fun i => deriv σ 0 * X β i
  obtain ⟨hψ,hzero,hder⟩ := Starts.oriented hσ h0 he
  have hψ' : deriv ψ 0 ≠ 0 := hder.trans_ne hb
  have fit0 (i) : deriv ψ 0 * T * X u₀ i = fit i := by
    unfold u₀ fit
    rw [map_smul,PiLp.smul_apply,smul_eq_mul,hder]
    field_simp
  have hlim := (Improvement.ray_limit hψ hzero hψ' one_ne_zero fit0 y).2.comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE _))
  have hin : Tendsto (fun W : ℝ => W⁻¹*T) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.mul_const T)
  have heps : 0 < δ/Real.sqrt (Fintype.card J) := by positivity
  obtain ⟨W,hW,hs,hq,hbnd⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((hin.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).and
    ((hin.eventually (gt_mem_nhds hd)).and
    (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ heps)))))).exists
  let A := fun j => if j = k then W else a j
  let B := fun j => if j = k then W⁻¹*T else 0
  let p := point u₀ A B
  have hu : m.u p = u₀ := rfl
  have hsz : size m p = (W⁻¹*T)^2 := by
    change ∑ j, B j ^ 2 = _
    rw [Finset.sum_eq_single k]
    · simp [B]
    · intro j _ hj; simp [B,hj]
    · simp
  have hi : Tube.balance m p = (6/5)^2 - (W⁻¹*T)^2 := by
    change ‖m.u p‖^2 - size m p = _
    rw [hu,hu₀,hsz]
  have hW0 := zero_lt_one.trans hW
  have hb0 : 0 < W⁻¹*T := by positivity
  refine ⟨p,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · change 1 < Tube.balance m p
    nlinarith
  · change Tube.balance m p < 2
    nlinarith [sq_nonneg (W⁻¹*T)]
  · change angle β (m.u p) < d*‖m.u p‖
    rw [hu,hu₀,ha₀]; positivity
  · rw [hsz]; nlinarith
  · intro j
    change |B j| < A j
    by_cases hj : j = k
    · simp only [A,B,if_pos hj,abs_of_pos hb0]; linarith
    · simpa [A,B,hj] using ha j
  · have hy' (i) : (∑ j, A j * (ε * σ (ε * B j * X u₀ i))) =
        W * (ε * σ (ε * (W⁻¹*T) * X u₀ i)) := by
      rw [Finset.sum_eq_single k]
      · simp [A,B]
      · intro j _ hj; simp [B,hj,h0]
      · simp
    change (∑ i, ((∑ j, A j * (ε * σ (ε * B j * X u₀ i))) - y i)^2)/2 -
      (∑ i, r i^2)/2 < _
    simp_rw [hy',hr]
    apply sub_lt_iff_lt_add'.mpr
    simpa only [Function.comp_apply,one_div,inv_inv,div_one,one_mul,ψ,fit,mul_assoc] using hbnd
  · intro j hj
    change A j = a j ∧ B j = 0
    simp [A,B,hj]

end Divergence.EnlargedStarts
