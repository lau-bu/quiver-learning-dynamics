import Divergence.Coordinates
import Divergence.Improvement

/-! Construct strictly interior starts with equal unit weights in
the oriented variables. This construction works for every width. -/

open Set Filter Topology
noncomputable section
namespace Divergence.Starts
open Coordinates Tube
variable {κ ι J : Type} [Fintype κ] [Fintype ι] [Fintype J] [Nonempty J]
    {X : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι} {β : EuclideanSpace ℝ κ}
    {y r : ι → ℝ} {ε : ℝ} {σ : ℝ → ℝ} {c K d : ℝ}

private def seed (J : Type) (β : EuclideanSpace ℝ κ) (a v : ℝ) :
    EuclideanSpace ℝ (κ ⊕ (J ⊕ J)) :=
  WithLp.toLp 2 (Sum.elim (fun i => β i) (Sum.elim (fun _ => a) (fun _ => v)))

/-- The sign change turns σ into a new activation with the same slope at zero. -/
theorem oriented (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (he : ε^2 = 1) :
    let ψ := fun t => ε * σ (ε * t)
    ContDiff ℝ 2 ψ ∧ ψ 0 = 0 ∧ deriv ψ 0 = deriv σ 0 := by
  refine ⟨by fun_prop,by simp [h0],?_⟩
  have hd := (((hσ.differentiable (by decide) (ε * 0)).hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℝ)).const_mul ε)).const_mul ε).deriv
  simp only [Function.comp_def,mul_one,mul_zero] at hd
  exact hd.trans (by linarith [congrArg (fun y => deriv σ 0 * y) he])

/-- Every loss tolerance admits strictly interior starts. -/
theorem interior_starts
    (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (he : ε^2 = 1) (hr : ∀ i, r i = deriv σ 0 * X β i - y i)
    {D : J → EuclideanSpace ℝ (κ ⊕ (J ⊕ J)) → ℝ}
    (e : Estimates (model J X β y r ε σ) d c K D) (δ : ℝ) (hδ : 0 < δ) :
    (interior (admissible (model J X β y r ε σ) d δ)).Nonempty := by
  let m := model J X β y r ε σ
  let n := (Fintype.card J : ℝ)
  let ψ := fun t => ε * σ (ε * t)
  let fit := fun i => deriv σ 0 * X β i
  have hm : 0 < n := by unfold n; positivity
  have hd := e.width.1
  obtain ⟨hψ,hzero,hder⟩ := oriented hσ h0 he
  have hψ' : deriv ψ 0 ≠ 0 := hder.trans_ne hb
  have fit0 (i) : deriv ψ 0 * 1 * X β i = fit i := by rw [mul_one,hder]
  have hinit := Improvement.interior hψ hzero hψ' hm fit0 y (‖β‖^2) hδ hd
  have hlim := (Improvement.ray_limit hψ hzero hψ' hm.ne' fit0 y).1.comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE _))
  have hres : Tendsto (fun a => m.R (seed J β a (1 / (n * a)))) atTop (𝓝 r) := by
    have rr : fit - y = r := funext fun i => (hr i).symm
    rw [← rr]
    refine (hlim.sub_const y).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    ext i
    change n * (1 / a⁻¹ * ψ (a⁻¹ * 1 / n * X β i)) - y i =
      (∑ _j : J, a * (ε * σ (ε * (1 / (n * a)) * X β i))) - y i
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div,inv_inv,mul_one,
      show a⁻¹ / n = 1 / (n * a) by field_simp]
    simp only [ψ, mul_assoc]
    rfl
  obtain ⟨a,⟨ha,hz,hw,hI,hL⟩,hR⟩ :=
    (hinit.and (hres.eventually (Metric.ball_mem_nhds r hd))).exists
  let v := 1 / (n*a)
  let p := seed J β a v
  have hct : Continuous (Tube.balance m) := by
    have hu : Continuous m.u := e.cu
    have hz : ∀ j, Continuous (m.z j) := e.cz
    unfold Tube.balance
    fun_prop
  have hcd (j) : Continuous (unit m j) := by
    have hz : Continuous (m.z j) := e.cz j
    have hw : Continuous (m.w j) := e.cw j
    unfold unit
    fun_prop
  refine ⟨p,Barrier.inside e.loss.continuous hct hcd
    (Tube.strict e p ?_ ?_ (by rw [← dist_eq_norm]; exact hR) (fun _ => ⟨hz,ha⟩))
    ?_ ?_ ?_⟩
  · change ‖β - β‖ < d
    simpa using hd
  · change |(∑ _ : J, a * v) - 1| < d
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change |n * (a * (1 / (n * a))) - 1| < d
    rw [← mul_assoc, mul_one_div_cancel (by positivity : n*a ≠ 0), sub_self, abs_zero]
    exact hd
  · change (∑ i, ((∑ _ : J, a * (ε * σ (ε * v * X β i))) - y i)^2) / 2 -
      (∑ i, r i ^ 2) / 2 < δ
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hr]
    apply sub_lt_iff_lt_add'.mpr
    simpa only [n,v,ψ,fit,mul_assoc] using hL
  · change |(‖β‖^2 - ∑ _ : J, v^2) - ‖β‖^2| < δ
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact hI
  · intro j
    change 1/2 < (a^2 - v^2) / 2
    unfold v
    linarith

end Divergence.Starts
