import Divergence.OutputsFlow
import Divergence.OutputsGeneric

/-! Geometric estimates for a scalar feature h with a rank-one output
A(h,w). The equation for inner products of A is the defining identity
of the Frobenius product of two rank-one matrices. -/
open Filter Set Topology Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.OutputsFit
variable {M H W : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact matrix-output norm identity. -/
theorem norm_outer {A : H →L[ℝ] W →L[ℝ] M}
    (hip : ∀ u w v z, ⟪A u w,A v z⟫ = ⟪u,v⟫ * ⟪w,z⟫) (h : H) (w : W) :
    ‖A h w‖ = ‖h‖ * ‖w‖ := by
  have hi := hip h w h w
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    ← mul_pow] at hi
  nlinarith [norm_nonneg (A h w),mul_nonneg (norm_nonneg h) (norm_nonneg w)]

set_option maxHeartbeats 600000 in
/-- Apply separation to the attainable products and then to the full flow. -/
theorem apply_fit [ProperSpace E] [ProperSpace M] [Nonempty E]
    (h : E → H) (w : E → W) (A : H →L[ℝ] W →L[ℝ] M)
    (hip : ∀ u w v z, ⟪A u w,A v z⟫ = ⟪u,v⟫ * ⟪w,z⟫)
    (Y : M) (y : H) (L D : E → ℝ)
    (hf : ∀ x, L x = (‖h x - y‖^2 + ‖A (h x) (w x) - Y‖^2)/2)
    (smooth : ContDiff ℝ 2 L) (cont : Continuous h)
    (norm : ∀ x, ‖w x‖ ≤ ‖x‖ ∧ D x ≤ ‖w x‖^2)
    (rescale : ∀ x, ∀ t : ℝ, t ≠ 0 → ∃ u, h u = t • h x ∧ w u = t⁻¹ • w x)
    (drift : ∀ x, Barrier.along L D x (‖h x‖ ^ 2 - ⟪y,h x⟫))
    (good : OutputsGeneric.Good (closure (range fun x => A (h x) (w x))) A Y y) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ ∀ a ∈ V,
      ∃ θ : ℝ → E, θ 0 = a ∧ (∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t) ∧
        Tendsto (fun t => ‖w (θ t)‖) atTop atTop ∧ Tendsto (fun t => h (θ t)) atTop (𝓝 0) ∧
        ∃ l, Tendsto (fun t => L (θ t)) atTop (𝓝 l) ∧ ∃ x, L x < l := by
  let F := fun x => A (h x) (w x)
  let K := closure (range F)
  let d := infDist Y K
  let m := (d^2 + ‖y‖^2)/2
  let g := fun x => (dist Y (F x) ^ 2 - d ^ 2)/2
  let p := fun x => ⟪y,h x⟫
  have hd : 0 ≤ d := infDist_nonneg
  have hp : Continuous p := continuous_const.inner cont
  have low (x) : 0 ≤ g x := by
    have le : d ≤ dist Y (F x) := infDist_le_dist_of_mem (subset_closure (mem_range_self x))
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hd le 2)) (by norm_num)
  obtain ⟨v,b,hb,δ,hδ,sep⟩ := good
  let b' := b / (‖v‖+1)
  let C := d + δ + ‖Y‖
  have hb' : 0 < b' := by unfold b'; positivity
  have hd' : 0 < δ^2/2 := by positivity
  have id (x) : L x = m + g x + ‖h x‖^2 / 2 - p x := by
    unfold g m p F
    rw [hf,norm_sub_sq_real,real_inner_comm,dist_comm,dist_eq_norm]
    ring
  have near (x) (hx : g x ≤ δ^2/2) :
      b' < |‖w x‖ * p x| ∧ |‖w x‖ * ‖h x‖| ≤ C := by
    have small : dist Y (F x) ≤ d + δ := by
      unfold g at hx
      nlinarith [dist_nonneg (x := Y) (y := F x)]
    have he : b < |⟪F x,A y v⟫| := sep _ (subset_closure (mem_range_self x)) small
    unfold F at he
    rw [hip,real_inner_comm,abs_mul] at he
    constructor
    · apply (div_lt_iff₀ (by positivity : 0 < ‖v‖+1)).mpr
      refine he.trans_le ?_
      unfold p
      rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
      calc
        _ ≤ |⟪y,h x⟫| * (‖w x‖*‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ ≤ _ := by linarith [mul_nonneg (norm_nonneg (w x)) (abs_nonneg ⟪y,h x⟫)]
    · rw [abs_of_nonneg (by positivity : 0 ≤ ‖w x‖ * ‖h x‖),mul_comm,
        ← norm_outer hip, ← show F x = A (h x) (w x) from rfl]
      rw [dist_comm,dist_eq_norm] at small
      exact (norm_le_norm_sub_add (F x) Y).trans (by unfold C; linarith)
  have approx (e : ℝ) (he : 0 < e) : ∃ x, g x < e := by
    obtain ⟨Z,hZ,hz⟩ := isClosed_closure.exists_infDist_eq_dist
      (range_nonempty F).closure Y
    have hf : Continuous (fun Q => (dist Y Q ^ 2 - d ^ 2) / 2) := by fun_prop
    have hl : (dist Y Z ^ 2 - d ^ 2) / 2 < e := by rw [← hz]; unfold d K; simpa using he
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := ((mem_closure_iff_frequently.mp hZ).and_eventually
      (hf.continuousAt.eventually (gt_mem_nhds hl))).exists
    exact ⟨x,hx⟩
  have scale (x : E) (nz : ‖w x‖ * p x ≠ 0) (s : ℝ) (hs : s ≠ 0) :
      ∃ u, g u = g x ∧ ‖h u‖ ^ 2 = (s * (‖w x‖ * ‖h x‖))^2 ∧ p u = s * |‖w x‖ * p x| := by
    have hw := left_ne_zero_of_mul nz
    have make (t : ℝ) (ht : t ≠ 0) :
        ∃ u, g u = g x ∧ ‖h u‖ ^ 2 = (t * ‖h x‖)^2 ∧ p u = t * p x := by
      obtain ⟨u,hu,hw'⟩ := rescale x t ht
      refine ⟨u,?_,?_,?_⟩
      · unfold g F
        rw [hu,hw',map_smul,map_smul A,smul_apply,inv_smul_smul₀ ht]
      · rw [hu,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
      · rw [show p u = ⟪y,h u⟫ from rfl,hu,real_inner_smul_right]
    rcases lt_or_gt_of_ne nz with hn|hn
    · obtain ⟨u,a,b,c⟩ := make (-(s*‖w x‖)) (neg_ne_zero.mpr (mul_ne_zero hs hw))
      exact ⟨u,a,by rw [b]; ring,by rw [c,abs_of_neg hn]; ring⟩
    · obtain ⟨u,a,b,c⟩ := make (s*‖w x‖) (mul_ne_zero hs hw)
      exact ⟨u,a,by rw [b]; ring,by rw [c,abs_of_pos hn]; ring⟩
  obtain ⟨start,v,hv⟩ := OutputsFlow.scales L p g (fun x => ‖h x‖) (fun x => ‖w x‖)
    m C b' _ hb' hd' id near approx scale
  obtain ⟨V,hV,ne,all⟩ := OutputsFlow.dynamics L p g (fun x => ‖h x‖) (fun x => ‖w x‖)
    D m C b' _ hb' hd' smooth hp id low (by unfold m; positivity)
    (fun x => ⟨norm_nonneg _,norm x⟩) near drift start
  refine ⟨V,hV,ne,?_⟩
  intro a ha
  obtain ⟨θ,hθ,sol,div,lim,l,hl,hlim⟩ := all a ha
  exact ⟨θ,hθ,sol,div,tendsto_zero_iff_norm_tendsto_zero.mpr lim,l,hlim,v,hv.trans_le hl⟩

end Divergence.OutputsFit
