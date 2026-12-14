import Divergence.Flow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds

/-! Forward invariance of a closed tube for a gradient flow. The
strict inequalities for the auxiliary constraints are pointwise. The
monotonicity of the unit balances is only needed near the closed set. -/

open Filter Topology Set
noncomputable section
namespace Divergence.Barrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {J : Type*} {L I : E → ℝ} {D : J → E → ℝ} {U : Set E} {a b δ : ℝ}

/-- U is a closed tube, I is the conserved difference of squared norms,
and D is the list of half-differences of squared unit weights. -/
def region (U : Set E) (L I : E → ℝ) (D : J → E → ℝ) (a b δ : ℝ) : Set E :=
  {x | x ∈ U ∧ L x - b ≤ δ ∧ |I x - a| ≤ δ ∧ ∀ j, 1 / 2 ≤ D j x}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem closed (hU : IsClosed U) (hL : Continuous L) (hI : Continuous I)
    (hD : ∀ j, Continuous (D j)) : IsClosed (region U L I D a b δ) := by
  refine hU.inter ((isClosed_le (hL.sub continuous_const) continuous_const).inter
    ((isClosed_le (hI.sub continuous_const).abs continuous_const).inter ?_))
  change IsClosed {x | ∀ j, 1 / 2 ≤ D j x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le continuous_const (hD j)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem inside [Finite J] (hL : Continuous L) (hI : Continuous I)
    (hD : ∀ j, Continuous (D j)) {x : E} (hu : x ∈ interior U)
    (hl : L x - b < δ) (hi : |I x - a| < δ) (hd : ∀ j, 1 / 2 < D j x) :
    x ∈ interior (region U L I D a b δ) := by
  rw [mem_interior_iff_mem_nhds] at hu ⊢
  have h : ∀ᶠ y in 𝓝 x, ∀ j, 1 / 2 < D j y :=
    eventually_all.mpr fun j => (hD j).continuousAt.eventually (lt_mem_nhds (hd j))
  filter_upwards [hu,(hL.sub continuous_const).continuousAt.eventually (gt_mem_nhds hl),
    ((hI.sub continuous_const).abs).continuousAt.eventually (gt_mem_nhds hi),h]
    with y hy hl' hi' hd'
  exact ⟨hy,le_of_lt hl',le_of_lt hi',fun j => (hd' j).le⟩

/-- A directional derivative along the negative gradient at a state. -/
def along (L f : E → ℝ) (x : E) (d : ℝ) : Prop :=
  ∀ (θ : ℝ → E) (t : ℝ), θ t = x → HasDerivAt θ (-gradient L x) t →
    HasDerivAt (fun s => f (θ s)) d t

/-- The balance derivatives are nonnegative on a neighborhood of each
admissible state. We do not assume that a solution stays there. -/
theorem invariant (hU : IsClosed U) (hL : Differentiable ℝ L)
    (hI : Continuous I) (hD : ∀ j, Continuous (D j))
    (flat : ∀ x, along L I x 0)
    (localStep : ∀ x ∈ region U L I D a b δ,
      ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ j, ∃ d, 0 ≤ d ∧ along L (D j) y d) :
    Flow.ForwardInvariant (region U L I D a b δ) (fun x => -gradient L x) := by
  intro θ T hT h0 sol
  have hc : ContinuousOn θ (Icc 0 T) :=
    fun r hr => (sol r hr).continuousAt.continuousWithinAt
  have cls : IsClosed (θ ⁻¹' region U L I D a b δ ∩ Icc 0 T) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc (closed hU hL.continuous hI hD)
  refine cls.Icc_subset_of_forall_exists_gt h0 ?_ (right_mem_Icc.mpr hT)
  intro t ht y hy
  have htT := ht.2.2
  have ht0 := ht.2.1
  have ht' := sol t ⟨ht0,htT.le⟩
  have hh := ht'.continuousAt.eventually (localStep _ ht.1)
  obtain ⟨s, hts, hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hh.and ((gt_mem_nhds htT : ∀ᶠ r in 𝓝 t, r < T).and (gt_mem_nhds hy))))
  have sub : Icc t s ⊆ Icc 0 T := fun r hr => ⟨ht0.trans hr.1,(hs hr).2.1.le⟩
  have compare (f : E → ℝ) (df : ∀ r ∈ Icc t s,
      ∃ v, 0 ≤ v ∧ HasDerivAt (fun p => f (θ p)) v r) : f (θ t) ≤ f (θ s) := by
    obtain ⟨r,hr,eq⟩ := exists_hasDerivAt_eq_slope (fun p => f (θ p))
      (fun p => deriv (fun u => f (θ u)) p) hts
      (fun p hp => (df p hp).choose_spec.2.continuousAt.continuousWithinAt)
      (fun p hp => (df p (Ioo_subset_Icc_self hp)).choose_spec.2.differentiableAt.hasDerivAt)
    obtain ⟨v,hv,dv⟩ := df r (Ioo_subset_Icc_self hr)
    have hd := dv.deriv
    rw [hd] at eq
    have hnon : 0 ≤ (f (θ s) - f (θ t)) / (s - t) := eq ▸ hv
    simpa using (le_div_iff₀ (sub_pos.mpr hts)).mp hnon
  have down := compare (fun x => -L x) (fun r hr => ⟨_,neg_nonneg.mpr (neg_nonpos.mpr
    (sq_nonneg _)),(Flow.energy_derivative (hL _).hasGradientAt (sol r (sub hr))).neg⟩)
  have di (r) (hr : r ∈ Icc t s) := flat _ θ r rfl (sol r (sub hr))
  have same : I (θ t) = I (θ s) := le_antisymm
    (compare I fun r hr => ⟨0,le_rfl,di r hr⟩)
    (neg_le_neg_iff.mp (compare (fun x => -I x) fun r hr =>
      ⟨-0, by simp, (di r hr).neg⟩))
  have hstop := hs (right_mem_Icc.mpr hts.le)
  obtain ⟨_,hl,hi,hd⟩ := (show θ t ∈ region U L I D a b δ from ht.1)
  refine ⟨s,⟨hstop.1.1, by linarith,by rw [← same]; exact hi,?_⟩,
    hts,hstop.2.2.le⟩
  intro j
  apply (hd j).trans
  apply compare
  intro r hr
  obtain ⟨d,hd,hdr⟩ := (hs hr).1.2 j
  exact ⟨d,hd,hdr θ r rfl (sol r (sub hr))⟩

end Divergence.Barrier
