import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! Conditional on the first projected coordinates and the normalization,
the face objective is affine in its remaining coefficients. We formalize
the almost everywhere statement simultaneously over every maximizer. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Divergence.ProjectionEnvelope
variable {D E : Type} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : D → ℝ} {L : D → E →L[ℝ] ℝ}

def score (b : D → ℝ) (L : D → E →L[ℝ] ℝ) (z : E) (s : D) := b s + L s z

def best (b : D → ℝ) (L : D → E →L[ℝ] ℝ) (z : E) :=
  sSup (Set.range (score b L z))

theorem maximum (hb : Continuous b) (hL : Continuous L) (z : E) :
    (∃ s, score b L z s = best b L z) ∧ ∀ s, score b L z s ≤ best b L z := by
  have hc : Continuous (score b L z) := hb.add (hL.clm_apply continuous_const)
  obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hmax : IsGreatest (Set.range (score b L z)) (score b L z s) :=
    ⟨Set.mem_range_self _,by rintro _ ⟨t,rfl⟩; exact hs (Set.mem_univ t)⟩
  rw [best,hmax.csSup_eq]
  exact ⟨⟨s,rfl⟩,fun t => hs (Set.mem_univ t)⟩

/-- The supremum of this compact family of affine functions is Lipschitz. -/
theorem lipschitz (hb : Continuous b) (hL : Continuous L) :
    ∃ C, LipschitzWith C (best b L) := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
  have hs (x y : E) : best b L x - best b L y ≤ (K.toNNReal : ℝ) * dist x y := by
    obtain ⟨s,h⟩ := (maximum hb hL x).1
    rw [←h]
    apply (sub_le_sub_left ((maximum hb hL y).2 s) (score b L x s)).trans
    rw [score,score,add_sub_add_left_eq_sub, ← map_sub, dist_eq_norm]
    exact (le_abs_self _).trans (((L s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hK s (Set.mem_univ _)).trans (Real.le_coe_toNNReal _))
        (norm_nonneg _)))
  refine ⟨K.toNNReal,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨hs x y,by rw [dist_comm x y]; exact hs y x⟩

/-- Every maximizer has the same active linear form at a point where
the envelope is differentiable. -/
theorem touching (hb : Continuous b) (hL : Continuous L) {z : E}
    (hd : DifferentiableAt ℝ (best b L) z)
    {s : D} (hs : score b L z s = best b L z) :
    fderiv ℝ (best b L) z = L s := by
  have h : IsLocalMin (fun x => best b L x - score b L x s) z := by
    apply Eventually.of_forall
    intro x
    change best b L z - score b L z s ≤ best b L x - score b L x s
    rw [hs,sub_self]
    exact sub_nonneg.mpr ((maximum hb hL x).2 s)
  have hf : HasFDerivAt (fun x => score b L x s) (L s) z :=
    (L s).hasFDerivAt.const_add (b s)
  exact sub_eq_zero.mp (h.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub hf))

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem common (hb : Continuous b) (hL : Continuous L) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ z ∂μ, ∀ s t, score b L z s = best b L z → score b L z t = best b L z → L s = L t := by
  obtain ⟨_,hl⟩ := lipschitz hb hL
  filter_upwards [hl.ae_differentiableAt (μ := μ)] with z hz
  exact fun s t hs ht => (touching hb hL hz hs).symm.trans (touching hb hL hz ht)

end Divergence.ProjectionEnvelope
