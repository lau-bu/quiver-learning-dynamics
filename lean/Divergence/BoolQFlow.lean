import Divergence.BoolQEuclidean
import Divergence.BoolQClosureEnd

/-! BoolQ corollary, Euclidean part. The profile assumptions are the
moment and interval bounds on the dataset. The original loss is a
smooth, bounded-below mean squared error on the three weights.
K records the normalized root and three moments of the child output.
Its value prior to entry into T has no effect on any limit. -/

open Set Filter Topology
noncomputable section
namespace Divergence.BoolQFlow
open BoolQ BoolQGradient BoolQField BoolQClosure BoolQClosureEnd BoolQEuclidean

def pivot (x : E) := (Real.sqrt (den (x 0) (x 1) (x 2)))⁻¹

theorem unit (x : E) : 0 < pivot x ∧ (pivot x)^2 * den (x 0) (x 1) (x 2) = 1 := by
  have h : 0 < den (x 0) (x 1) (x 2) := by unfold den; positivity
  unfold pivot
  exact ⟨by positivity,by rw [inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']⟩

variable (q : Profile) (lo : ∀ z ≥ 0.70, 0.55*(1+z^2) ≤ q.M z)
def normalized (q : Profile) (lo : ∀ z ≥ 0.70, 0.55*(1+z^2) ≤ q.M z) (x : E) : K := by
  classical
  exact if h : tail (x 0) (x 1) (x 2) then ofTail q lo h (unit x).1 (unit x).2 else defaultPoint

theorem divergence (C : ℝ) (hm : ∀ t, HasDerivAt q.M (2*q.P t) t) (bounds : intervals q)
    (smooth : ContDiff ℝ 2 (loss q C)) (hb : BddBelow (range (loss q C)))
    {θ : ℝ → E}
    (flow : ∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (loss q C) (θ t)) t)
    (init : box (θ 0 0) (θ 0 1) (θ 0 2) ∨ tail (θ 0 0) (θ 0 1) (θ 0 2)) :
    (∀ t ≥ 0, box (θ t 0) (θ t 1) (θ t 2) ∨ tail (θ t 0) (θ t 1) (θ t 2)) ∧
    (∃ s ≥ (0:ℝ), ∀ t ≥ s, tail (θ t 0) (θ t 1) (θ t 2)) ∧
    Tendsto (fun t => -θ t 2) atTop atBot ∧
    Tendsto (fun t => pivot (θ t)) atTop (𝓝 0) ∧
    ∀ x, MapClusterPt x atTop (normalized q lo ∘ θ) → D q x ≤ -0.095 := by
  have h := coordinates smooth flow
  let P := normalized q lo ∘ θ
  have lifts (t : ℝ) (ht : 0 ≤ t) (reg : tail (θ t 0) (θ t 1) (θ t 2)) :
      0 < d (P t) ∧ d (P t)^2*(1+(θ t 1)^2*(1+(θ t 0)^2)+(θ t 2)^2) = 1 ∧
      β (P t) = d (P t)*θ t 2 ∧ HasDerivAt (fun v => θ v 2) (d (P t)*B q (P t)) t ∧
      HasDerivAt (fun v => (θ v 1)^2+(θ v 2)^2) (-2*d (P t)*D q (P t)) t := by
    have e := unit (θ t)
    have v := BoolQRoot.velocities q C h ht e.2
    simp only [P,Function.comp_apply,normalized,dif_pos reg]
    exact ⟨e.1,e.2,rfl,v.2,v.1⟩
  obtain ⟨i,e,hw,hd,n⟩ := BoolQEnd.divergence (BoolQLoss.certificate q C hm bounds h)
    init P d β (D q) (B q) cd cβ (cD q) (cB q) (BoolQClosureEnd.signs q)
    (growth smooth hb flow) lifts
  refine ⟨i,e,hw,hd.congr' ?_,n⟩
  obtain ⟨s,_,hs⟩ := e
  filter_upwards [eventually_ge_atTop s] with t ht
  simp only [P,Function.comp_apply,normalized,dif_pos (hs t ht)]
  rfl

end Divergence.BoolQFlow
