import Divergence.PairedDensity
import Divergence.PairedBound

/-! Corollary 10 in principal coordinates. The covariance eigenbasis
is the ambient coordinate system. The graph parameters carry the
Euclidean norm of the list of all entries, i.e. the Frobenius norm. -/
open Set Filter Topology Divergence.PairedChart Divergence.PairedDensity Divergence.PairedBound
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
namespace Divergence.Paired

variable {r : ℕ}

/-- The threshold is the sum of the smaller variances within each
consecutive pair divided by the ambient dimension. -/
def threshold (ev : ℕ → ℝ) (r : ℕ) :=
  (∑ j ∈ Finset.range r, ev (2*j+1)) / (2*r : ℝ)

/-- Divergence in paired principal coordinates, for every choice of
orthonormal pivots supported on the respective pairs. Eigenvalues are
indexed from zero, so the smaller one in a pair has odd index. -/
theorem divergence (a : Axes (Fin (2*r)) (Fin r)) (ev : ℕ → ℝ)
    (hp : PairedBound.Paired a) (hr : 2 ≤ r)
    (he : StrictAntiOn ev (Iio (2*r))) (hpos : ∀ i < 2*r, 0 ≤ ev i) :
    let L := loss a (fun i => ev i.val) (2*r)
    {x | L x < threshold ev r}.Nonempty ∧ IsOpen {x | L x < threshold ev r} ∧
      ∀ x, L x < threshold ev r → ∃ θ : ℝ → Weights (Fin r), θ 0 = x ∧
        (∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t) ∧
        (∀ t, 0 ≤ t → L (θ t) ≤ L x) ∧ Tendsto (fun t => ‖θ t‖) atTop atTop ∧
        ∀ (α : ℝ → Weights (Fin r)) (T : ℝ), α 0 = x →
          (∀ s ∈ Icc 0 T, HasDerivAt α (-gradient L (α s)) s) → EqOn θ α (Icc 0 T) := by
  intro L
  have hd : 0 < (2*r : ℝ) := by
    have : 0 < r := by omega
    positivity
  have hb : BddBelow (range L) := loss_bounded a _ _ (fun i => hpos i i.isLt) hd
  have hg : value (fun i => ev i.val) (2*r) (leading r) < threshold ev r := by
    rw [leading_loss]
    exact (Geometry.pair_gap ev (fun j => ev (2*j+1)) r hr he (fun _ _ => Or.inr rfl)).1
  have hu : IsUnit ((leading r)ᵀ * leading r).det := by
    rw [leading_orthogonal,Matrix.det_one]; exact isUnit_one
  obtain ⟨x,hx⟩ := chart_below a _ _ hu hg
  exact Flow.sublevel_divergence (loss_smooth a _ _) hb
    ((csInf_le hb (mem_range_self x)).trans_lt hx) (fun _ => bound a ev hp hr he hpos)

end Divergence.Paired
