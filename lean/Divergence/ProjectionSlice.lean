import Divergence.ProjectionFace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Scaling the old root coordinates by √(1−t²) inserts a new coordinate t.
The old squared terms scale by 1−t², and the mixed and last-diagonal
terms are displayed separately in the normal variation below. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Divergence.ProjectionSlice
open Divergence.ProjectionEnvelope Divergence.ProjectionFace

theorem radial : HasDerivAt (fun t : ℝ => 1 - t * t) 0 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  simpa using (h.fun_mul h).const_sub 1

theorem scale : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t * t)) 0 0 := by
  simpa using radial.sqrt (by norm_num)

def along (a m d : ℝ) (t : ℝ) :=
  (1 - t * t) * a + 2 * t * Real.sqrt (1 - t * t) * m + t * t * d

theorem derivative (a m d : ℝ) : HasDerivAt (along a m d) (2 * m) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  unfold along
  simpa using! ((radial.mul_const a).fun_add
    (((h.const_mul 2).fun_mul scale).mul_const m)).fun_add ((h.fun_mul h).mul_const d)

variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
  [TopologicalSpace D] [CompactSpace D] [Nonempty D]
  {v : D → I ⊕ J → ℝ} {b : D → ℝ}

/-- At a face maximizer, the derivative along the missing root coordinate
is almost surely nonzero, whatever the last diagonal entry d. We require
the elementary unit-vector and root-variation identities on the face.
Here j is any nonpivot root column. -/
theorem transversality (hb : Continuous b) (hv : Continuous v)
    (unit : ∀ s, ∑ i, v s i ^ 2 = 1) (j : J)
    (insert : ∀ s, (∀ k, v s (.inr k) = 0) →
      ∃ p : ℝ → D, p 0 = s ∧
        (∀ᶠ t in 𝓝 0, b (p t) = (1 - t * t) * b s) ∧
        (∀ i, ∀ᶠ t in 𝓝 0, v (p t) i =
          Real.sqrt (1 - t * t) * v s i + t * (if i = .inr j then 1 else 0)))
    (μ : Measure ((Slot I J → ℝ) × (I ⊕ J → ℝ))) (hμ : μ ≪ volume.prod volume) :
    ∀ᵐ p ∂μ, ∀ s, score b (fun s => linear (v s)) p.1 s =
      best b (fun s => linear (v s)) p.1 → ∀ d,
      deriv (along (score b (fun s => linear (v s)) p.1 s) (v s ⬝ᵥ p.2) d) 0 ≠ 0 := by
  have hn : ∀ s, ∃ i, v s i ≠ 0 := by
    intro s
    by_contra! h
    simpa [h] using unit s
  have curve : ∀ s, (∀ k, v s (.inr k) = 0) →
      ∃ (p : ℝ → D) (w : I ⊕ J → ℝ), p 0 = s ∧ HasDerivAt (fun t => b (p t)) 0 0 ∧
        (∀ i, HasDerivAt (fun t => v (p t) i) (w i) 0) ∧ ∃ k, w (.inr k) ≠ 0 := by
    intro s hs
    obtain ⟨p,hp,hb',hv'⟩ := insert s hs
    let w : I ⊕ J → ℝ := fun i => if i = .inr j then 1 else 0
    refine ⟨p,w,hp,?_,?_,j,by simp [w]⟩
    · simpa using (radial.mul_const (b s)).congr_of_eventuallyEq hb'
    · intro i
      simpa using ((scale.mul_const (v s i)).fun_add
        ((hasDerivAt_id' (0:ℝ)).mul_const (w i))).congr_of_eventuallyEq (hv' i)
  filter_upwards [normal_ae hb hv hn curve μ hμ] with p hp s hs d
  rw [(derivative _ _ _).deriv]
  exact hp s hs

end Divergence.ProjectionSlice
