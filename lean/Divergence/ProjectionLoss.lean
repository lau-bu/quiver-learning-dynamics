import Divergence.ProjectionFamily
import Divergence.Collar

/-! The reduction in squared error gives the loss along the normal
curve through a face model. Here d is the last diagonal entry, ρ the
positive scale, and c the error before subtracting the reduction. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Divergence.ProjectionLoss
open Divergence.ProjectionFamily Divergence.ProjectionSlice
open Divergence.CollarGeometry Divergence.CollarInvariant Divergence.CollarCrossing

variable {I J D X M : Type} [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
  [TopologicalSpace X] [TopologicalSpace D]
  {B : Family X D I J} {a : Sample X I J} {F : M → ℝ} {η : D → M}

/-- Root reconstruction identity in a neighborhood of the face. -/
structure Reconstruction (B : Family X D I J) (a : Sample X I J)
    (F : M → ℝ) (η : D → M) where
  slice : D → ℝ → M
  base : ∀ s, slice s 0 = η s
  c : ℝ
  ρ : ℝ
  d : ℝ
  positive : 0 < ρ
  expansion : ∀ s, ∀ᶠ t in 𝓝 (0:ℝ),
    F (slice s t) = c - ρ * along (gain B a s) (mixed B a s) d t

variable (R : Reconstruction B a F η)

theorem value (s : D) :
    F (η s) = R.c - R.ρ * gain B a s := by
  simpa [R.base,ProjectionSlice.along] using (R.expansion s).self_of_nhds

theorem normal (s : D) :
    HasDerivAt (F ∘ R.slice s) (-(R.ρ * (2 * mixed B a s))) 0 := by
  refine (((derivative (gain B a s) (mixed B a s) R.d).const_mul R.ρ).const_sub R.c).congr_of_eventuallyEq ?_
  exact R.expansion s

/-- Every face minimizer has nonzero normal derivative. -/
theorem regular (h : a ∈ Good B) (s : D) (hs : ∀ r, F (η s) ≤ F (η r)) :
    deriv (F ∘ R.slice s) 0 ≠ 0 := by
  rw [(normal R s).deriv]
  apply neg_ne_zero.mpr
  refine mul_ne_zero R.positive.ne' (h s ?_)
  intro r
  have ht := hs r
  rw [value R s, value R r] at ht
  exact le_of_mul_le_mul_left (by linarith : R.ρ * gain B a r ≤ R.ρ * gain B a s) R.positive

variable [TopologicalSpace M] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {χ : E → M} {φ : M → ℝ → M}

/-- Standard smooth input: for a transverse face the local normalized
flow is open and the two gradient flows have a local change of time.
Coordinates describe the Euclidean chart and its local inverse. -/
def Smooth (R : Reconstruction B a F η) (χ : E → M) (φ : M → ℝ → M) : Prop :=
  ContDiff ℝ 2 (F ∘ χ) ∧
  ((∀ s, (∀ r, F (η s) ≤ F (η r)) → deriv (F ∘ R.slice s) 0 ≠ 0) →
    ∃ A : LocalChart F η, Coordinates A χ ∧ Nonempty (Clock A φ))

def Conclusion (F : M → ℝ) (η : D → M) (χ : E → M) (φ : M → ℝ → M) : Prop :=
  ∃ (A : LocalChart F η) (S : Set E), IsClosed S ∧ (interior S).Nonempty ∧
    Flow.ForwardInvariant S (fun x => -gradient (F ∘ χ) x) ∧
    ∀ x ∈ S, Collar.Divergent F χ S x ∧ Crosses A φ (χ x)

variable [ProperSpace E] [T2Space M] [CompactSpace D] [Nonempty D]

theorem divergence (h : a ∈ Good B) (hs : Smooth R χ φ) : Conclusion F η χ φ := by
  obtain ⟨A,C,⟨K⟩⟩ := hs.2 (regular R h)
  exact ⟨A,Collar.divergence A C K hs.1⟩

end Divergence.ProjectionLoss
