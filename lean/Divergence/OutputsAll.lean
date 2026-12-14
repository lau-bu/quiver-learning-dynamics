import Divergence.Outputs
import Divergence.ReferenceFlows

/-! Two supervised outputs. Smoothness gives uniqueness, so all
forward trajectories from the indicated starts have the limits. -/

open Filter Set Topology MeasureTheory
noncomputable section
namespace Divergence.OutputsAll
open OutputsModel Outputs ReferenceFlows

variable {I : Type*} [Fintype I] {T U : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ T] [FiniteDimensional ℝ U]

set_option maxHeartbeats 700000 in
/-- A single realizable nonzero feature suffices. In particular, a
column of ones on any nonempty sample satisfies the hypothesis. -/
theorem supervised (J : Type*) [Fintype J] [Nonempty J]
    (μ : Measure (EuclideanSpace ℝ (I × J))) [μ.IsAddHaarMeasure]
    (ν : Measure (EuclideanSpace ℝ I)) [ν.IsAddHaarMeasure]
    (B : T → U →L[ℝ] EuclideanSpace ℝ I) (smoothB : ContDiff ℝ 2 B)
    (column : ∃ θ a, B θ a ≠ 0) :
    ∃ S : Set (EuclideanSpace ℝ (I × J) × EuclideanSpace ℝ I),
      IsOpen S ∧ Dense S ∧ (μ.prod ν) Sᶜ = 0 ∧
      ∀ p ∈ S, ∃ V : Set (State T U (EuclideanSpace ℝ J)),
      IsOpen V ∧ V.Nonempty ∧ ∀ a ∈ V, (∃ θ, Solution (loss B outer p.1 p.2) a θ) ∧
        ∀ θ, Solution (loss B outer p.1 p.2) a θ →
        Tendsto (fun t => ‖output (θ t)‖) atTop atTop ∧
        Tendsto (fun t => feature B (θ t)) atTop (𝓝 0) ∧
        ∃ l, Tendsto (fun t => loss B outer p.1 p.2 (θ t)) atTop (𝓝 l) ∧
          ∃ x, loss B outer p.1 p.2 x < l := by
  obtain ⟨S,ho,hd,hf,hS⟩ := Outputs.supervised J μ ν B smoothB column
  refine ⟨S,ho,hd,hf,?_⟩
  intro p hp
  obtain ⟨V,hv,hn,hV⟩ := hS p hp
  refine ⟨V,hv,hn,?_⟩
  intro a ha
  obtain ⟨θ,h0,sol,hw,hh,l,hl,hb⟩ := hV a ha
  have hθ : Solution (loss B outer p.1 p.2) a θ := ⟨h0,sol⟩
  refine ⟨⟨θ,hθ⟩,?_⟩
  intro η hη
  have hs := smooth B outer p.1 p.2 smoothB
  have e : θ =ᶠ[atTop] η := (eventually_ge_atTop (0:ℝ)).mono fun _ h => unique hs hθ hη h
  exact ⟨hw.congr' (e.mono fun _ r => by rw [r]),hh.congr' (e.mono fun _ r => by rw [r]),
    l,hl.congr' (e.mono fun _ r => by rw [r]),hb⟩

end Divergence.OutputsAll