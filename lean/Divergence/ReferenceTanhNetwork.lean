import Divergence.ReferenceDense
import Divergence.ReferenceComplete

/-! The fixed-reference theorem specialized to fully connected
networks with tanh hidden layers of arbitrary positive widths. -/

open Filter Set Topology MeasureTheory Module
noncomputable section
namespace Divergence.ReferenceTanhNetwork

open ReferenceDense ReferenceNetwork ReferenceOriginal ReferenceAnalytic ReferenceGeneric ReferenceRank

variable {n m N : ℕ} {D : Set (ReferenceDense.Vector n)}

private theorem coordinate_range (ho : IsOpen D) (hne : D.Nonempty) :
    (range (fun x : D => x.val 0)).Infinite := by
  obtain ⟨x,hx⟩ := hne
  let f : ReferenceDense.Vector n → ℝ := Function.eval 0
  have h : IsOpen (f '' D) := isOpenMap_eval 0 _ ho
  have h₁ : (f '' D).Infinite := infinite_of_mem_nhds (f x) (h.mem_nhds ⟨x,hx,rfl⟩)
  exact h₁.mono (by rintro _ ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩)

/-- Free affine maps and one active coordinate per hidden layer
suffice for infinite affine dimension, on any nonempty open set. -/
theorem infinite (ho : IsOpen D) (hne : D.Nonempty) (layers : List ℕ)
    (b : Weights n (m::layers)) :
    ¬ Module.Finite ℝ (Submodule.span ℝ (range fun t (x : D) =>
      network n (m::layers) t x.val - network n (m::layers) b x.val)) := by
  apply ReferenceTanh.infinite_span (fun t (x : D) => network n (m::layers) t x.val)
    b (fun x => x.val 0) layers.length (coordinate_range ho hne)
  intro a s c
  obtain ⟨w,h⟩ := path n m layers a s c
  exact ⟨w,fun x => h x.val⟩

/-- For every nonempty list of hidden layers, once the sample count
exceeds the number of scalar weights and biases, generic fixed
references and generic data give a nonempty open set of divergent starts. -/
theorem fully_connected (layers : List ℕ)
    [MeasurableSpace (Weights n (m::layers))] [BorelSpace (Weights n (m::layers))]
    (μ : Measure (Inputs (ReferenceDense.Vector n) N)) [μ.IsAddHaarMeasure]
    (ν : Measure (Weights n (m::layers))) [ν.IsAddHaarMeasure]
    (ρ : Measure (V N)) [ρ.IsAddHaarMeasure] (ho : IsOpen D) (hc : IsConnected D)
    (dim : Fintype.card (ReferenceDense.Index n (m::layers)) < N) :
    Generic ν univ (fun t => Generic (μ.prod ρ) (domain D N ×ˢ univ)
      (fun p => Conclusion (network n (m::layers)) p.1 t p.2)) := by
  exact ReferenceComplete.fixed_network μ ν ρ ho hc.isPreconnected
    (network n (m::layers)) (fun t x _ => analytic _ _ t x)
    0 (infinite ho hc.nonempty layers 0) (by rwa [finrank_euclideanSpace])

end Divergence.ReferenceTanhNetwork