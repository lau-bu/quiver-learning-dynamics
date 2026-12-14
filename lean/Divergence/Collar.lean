import Divergence.CollarInvariant
import Divergence.CollarCrossing

/-! Invariant region for divergence at a root framing. -/
open Set Filter Topology
noncomputable section
namespace Divergence.Collar
open Divergence.CollarGeometry Divergence.CollarInvariant Divergence.CollarCrossing

variable {Y M : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
  [TopologicalSpace M] [T2Space M] {F : M → ℝ} {η : Y → M} {φ : M → ℝ → M}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
  {χ : E → M}

/-- A complete Euclidean trajectory with a fixed starting point, unique
on each finite interval. Every accumulation point of the model admits a
curve along which the objective decreases with derivative −1. -/
def Divergent (F : M → ℝ) (χ : E → M) (S : Set E) (x : E) : Prop :=
  ∃ θ : ℝ → E, θ 0 = x ∧
    (∀ t, 0 ≤ t → HasDerivAt θ (-gradient (F ∘ χ) (θ t)) t) ∧
    (∀ t, 0 ≤ t → θ t ∈ S) ∧ Tendsto (fun t => ‖θ t‖) atTop atTop ∧
    (∀ (α : ℝ → E) (T : ℝ), α 0 = x →
      (∀ r ∈ Icc 0 T, HasDerivAt α (-gradient (F ∘ χ) (α r)) r) → EqOn θ α (Icc 0 T)) ∧
    ∀ z, MapClusterPt z atTop (χ ∘ θ) → Descent F z

/-- The face Y need only be compact. The ambient model M may be
noncompact. The normalized flow chart and the local changes of time
are supplied by standard smooth flow and inverse function theorems. -/
theorem divergence (A : LocalChart F η) (C : Coordinates A χ) (K : Clock A φ)
    (hL : ContDiff ℝ 2 (F ∘ χ)) :
    ∃ S : Set E, IsClosed S ∧ (interior S).Nonempty ∧
      Flow.ForwardInvariant S (fun x => -gradient (F ∘ χ) x) ∧
      ∀ x ∈ S, Divergent F χ S x ∧ Crosses A φ (χ x) := by
  obtain ⟨b,hne,hb⟩ := small_band A
  let S := region A χ b
  have hd := hL.differentiable (by decide)
  have hi := invariant C hd hb
  have hc := closed C hb
  refine ⟨S,hc,interior_region C hne hb,hi,?_⟩
  intro x hx
  constructor
  · obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty A.continuous.continuousOn
    have hlo : ∀ z ∈ S, F (η y) ≤ (F ∘ χ) z := by
      intro z hz
      obtain ⟨p,hp,he⟩ := hz
      rw [Function.comp_apply,← he,A.level _ (hb hp)]
      exact (show F (η y) ≤ F (η p.1) from hy (mem_univ _)).trans (le_add_of_nonneg_right hp.1)
    obtain ⟨θ,h0,ht,hs,hdv,hu⟩ := Flow.global_divergence hL hc hi
      ⟨F (η y),hlo⟩ (fun _ => regular C hd hb) hx
    refine ⟨θ,h0,ht,hs,hdv,hu,fun z hz => strict hb ?_⟩
    exact (compact_cap A hb).isClosed.mem_of_mapClusterPt hz
      ((eventually_ge_atTop 0).mono (fun t ht => hs t ht))
  · obtain ⟨⟨y,s⟩,hp,he⟩ := hx
    rw [← he]
    exact crosses K (positive C hp he.symm) hp hb

end Divergence.Collar
