module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The closed tangent disk over a compact finite-dimensional base
-/

@[expose] public section
open Set MeasureTheory Bundle Manifold Filter
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Divergence.Disk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type*} [TopologicalSpace K] {I : ModelWithCorners ℝ E K}
  {M : Type*} [MetricSpace M] [ChartedSpace K M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]

local notation "𝓡" => 𝓘(ℝ, ℝ)


/-- Continuity holds in the topology of the total space, independent of
the choice of coordinates at a particular point. -/
theorem norm_continuous : Continuous (fun q : TangentBundle I M => ‖q.2‖) := by
  have hi : Continuous (fun q : TangentBundle I M => inner ℝ q.2 q.2) :=
    Continuous.inner_bundle (b := fun q : TangentBundle I M => q.1)
      (E := TangentSpace I) (F := E) (v := fun q => q.2) (w := fun q => q.2)
      continuous_id continuous_id
  simp_rw [norm_eq_sqrt_real_inner]
  exact hi.sqrt

/-- Over a compact base the closed tangent unit disk is compact.
Local trivializations send the unit disks into uniformly bounded balls
in the model vector space on sufficiently small neighborhoods. -/
theorem compact [FiniteDimensional ℝ E] [CompactSpace M] :
    IsCompact {q : TangentBundle I M | ‖q.2‖ ≤ 1} := by
  let S := {q : TangentBundle I M | ‖q.2‖ ≤ 1}
  let good := fun U : Set M => ∃ K : Set (TangentBundle I M), IsCompact K ∧
    ∀ q : TangentBundle I M, q.1 ∈ U → q ∈ S → q ∈ K
  have hu : good univ := by
    refine (isCompact_univ (X := M)).induction_on (p := good)
      ⟨∅, isCompact_empty, fun _ h => h.elim⟩ ?_ ?_ ?_
    · rintro s t hst ⟨K,hK,h⟩
      exact ⟨K,hK,fun q hq => h q (hst hq)⟩
    · rintro s t ⟨K,hK,h⟩ ⟨L,hL,g⟩
      refine ⟨K ∪ L, hK.union hL, fun q hq hs => ?_⟩
      exact hq.imp (fun hx => h q hx hs) (fun hx => g q hx hs)
    · intro x _
      let e := trivializationAt E (TangentSpace I) x
      obtain ⟨C,hC,hbound⟩ := eventually_norm_trivializationAt_lt E
        (fun y : M => TangentSpace I y) x
      have he : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x)
      obtain ⟨U,hnU,hU,hcU⟩ := local_compact_nhds (inter_mem he hbound)
      let V := Metric.closedBall (0 : E) C
      let f : M × E → TangentBundle I M := fun z => ⟨z.1,e.symm z.1 z.2⟩
      have hf : ContinuousOn f (U ×ˢ V) :=
        e.continuousOn_symm.mono fun z hz => ⟨(hU hz.1).1,mem_univ _⟩
      have hcV : IsCompact V := isCompact_closedBall _ _
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hnU, f '' (U ×ˢ V),
        (hcU.prod hcV).image_of_continuousOn hf, ?_⟩
      rintro ⟨y,v⟩ hy hv
      obtain ⟨hy',hcy⟩ := hU hy
      have hv' : ‖v‖ ≤ 1 := hv
      have hb : ‖(e ⟨y,v⟩).2‖ ≤ C := by
        rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy']
        exact ((e.continuousLinearMapAt ℝ y).le_opNorm v).trans
          ((mul_le_mul (le_of_lt hcy) hv' (norm_nonneg _) hC.le).trans_eq (mul_one C))
      refine ⟨(y,(e ⟨y,v⟩).2), ⟨hy, ?_⟩, ?_⟩
      · simpa [V, Metric.mem_closedBall] using hb
      · simp only [f,e.symm_apply_apply_mk hy']
  obtain ⟨K,hK,h⟩ := hu
  exact hK.of_isClosed_subset (isClosed_le norm_continuous continuous_const)
    (fun p hp => h p (mem_univ _) hp)

end Divergence.Disk
