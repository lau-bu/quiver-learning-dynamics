module

public import Divergence.Disk
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# A measurable choice of orthonormal tangent frames

Over each trivializing neighborhood we apply Gram–Schmidt and check
continuity in the varying inner product. A finite open cover gives
measurable choices by using the first applicable local frame.
-/

@[expose] public section
noncomputable section
namespace Divergence.MeasurableFrame

open Set Filter Bundle Manifold InnerProductSpace MeasureTheory Module
open scoped RealInnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [FiniteDimensional ℝ E]

local notation "ι" => Fin (finrank ℝ E)
local notation "D" => EuclideanSpace ℝ ι
local notation "TM" => TangentBundle I M

set_option maxHeartbeats 1200000 in
/-- Gram–Schmidt in a bundle trivialization yields local frames whose
vectors depend continuously on the base point. -/
theorem local_frame (x : M) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧
      ∃ frame : ∀ y : M, TangentSpace I y ≃ₗᵢ[ℝ] D,
        ∀ v : D, ContinuousOn
          (fun y : M => (⟨y,(frame y).symm v⟩ : TM)) U := by
  let _ (z : M) : FiniteDimensional ℝ (TangentSpace I z) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let e := trivializationAt E (TangentSpace I) x
  let A (y : M) := e.continuousLinearMapAt ℝ y
  let U := e.baseSet
  have hm : x ∈ U := FiberBundle.mem_baseSet_trivializationAt' x
  let b := Module.finBasis ℝ E
  let f (y : M) (i : ι) := e.symm y (b i)
  have hli (y : M) (hy : y ∈ U) : LinearIndependent ℝ (f y) := by
    have he : f y = (e.continuousLinearEquivAt ℝ y hy).symm.toLinearEquiv.toLinearMap ∘ b := by
      funext i
      change e.symm y (b i) = (e.continuousLinearEquivAt ℝ y hy).symm (b i)
      rw [Trivialization.symm_continuousLinearEquivAt_eq, Trivialization.symmL_apply]
      exact hy
    rw [he]
    exact b.linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr (e.continuousLinearEquivAt ℝ y hy).symm.injective)
  have lift (v : ∀ y : M, TangentSpace I y)
      (hc : ContinuousOn (fun y => A y (v y)) U) :
      ContinuousOn (fun y => (⟨y,v y⟩ : TM)) U := by
    have hw : ContinuousOn (fun y => (y,A y (v y))) U := continuousOn_id.prodMk hc
    have hr := e.continuousOn_symm.comp hw (fun y hy => ⟨hy,mem_univ _⟩)
    refine hr.congr ?_
    intro y hy
    simp only [Function.comp_apply, A, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy,
      e.symm_apply_apply_mk hy, TotalSpace.mk']
  have hc (i : ι) : ContinuousOn (fun y => A y (f y i)) U := by
    refine (continuousOn_const (c := b i)).congr ?_
    intro y hy
    simp only [A, f, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy, e.apply_mk_symm hy]
  let G (y : M) := gramSchmidt ℝ (f y)
  have gnz (i : ι) (y : M) (hy : y ∈ U) : ‖G y i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (hli y hy))
  have hg (i : ι) : ContinuousOn (fun y => A y (G y i)) U := by
    apply wellFounded_lt.induction i
    intro i ih
    ·
      have hsum : ContinuousOn (fun y => ∑ j ∈ Finset.Iio i,
          (⟪G y j, f y i⟫ / ‖G y j‖ ^ 2) • A y (G y j)) U := by
        refine continuousOn_finsetSum _ fun j hj => ?_
        have hj' := ih j (Finset.mem_Iio.mp hj)
        have ht := lift (fun y => G y j) hj'
        have hn : ContinuousOn (fun y => ‖G y j‖) U :=
          Disk.norm_continuous.comp_continuousOn ht
        have hi : ContinuousOn (fun y => ⟪G y j, f y i⟫) U :=
          ContinuousOn.inner_bundle (F := E) (E := TangentSpace I) (b := id)
            (v := fun y => G y j) (w := fun y => f y i) ht (lift _ (hc i))
        exact (hi.div (hn.pow 2) (fun y hy => pow_ne_zero _ (gnz j y hy))).smul hj'
      refine ((hc i).sub hsum).congr ?_
      intro y _
      have he := congrArg (A y) (gramSchmidt_def'' ℝ (f y) i)
      simp only [map_add, map_sum, map_smul, RCLike.ofReal_real_eq_id, id_eq] at he
      exact (eq_sub_iff_add_eq.mpr he.symm)
  have dim (y : M) : finrank ℝ (TangentSpace I y) = Fintype.card ι := by
    rw [Fintype.card_fin]
    rfl
  let ortho (y : M) := gramSchmidtOrthonormalBasis (dim y) (f y)
  have ho (i : ι) : ContinuousOn (fun y => A y (ortho y i)) U := by
    have hn : ContinuousOn (fun y => ‖G y i‖) U :=
      Disk.norm_continuous.comp_continuousOn (lift _ (hg i))
    refine ((hn.inv₀ (gnz i)).smul (hg i)).congr ?_
    intro y hy
    have hne : gramSchmidtNormed ℝ (f y) i ≠ 0 :=
      norm_ne_zero_iff.mp ((gramSchmidtNormed_unit_length i (hli y hy)).trans_ne one_ne_zero)
    change A y (ortho y i) = ‖G y i‖⁻¹ • A y (G y i)
    rw [show ortho y i = _ from gramSchmidtOrthonormalBasis_apply (dim y) hne]
    simp only [gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq, map_smul, G]
  refine ⟨U,e.open_baseSet.mem_nhds hm,e.open_baseSet,fun y => (ortho y).repr,fun v => ?_⟩
  apply lift
  have hs : ContinuousOn (fun y => ∑ i, v i • A y (ortho y i)) U :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.smul (ho i)
  refine hs.congr ?_
  intro y _
  change A y ((ortho y).repr.symm v) = ∑ i, v i • A y (ortho y i)
  rw [← (ortho y).sum_repr_symm v, map_sum]
  simp only [map_smul]


/-- A compact finite-dimensional Riemannian manifold has a measurable
orthonormal frame, without any triviality assumption on the bundle. -/
theorem exists_measurable [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [Nonempty M] :
    ∃ frame : ∀ y : M, TangentSpace I y ≃ₗᵢ[ℝ] D,
      ∀ v : D, StronglyMeasurable (fun y : M => (⟨y,(frame y).symm v⟩ : TM)) := by
  classical
  let good (S : Set M) :=
    ∃ U : Set M, IsOpen U ∧ S ⊆ U ∧
      ∃ frame : ∀ y : M, TangentSpace I y ≃ₗᵢ[ℝ] D,
        ∀ v : D, ∃ f : M → TM, StronglyMeasurable f ∧
          ∀ y ∈ U, f y = ⟨y,(frame y).symm v⟩
  have h : good univ := by
    refine (isCompact_univ (X := M)).induction_on (p := good) ?_ ?_ ?_ ?_
    · obtain ⟨x⟩ := ‹Nonempty M›
      obtain ⟨_,_,_,b,_⟩ := local_frame (I := I) x
      exact ⟨∅,isOpen_empty,Subset.rfl,b,fun _ =>
        ⟨fun _ => ⟨x,0⟩,stronglyMeasurable_const,fun _ hy => hy.elim⟩⟩
    · rintro s t hst ⟨U,ho,ht,b,hb⟩
      exact ⟨U,ho,hst.trans ht,b,hb⟩
    · rintro s t ⟨U,ho,hs,b,hb⟩ ⟨V,ho',ht,b',hb'⟩
      refine ⟨U ∪ V, ho.union ho',union_subset_union hs ht,
        fun y => if y ∈ U then b y else b' y,fun v => ?_⟩
      obtain ⟨f,hf,ef⟩ := hb v
      obtain ⟨g,hg,eg⟩ := hb' v
      refine ⟨fun y => if y ∈ U then f y else g y,
        StronglyMeasurable.ite ho.measurableSet hf hg,fun y hy => ?_⟩
      by_cases hU : y ∈ U
      · simp only [if_pos hU,ef y hU]
      · simp only [if_neg hU,eg y (hy.resolve_left hU)]
    · intro x _
      obtain ⟨U,hx,ho,b,hb⟩ := local_frame (I := I) x
      obtain ⟨j,hj,ej⟩ := ho.measurableSet.exists_measurable_proj
        ⟨x,mem_of_mem_nhds hx⟩
      refine ⟨U,mem_nhdsWithin_of_mem_nhds hx,U,ho,Subset.rfl,b,fun v => ?_⟩
      let f := fun y : U => (⟨y.val,(b y.val).symm v⟩ : TM)
      have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (hb v)
      refine ⟨f ∘ j,hf.comp_stronglyMeasurable hj.stronglyMeasurable,fun y hy => ?_⟩
      rw [Function.comp_apply,show j y = ⟨y,hy⟩ from ej ⟨y,hy⟩]
  obtain ⟨_,_,hu,b,hb⟩ := h
  refine ⟨b,fun v => ?_⟩
  obtain ⟨f,hf,he⟩ := hb v
  rwa [← show f = fun y => (⟨y,(b y).symm v⟩ : TM) from funext (fun y => he y (hu (mem_univ _)))]

end Divergence.MeasurableFrame
