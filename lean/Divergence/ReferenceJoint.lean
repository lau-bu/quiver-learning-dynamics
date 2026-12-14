import Divergence.ReferenceAnalytic

/-! From generic samples and generic targets for each sample to
an open full-measure set of pairs. Only the scalar curvature function
must be continuous at points of the regular sample locus. -/
open MeasureTheory Filter Set Topology
noncomputable section
namespace Divergence.ReferenceJoint
open ReferenceAnalytic

variable {X Y T : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [NormedAddCommGroup T] [MeasurableSpace T]
    {μ : Measure X} {ρ : Measure Y} [SigmaFinite ρ] {ν : Measure T}
    {S : Set X} {p : T → X → Prop} {R : T → X → Y → Prop}

/-- The reference parameter is fixed before the input matrix and the
labels are chosen. The choice of coordinates in the normal space may
vary with the inputs. Only nonvanishing of the scalar coefficient is used. -/
theorem labels (hs : IsOpen S) (generic : Generic ν univ (fun t => Generic μ S (p t)))
    (k : T → X × Y → ℝ)
    (hc : ∀ t x, p t x → ∀ y, ContinuousAt (k t) (x,y))
    (targets : ∀ t x, p t x → Generic ρ univ (fun y => k t (x,y) ≠ 0))
    (good : ∀ t x y, p t x → k t (x,y) ≠ 0 → R t x y) :
    Generic ν univ (fun t => Generic (μ.prod ρ) (S ×ˢ univ)
      (fun z => R t z.1 z.2)) := by
  obtain ⟨B,ob,mb,hb⟩ := generic
  refine ⟨B,ob,mb,fun t ht => ⟨mem_univ t,?_⟩⟩
  obtain ⟨_,A,oa,ma,ha⟩ := hb t ht
  let U := {z : X × Y | z.1 ∈ A ∧ k t z ≠ 0}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨x,y⟩ ⟨hx,hk⟩
    exact inter_mem (continuous_fst.continuousAt (oa.mem_nhds hx))
      ((hc t x (ha _ hx).2 y) (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hk))
  refine ⟨U,ho,?_,fun ⟨x,y⟩ hz =>
    ⟨⟨(ha _ hz.1).1,mem_univ _⟩,good t x y (ha _ hz.1).2 hz.2⟩⟩
  have hm : MeasurableSet {z : X × Y | z ∈ S ×ˢ univ → z ∈ U} := by
    simp only [imp_iff_not_or]
    exact (hs.prod isOpen_univ).measurableSet.compl.union ho.measurableSet
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [ma] with x hx
  by_cases hh : x ∈ S
  · obtain ⟨V,_,mv,hv⟩ := targets t x (ha _ (hx hh)).2
    filter_upwards [mv] with y hy
    exact fun _ => ⟨hx hh,(hv y (hy (mem_univ y))).2⟩
  exact Eventually.of_forall fun _ h => (hh h.1).elim

end Divergence.ReferenceJoint
