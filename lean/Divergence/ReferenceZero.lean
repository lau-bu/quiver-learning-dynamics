import Divergence.ReferenceAnalytic
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Topology

/-! Nullity of the zero set of a nontrivial real analytic function.
On a convex neighborhood, take lines through a nonzero witness.
The isolated zeros theorem in one real variable and Fubini transfer
nullity to the whole neighborhood. Analytic continuation supplies
such a witness on every ball in the connected domain. -/

open Filter MeasureTheory Set Topology Metric
noncomputable section
namespace Divergence.ReferenceZero
open ReferenceAnalytic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → ℝ} {U : Set X} {x : X}

private theorem line (ho : IsOpen U) (hc : Convex ℝ U)
    (ha : AnalyticOnNhd ℝ f U) (hx : x ∈ U) (hn : f x ≠ 0) (v : X) :
    ∀ᵐ t : ℝ, x+t • v ∈ U → f (x+t • v) ≠ 0 := by
  let a := fun t : ℝ => x+t • v
  let S := a ⁻¹' U
  have h0 : 0 ∈ S := by simp [S,a,hx]
  have hom : MeasurableSet S := (ho.preimage (show Continuous a by unfold a; fun_prop)).measurableSet
  have cv : Convex ℝ S := by
    intro p hp q hq b c hb hc' h
    have e : a (b*p + c*q) = b • a p + c • a q := by
      unfold a
      rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,h,one_smul,add_smul]
    exact (show a (b*p + c*q) ∈ U by rw [e]; exact hc hp hq hb hc' h)
  have aa : AnalyticOnNhd ℝ (f ∘ a) S := by
    intro t ht
    have h : AnalyticAt ℝ a t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (ha _ ht).comp h
  have he : (f ∘ a) 0 ≠ 0 := by simpa [a] using hn
  apply (ae_restrict_iff' hom).mp
  exact ae_restrict_le_codiscreteWithin hom (aa.preimage_zero_mem_codiscreteWithin he h0
    ⟨⟨0,h0⟩,cv.isPreconnected⟩)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure]

private theorem convex_null (ho : IsOpen U) (hc : Convex ℝ U)
    (ha : AnalyticOnNhd ℝ f U) (hx : x ∈ U) (hn : f x ≠ 0) :
    ∀ᵐ y ∂μ, y ∈ U → f y ≠ 0 := by
  have op : IsOpen (U ∩ {y | f y ≠ 0}) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (ho.mem_nhds hy.1) ((ha y hy.1).continuousAt.preimage_mem_nhds
      ((isOpen_ne_fun continuous_id (continuous_const (y := (0:ℝ)))).mem_nhds hy.2))
  have m : MeasurableSet {y | y ∈ U → f y ≠ 0} := by
    rw [show {y | y ∈ U → f y ≠ 0} = Uᶜ ∪ (U ∩ {y | f y ≠ 0}) by
      ext; simp only [mem_ofPred_eq,mem_union,mem_compl_iff,mem_inter_iff]; tauto]
    exact ho.measurableSet.compl.union op.measurableSet
  have meas : MeasurableSet {z : X × ℝ | x+z.2 • z.1 ∈ U → f (x+z.2 • z.1) ≠ 0} :=
    m.preimage (continuous_const.add (continuous_snd.smul continuous_fst)).measurable
  have almost : ∀ᵐ t : ℝ, ∀ᵐ v ∂μ, x+t • v ∈ U → f (x+t • v) ≠ 0 :=
    (Measure.ae_ae_comm (p := fun v t => x+t • v ∈ U → f (x+t • v) ≠ 0) meas).mp
      (Eventually.of_forall (line ho hc ha hx hn))
  obtain ⟨t,ht,hnz⟩ := (almost.and (volume.ae_ne 0)).exists
  have hh := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hnz)).ae ht
  have h := (quasiMeasurePreserving_add_left μ (-x)).ae hh
  filter_upwards [h] with y hy
  simpa [smul_smul, hnz] using hy

/-- Real analytic null-set theorem, for any additive Haar measure
in finite dimension. The open set may be nonconvex. -/
theorem zero_law (ho : IsOpen U) (hc : IsPreconnected U) : ZeroLaw μ U := by
  intro f ha hw
  obtain ⟨x,hx,hn⟩ := hw
  choose! r hp hr using fun (y : X) (hy : y ∈ U) => Metric.mem_nhds_iff.mp (ho.mem_nhds hy)
  obtain ⟨I,sub,cnt,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := U) (f := fun y => ball y (r y))
    (fun y hy => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y (hp y hy)))
  have local_ae (y) (hy : y ∈ I) : ∀ᵐ z ∂μ, z ∈ ball y (r y) → f z ≠ 0 := by
    have h := sub hy
    have hh : ∃ z ∈ ball y (r y), f z ≠ 0 := by
      by_contra! hz
      have ev : f =ᶠ[𝓝 y] fun _ => 0 := (eventually_mem_set.mpr
        (ball_mem_nhds y (hp y h))).mono hz
      exact hn (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc h ev hx)
    obtain ⟨z,hz,ne⟩ := hh
    exact convex_null μ isOpen_ball (convex_ball _ _) (ha.mono (hr y h)) hz ne
  have all : ∀ᵐ z ∂μ, ∀ y ∈ I, z ∈ ball y (r y) → f z ≠ 0 := (ae_ball_iff cnt).mpr local_ae
  filter_upwards [all] with z hz hz'
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (cov hz')
  exact hz y hy hy'

end Divergence.ReferenceZero
