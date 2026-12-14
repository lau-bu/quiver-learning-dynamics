import Divergence.ReferenceZero
import Divergence.ReferenceFlat
import Divergence.ReferenceIntrinsic
import Divergence.ReferenceOriginal

/-! Fixed-reference networks with no external analytic or geometric
inputs. All conclusions refer to the empirical error and the predictions
in the original N sample coordinates. The two generic quantifiers are
ordered by reference first, then by the pair of samples and labels. -/

open Filter Set Topology MeasureTheory Module
noncomputable section
namespace Divergence.ReferenceComplete

open ReferenceZero ReferenceCoordinates ReferenceRank ReferenceFamily ReferenceIntrinsic
  ReferenceAnalytic ReferenceNetwork ReferenceGeneric ReferenceOriginal

variable {T X : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N : ℕ} {D : Set X}

private theorem sampled (g : T → X → ℝ)
    (ha : ∀ t x, x ∈ D → AnalyticAt ℝ (Function.uncurry g) (t,x))
    (x : Inputs X N) (hx : x ∈ domain D N) (t : T) :
    AnalyticAt ℝ (sample g N) (x,t) := by
  apply analyticAt_pi_iff.mpr
  intro i
  let l : (Fin N → X) →L[ℝ] X := ContinuousLinearMap.proj i
  have h1 : AnalyticAt ℝ (fun z : (Fin N → X) × T => (z.2,z.1 i)) (x,t) :=
    analyticAt_snd.prod ((l.analyticAt _).comp analyticAt_fst)
  exact (ha t (x i) (hx i)).comp (f := fun z : (Fin N → X) × T => (z.2,z.1 i)) h1

omit [NormedSpace ℝ X] in
private theorem topology (ho : IsOpen D) (hc : IsPreconnected D) :
    IsOpen (domain D N) ∧ IsPreconnected (domain D N) := by
  constructor
  · rw [show domain D N = Set.pi univ (fun _ => D) by ext; simp [domain,Set.mem_pi]]
    exact isOpen_set_pi finite_univ (fun _ _ => ho)
  · have : PreconnectedSpace D := Subtype.preconnectedSpace hc
    have er : domain D N = range (fun y : Fin N → D => fun i => (y i).val) := by
      ext y
      exact ⟨fun h => ⟨fun i => ⟨y i,h i⟩,rfl⟩,fun ⟨z,he⟩ => he ▸ (fun i => (z i).property)⟩
    rw [er]
    exact isPreconnected_range (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))

private theorem smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : T → X → ℝ} {x : Inputs X N} (t : T)
    (ha : ∀ b, AnalyticAt ℝ (sample g N) (x,b)) (l : V N →L[ℝ] W) :
    ContDiff ℝ 2 (fun u => l (diff g x t u)) := by
  have h : AnalyticOnNhd ℝ (fun u => sample g N (x,u)) univ :=
    fun u _ => (ha u).comp (analyticAt_const.prod analyticAt_id)
  exact l.contDiff.comp (h.contDiff.sub contDiff_const)

variable [FiniteDimensional ℝ T] [FiniteDimensional ℝ X]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 1000000 in
/-- Appendix D, deep networks with a fixed reference. The assumptions
are the analytic input domain, infinite affine dimension, and N > P.
All three measures are arbitrary choices of additive Haar measure.
For every generic reference, a generic joint set of inputs and labels
admits divergent open starts, cube-root growth and convergence to the
tangent projection. A finite parameter attains strictly smaller loss. -/
theorem fixed_network
    (μ : Measure (Inputs X N)) [μ.IsAddHaarMeasure]
    (ν : Measure T) [ν.IsAddHaarMeasure] (ρ : Measure (V N)) [ρ.IsAddHaarMeasure]
    (ho : IsOpen D) (hc : IsPreconnected D)
    (g : T → X → ℝ) (ha : ∀ t x, x ∈ D → AnalyticAt ℝ (Function.uncurry g) (t,x))
    (b : T) (hinf : ¬ Module.Finite ℝ
      (Submodule.span ℝ (range fun t (x : D) => g t x.val - g b x.val)))
    (dim : finrank ℝ T < N) :
    Generic ν univ (fun t => Generic (μ.prod ρ) (domain D N ×ˢ univ)
      (fun p => Conclusion g p.1 t p.2)) := by
  let H := sample g N
  have hH : ∀ x ∈ domain D N, ∀ t, AnalyticAt ℝ H (x,t) := sampled g ha
  obtain ⟨op,pc⟩ := topology (N := N) ho hc
  have hu := zero_law μ op pc
  have hv := zero_law ν isOpen_univ isPreconnected_univ
  have hy := zero_law ρ isOpen_univ isPreconnected_univ
  obtain ⟨r,_,hm,hgen⟩ := generic_network ho hc hu hv g ha b hinf dim
    (fun _ hr hrk => ReferenceFlat.rule hr hrk hH)
  obtain ⟨A,hA⟩ := choose_family hm hH
  let good := fun t x => x ∈ domain D N ∧ Curved (first H x t) (second H x t) r
  have hh : Generic ν univ (fun t => Generic μ (domain D N) (good t)) := by
    obtain ⟨U,ou,mu,hU⟩ := hgen
    refine ⟨U,ou,mu,fun t ht => ⟨mem_univ _,?_⟩⟩
    obtain ⟨_,B,ob,mb,hB⟩ := hU t ht
    exact ⟨B,ob,mb,fun x hx => ⟨(hB _ hx).1,hB _ hx⟩⟩
  have full (t x) (h : good t x) : Full H x t r := by
    obtain ⟨d,_,_,li,_⟩ := h.2
    exact ⟨d,li⟩
  have data (t x) (h : good t x) := coordinates (hH _ h.1 t) (hA t x h.1 (full _ _ h))
  refine ReferenceJoint.labels (ρ := ρ) (R := fun t x y => Conclusion g x t y)
    op hh (fun t p => k (A t p.1) p.2) ?_ ?_ ?_
  · intro t x h
    exact continuous_k op hm (fun x hx => hH x hx t) h.1 (full _ _ h) (A t) (hA t)
  · intro t x h
    let a := A t x
    have d := data _ _ h
    exact ReferenceCurvature.targets hy hm h.1 h.2 (hH x h.1 t)
      a.z a.n d.ker a.split (tangent g x t a) (smooth t (hH x h.1) a.z).contDiffAt
      (by simp [tangent,diff]) a.Q d.smooth d.firstZero d.graph
  · intro t x y h hn
    let a := A t x
    have d := data _ _ h
    refine original (hA t x h.1 (full _ _ h)) y hn ?_
    exact ReferenceLocal.divergence (u := tangent g x t a) (h := normalPart g x t a)
      (smooth t (hH x h.1) a.z) (smooth t (hH x h.1) a.n) d.smooth d.zero d.firstZero
      d.surj d.sectionU d.graph (ReferenceExtension.smooth (d.ext _) d.firstZero) hn

end Divergence.ReferenceComplete
