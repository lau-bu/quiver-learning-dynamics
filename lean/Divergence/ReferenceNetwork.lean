import Divergence.ReferenceFamily

/-! Application to an infinite-dimensional family of scalar regressors on
an open domain D. The zero-set theorem on the sample domain and on the
reference space, and the local affine-plane criterion for vanishing second
fundamental form, are the standard external inputs. -/

open MeasureTheory Filter Set Module Topology
noncomputable section
namespace Divergence.ReferenceNetwork
open ReferenceEvaluation ReferenceAnalytic ReferenceRank ReferenceFamily

variable {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasurableSpace T]
  {N : ℕ}

def sample (g : T → X → ℝ) (N : ℕ) (y : (Fin N → X) × T) : V N :=
  fun i => g y.2 (y.1 i)

def domain (D : Set X) (N : ℕ) : Set (Fin N → X) := {x | ∀ i, x i ∈ D}

/-- The order of the two generic quantifiers is the one in the paper.
In the last condition r is maximal. Thus curvature means that some second
parameter derivative is outside the span of the first derivatives. -/
theorem generic_network [FiniteDimensional ℝ T]
    {μ : Measure (Fin N → X)} {ν : Measure T} {D : Set X}
    (ho : IsOpen D) (hc : IsPreconnected D)
    (hμ : ZeroLaw μ (domain D N)) (hν : ZeroLaw ν univ)
    (g : T → X → ℝ) (ha : ∀ t x, x ∈ D → AnalyticAt ℝ (Function.uncurry g) (t,x))
    (b : T) (hinf : ¬ Module.Finite ℝ
      (Submodule.span ℝ (range fun t (x : D) => g t x.val - g b x.val)))
    (dim : finrank ℝ T < N)
    (flat : ∀ r < N, MaxRank (domain D N) (sample g N) r →
      FlatRule (domain D N) (fun x t => sample g N (x,t))
        (first (sample g N)) (second (sample g N)) r) :
    ∃ r < N, MaxRank (domain D N) (sample g N) r ∧ Generic ν univ
      (fun t => Generic μ (domain D N)
        (fun x => Curved (first (sample g N) x t) (second (sample g N) x t) r)) := by
  obtain ⟨v,x,h⟩ := witness (fun t (x : D) => g t x.val) b hinf N
  have eq : domain D N = Set.pi univ (fun _ => D) := by ext; simp [domain,Set.mem_pi]
  have op : IsOpen (domain D N) := by rw [eq]; exact isOpen_set_pi finite_univ (fun _ _ => ho)
  have pc : IsPreconnected (domain D N) := by
    have : PreconnectedSpace D := Subtype.preconnectedSpace hc
    have er : domain D N = range (fun y : Fin N → D => fun i => (y i).val) := by
      ext y
      exact ⟨fun h => ⟨fun i => ⟨y i,h i⟩,rfl⟩,fun ⟨z,he⟩ => he ▸ (fun i => (z i).property)⟩
    rw [er]
    exact isPreconnected_range (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  refine family op pc hμ hν (sample g N) ?_ dim flat v b (x₀ := fun i => (x i).val)
    (fun i => (x i).property) h
  intro y hy t
  apply analyticAt_pi_iff.mpr
  intro i
  let l : (Fin N → X) →L[ℝ] X := ContinuousLinearMap.proj i
  have h1 : AnalyticAt ℝ (fun z : (Fin N → X) × T => (z.2,z.1 i)) (y,t) :=
    analyticAt_snd.prod ((l.analyticAt _).comp analyticAt_fst)
  exact (ha t (y i) (hy i)).comp (f := fun z : (Fin N → X) × T => (z.2,z.1 i)) h1

end Divergence.ReferenceNetwork
