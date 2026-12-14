import Divergence.ReferenceCurvature
import Divergence.ReferenceLocal
import Divergence.ReferenceJoint
import Divergence.ReferenceExtension

/-! Deep networks with a fixed reference. The result combines the
maximal-rank and curvature tests, the two generic quantifiers, and the
Euclidean gradient-flow conclusion in one theorem. Projections onto
tangent and normal coordinates act on the actual sampled differences. -/

open Filter Topology Set MeasureTheory Module
noncomputable section
namespace Divergence.ReferenceGeneric
open ReferenceNetwork ReferenceFamily ReferenceRank ReferenceAnalytic
  ReferenceField ReferenceLocal ReferenceRectangle

variable {X T P Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [FiniteDimensional ℝ T] [MeasurableSpace T]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {N : ℕ}

abbrev Inputs (X : Type*) (N : ℕ) := Fin N → X

/-- Orthonormal coordinates on the two summands. The graph is
needed only near the reference point. -/
structure Splitting (N : ℕ) (P Y : Type*)
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  z : V N →L[ℝ] P
  n : V N →L[ℝ] Y
  Q : P → Y
  split : ∀ p q, ∃ y, z y = p ∧ n y = q
  orthogonal : ∀ y, ‖z y‖^2 + ‖n y‖^2 = ∑ i, (y i)^2

variable (g : T → X → ℝ) (x : Inputs X N) (t : T) (a : Splitting N P Y)

def diff (w : T) := sample g N (x,w) - sample g N (x,t)
def tangent (w : T) := a.z (diff g x t w)
def normalPart (w : T) := a.n (diff g x t w)
def k (y : V N) := coefficient a.Q (a.z y) (a.n y)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace T] [FiniteDimensional ℝ T] [MeasurableSpace T]
    [CompleteSpace P] [FiniteDimensional ℝ P] in
/-- The orthogonal splitting gives the original half sum of squared
errors on all N samples, for every finite parameter state. -/
theorem empirical_loss (y : V N) (w : State T) :
    ReferenceData.loss (tangent g x t a) (normalPart g x t a) (a.z y) (a.n y) w =
      (∑ i, (coeff w * (g (theta w) (x i) - g t (x i)) - y i)^2)/2 := by
  have eq := a.orthogonal (coeff w • diff g x t (theta w) - y)
  rw [map_sub,map_sub,map_smul,map_smul] at eq
  unfold ReferenceData.loss loc tangent normalPart
  rw [← add_div,eq]
  rfl

/-- External constant-rank coordinates, with the smooth extension of
the normal quotient across s = 0. Maximal rank, nonzero Hessian and
the curvature test are derived independently of these inputs. -/
structure Coordinates : Prop where
  ker : ∀ v, a.n v = 0 → v ∈ range (first (sample g N) x t)
  smooth : ContDiffAt ℝ 2 a.Q 0
  zero : a.Q 0 = 0
  firstZero : fderiv ℝ a.Q 0 = 0
  surj : Function.Surjective (fderiv ℝ (tangent g x t a) t)
  sectionU : ∃ lift : P → T, lift 0 = t ∧ ContinuousAt lift 0 ∧
      ∀ᶠ v in 𝓝 (0:P), tangent g x t a (lift v) = v
  graph : normalPart g x t a =ᶠ[𝓝 t] a.Q ∘ tangent g x t a
  ext : ∀ z₀, ReferenceExtension.Division a.Q z₀

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace T] [FiniteDimensional ℝ T] [CompleteSpace T] in
private theorem analytic {D : Set X}
    (ha : ∀ t x, x ∈ D → AnalyticAt ℝ (Function.uncurry g) (t,x))
    (hx : x ∈ domain D N) : AnalyticAt ℝ (sample g N) (x,t) := by
  apply analyticAt_pi_iff.mpr
  intro i
  let l : (Fin N → X) →L[ℝ] X := ContinuousLinearMap.proj i
  have h1 : AnalyticAt ℝ (fun z : (Fin N → X) × T => (z.2,z.1 i)) (x,t) :=
    analyticAt_snd.prod ((l.analyticAt _).comp analyticAt_fst)
  exact (ha t (x i) (hx i)).comp (f := fun z : (Fin N → X) × T => (z.2,z.1 i)) h1

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace T] [FiniteDimensional ℝ T] [CompleteSpace T] in
private theorem smooth {D : Set X} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ha : ∀ t x, x ∈ D → AnalyticAt ℝ (Function.uncurry g) (t,x))
    (hx : x ∈ domain D N) (l : V N →L[ℝ] F) :
    ContDiff ℝ 2 (fun u => l (diff g x t u)) := by
  have h : AnalyticOnNhd ℝ (fun u => sample g N (x,u)) univ :=
    fun u _ => (analytic g x u ha hx).comp (analyticAt_const.prod analyticAt_id)
  exact l.contDiff.comp (h.contDiff.sub contDiff_const)

set_option maxHeartbeats 850000 in
theorem fixed_network [ProperSpace (State T)]
    {μ : Measure (Inputs X N)} {ν : Measure T} {ρ : Measure (V N)} [SigmaFinite ρ]
    {D : Set X} (ho : IsOpen D) (hc : IsPreconnected D)
    (hμ : ZeroLaw μ (domain D N)) (hν : ZeroLaw ν univ) (hρ : ZeroLaw ρ univ)
    (ha : ∀ t x, x ∈ D → AnalyticAt ℝ (Function.uncurry g) (t,x))
    (b : T) (hinf : ¬ Module.Finite ℝ
      (Submodule.span ℝ (range fun t (x : D) => g t x.val - g b x.val)))
    (dim : finrank ℝ T < N)
    (flat : ∀ r < N, MaxRank (domain D N) (sample g N) r →
      FlatRule (domain D N) (fun x t => sample g N (x,t))
        (first (sample g N)) (second (sample g N)) r)
    (A : T → Inputs X N → Splitting N P Y)
    (localData : ∀ r < N, MaxRank (domain D N) (sample g N) r →
      ∀ t x, x ∈ domain D N → Curved (first (sample g N) x t) (second (sample g N) x t) r →
      Coordinates g x t (A t x) ∧
      ∀ y, ContinuousAt (fun p : Inputs X N × V N => k (A t p.1) p.2) (x,y)) :
    Generic ν univ (fun t => Generic (μ.prod ρ) (domain D N ×ˢ univ)
      (fun p => let a := A t p.1
                k a p.2 ≠ 0 ∧ Behavior (tangent g p.1 t a) (normalPart g p.1 t a)
                  (a.z p.2) (a.n p.2) (k a p.2))) := by
  obtain ⟨r,hr,hm,hgen⟩ := generic_network ho hc hμ hν g ha b hinf dim flat
  let good := fun t x => x ∈ domain D N ∧
    Curved (first (sample g N) x t) (second (sample g N) x t) r
  have hh : Generic ν univ (fun t => Generic μ (domain D N) (good t)) := by
    obtain ⟨U,ou,mu,hu⟩ := hgen
    refine ⟨U,ou,mu,fun t ht => ⟨mem_univ _,?_⟩⟩
    obtain ⟨_,B,ob,mb,hb⟩ := hu t ht
    exact ⟨B,ob,mb,fun x hx => ⟨(hb _ hx).1,hb _ hx⟩⟩
  have op : IsOpen (domain D N) := by
    rw [show domain D N = Set.pi univ (fun _ => D) by ext; simp [domain,Set.mem_pi]]
    exact isOpen_set_pi finite_univ (fun _ _ => ho)
  have data (t x) (h : good t x) := localData r hr hm t x h.1 h.2
  refine ReferenceJoint.labels (ρ := ρ)
    (R := fun t x y => k (A t x) y ≠ 0 ∧ Behavior (tangent g x t (A t x))
      (normalPart g x t (A t x)) ((A t x).z y) ((A t x).n y) (k (A t x) y))
    op hh (fun t p => k (A t p.1) p.2)
    (fun t x h => (data t x h).2) ?_ ?_
  · intro t x h
    let a := A t x
    have d := (data t x h).1
    exact ReferenceCurvature.targets hρ hm h.1 h.2 (analytic g x t ha h.1)
      a.z a.n d.ker a.split (tangent g x t a) (smooth g x t ha h.1 a.z).contDiffAt
      (by simp [tangent,diff]) a.Q d.smooth d.firstZero d.graph
  · intro t x y h hn
    let a := A t x
    have d := (data t x h).1
    exact ⟨hn,ReferenceLocal.divergence (u := tangent g x t a) (h := normalPart g x t a)
      (smooth g x t ha h.1 a.z) (smooth g x t ha h.1 a.n) d.smooth d.zero d.firstZero
      d.surj d.sectionU d.graph (ReferenceExtension.smooth (d.ext _) d.firstZero) hn⟩

end Divergence.ReferenceGeneric
