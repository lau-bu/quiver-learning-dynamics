import Divergence.ReferenceEvaluation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-! Generic rank and curvature tests. The real analytic zero-set theorem
is the external result of Mityagin, required only on the actual open
domains. The analytic tests and their nonzero witnesses are separate. -/

open MeasureTheory Filter Set Matrix Module Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceAnalytic
variable {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasurableSpace T]

/-- The zero-set theorem on one connected open domain. -/
def ZeroLaw (μ : Measure X) (S : Set X) :=
  ∀ f : X → ℝ, AnalyticOnNhd ℝ f S → (∃ x ∈ S, f x ≠ 0) →
    ∀ᵐ x ∂μ, x ∈ S → f x ≠ 0

/-- A property holding on a relatively full, open subset of S.
For Lebesgue measure this subset is automatically dense in S. -/
def Generic (μ : Measure X) (S : Set X) (p : X → Prop) :=
  ∃ A : Set X, IsOpen A ∧ (∀ᵐ x ∂μ, x ∈ S → x ∈ A) ∧ ∀ x ∈ A, x ∈ S ∧ p x

theorem test {μ : Measure X} {S : Set X} (ho : IsOpen S) (h : ZeroLaw μ S)
    {f : X → ℝ} (ha : AnalyticOnNhd ℝ f S) {x} (hx : x ∈ S) (hn : f x ≠ 0)
    {p : X → Prop} (imp : ∀ x ∈ S, f x ≠ 0 → p x) : Generic μ S p := by
  refine ⟨S ∩ {x | f x ≠ 0},?_,?_,fun x h => ⟨h.1,imp _ h.1 h.2⟩⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (ho.mem_nhds hy.1) ((ha y hy.1).continuousAt.preimage_mem_nhds
      ((isOpen_ne_fun continuous_id (continuous_const (y := (0:ℝ)))).mem_nhds hy.2))
  · exact (h f ha ⟨x,hx,hn⟩).mono fun y hy hS => ⟨hS,hy hS⟩

omit [MeasurableSpace X] in
theorem det {I : Type*} [Fintype I] [DecidableEq I] {A : X → Matrix I I ℝ}
    {x} (h : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) :
    AnalyticAt ℝ (fun y => (A y).det) x := by
  simp_rw [det_apply']
  rw [show (fun y => ∑ σ : Equiv.Perm I, (↑↑(Equiv.Perm.sign σ) : ℝ) *
      ∏ i, A y (σ i) i) = ∑ σ : Equiv.Perm I, fun y => (↑↑(Equiv.Perm.sign σ) : ℝ) *
      ∏ i, A y (σ i) i by ext; simp only [Finset.sum_apply]]
  exact Finset.analyticAt_sum _ fun _ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ => h _ _)

/-- A single analytic witness propagates first in the reference and
then in the sample, in precisely that order. -/
theorem nested {μ : Measure X} {ν : Measure T} {S : Set X} (ho : IsOpen S)
    (hμ : ZeroLaw μ S) (hν : ZeroLaw ν univ)
    (f : X → T → ℝ) (h1 : ∀ x ∈ S, AnalyticOnNhd ℝ (f x) univ)
    (h2 : ∀ t, AnalyticOnNhd ℝ (fun x => f x t) S)
    {x t} (hx : x ∈ S) (hn : f x t ≠ 0)
    {p : T → X → Prop} (imp : ∀ t x, x ∈ S → f x t ≠ 0 → p t x) :
    Generic ν univ (fun t => Generic μ S (p t)) :=
  test isOpen_univ hν (h1 _ hx) (mem_univ t) hn fun u _ hu =>
    test ho hμ (h2 u) hx hu (imp u)

variable {Y P Q : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- The curvature coefficient as a cubic in the target. The maps z,b
are the two components of the orthogonal splitting. -/
def curvature (z : Y →L[ℝ] P) (b : Y →L[ℝ] Q) (B : P →L[ℝ] P →L[ℝ] Q) (y : Y) :=
  -⟪b y,B (z y) (z y)⟫/2

theorem targets {ρ : Measure Y} (hρ : ZeroLaw ρ univ)
    (z : Y →L[ℝ] P) (b : Y →L[ℝ] Q) (B : P →L[ℝ] P →L[ℝ] Q)
    (split : ∀ p q, ∃ y, z y = p ∧ b y = q)
    (symm : ∀ p q, B p q = B q p) (hn : B ≠ 0) :
    Generic ρ univ (fun y => curvature z b B y ≠ 0) := by
  have hh : ∃ p, B p p ≠ 0 := by
    by_contra! he
    apply hn
    ext p q
    have eq := he (p+q)
    simp only [map_add,_root_.add_apply,he,zero_add,add_zero,symm q p] at eq
    rw [← two_smul ℝ] at eq
    exact (smul_eq_zero.mp eq).resolve_left (by norm_num)
  obtain ⟨p,hp⟩ := hh
  obtain ⟨y,hz,hb⟩ := split p (B p p)
  refine test isOpen_univ hρ (f := curvature z b B) ?_ (mem_univ y) ?_ (fun _ _ h => h)
  · intro x _
    have hzz := (B.analyticAt_bilinear _).comp ((z.analyticAt x).prod (z.analyticAt x))
    have h := ((innerSL ℝ (E := Q)).analyticAt_bilinear _).comp
      ((b.analyticAt x).prod hzz)
    unfold curvature
    simp_rw [div_eq_mul_inv]
    exact h.neg.mul analyticAt_const
  · unfold curvature
    rw [hz,hb]
    exact div_ne_zero (neg_ne_zero.mpr (mt inner_self_eq_zero.mp hp)) (by norm_num)

end Divergence.ReferenceAnalytic
