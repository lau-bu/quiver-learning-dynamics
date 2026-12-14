module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform estimates for the retraction in Theorem 2

An index a specifies a base point and a tangent direction of norm at
most one. The real parameter t is the step length before retraction.
The constants are chosen on the entire compact family of curves, before
choosing the sampling law or the step sizes.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace Divergence.Retraction

variable {α M : Type*} [TopologicalSpace α] [MetricSpace M]

/-- Regularity of the scalar loss and the speed along a family of curves.
The last inequality is the defining comparison of distance with path
length. No uniform bound on speed or acceleration is assumed. -/
structure Regular (base : α → M) (R : α → ℝ → M) (F : M → ℝ) (r : ℝ) : Prop where
  zero : ∀ a, R a 0 = base a
  smooth : ∀ a t, t ∈ Icc 0 r → ContDiffAt ℝ 2 (fun s => F (R a s)) t
  curvature : ContinuousOn (fun p : α × ℝ => deriv (deriv (fun s => F (R p.1 s))) p.2)
    (univ ×ˢ Icc 0 r)
  speed : ∃ v : α × ℝ → ℝ, ContinuousOn v (univ ×ˢ Icc 0 r) ∧
      ∀ a t, t ∈ Icc 0 r → ENNReal.ofReal (dist (R a t) (R a 0)) ≤
        ∫⁻ s in Icc 0 t, ENNReal.ofReal (v (a, s))

/-- Two applications of the real mean-value inequality produce the factor 1/2. -/
private theorem quadratic (f : ℝ → ℝ) (r L : ℝ)
    (hf : ∀ t ∈ Icc 0 r, ContDiffAt ℝ 2 f t)
    (hb : ∀ t ∈ Icc 0 r, deriv (deriv f) t ≤ L) :
    ∀ t ∈ Icc 0 r, f t ≤ f 0 + t * deriv f 0 + L * t ^ 2 / 2 := by
  have h1 (t) (ht : t ∈ Icc 0 r) : DifferentiableAt ℝ f t :=
    (hf t ht).differentiableAt (by decide)
  have h2 (t) (ht : t ∈ Icc 0 r) : DifferentiableAt ℝ (deriv f) t :=
    ((hf t ht).derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
  have upper : ∀ ⦃t⦄, t ∈ Icc 0 r → deriv f t ≤ deriv f 0 + L * t := by
    refine image_le_of_deriv_right_le_deriv_boundary (f := deriv f)
      (f' := deriv (deriv f)) (B := fun t => deriv f 0 + L * t) (B' := fun _ => L)
      (a := 0) (b := r) ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun t ht => (h2 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h2 t (Ico_subset_Icc_self ht)).hasDerivAt.hasDerivWithinAt
    · simp
    · fun_prop
    · intro t _
      have hd : HasDerivAt (fun s => deriv f 0 + L * s) L t := by
        simpa using (((hasDerivAt_id' t).const_mul L).const_add (deriv f 0))
      exact hd.hasDerivWithinAt
    · exact fun t ht => hb t (Ico_subset_Icc_self ht)
  have bd (t : ℝ) : HasDerivAt (fun s => f 0 + s * deriv f 0 + L * s ^ 2 / 2)
      (deriv f 0 + L * t) t := by
    have a := ((hasDerivAt_id' t).mul_const (deriv f 0)).const_add (f 0)
    have b := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul L).mul_const (2:ℝ)⁻¹
    convert! a.add b using 1
    · funext s
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    · ring
  intro t ht
  apply image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := r)
    (f' := deriv f) (B' := fun s => deriv f 0 + L * s) _ _ _ _ _ _ ht
  · exact fun s hs => (h1 s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (h1 s (Ico_subset_Icc_self hs)).hasDerivAt.hasDerivWithinAt
  · simp
  · exact fun s _ => (bd s).continuousAt.continuousWithinAt
  · exact fun s _ => (bd s).hasDerivWithinAt
  · exact fun s hs => upper (Ico_subset_Icc_self hs)

/-- A single quadratic bound on loss and a single linear bound on distance
work simultaneously over all allowed directions and all step lengths. -/
theorem uniform [CompactSpace α] {base : α → M} {R : α → ℝ → M}
    {F : M → ℝ} {r : ℝ} (h : Regular base R F r) :
    ∃ L ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ a t, t ∈ Icc 0 r →
      F (R a t) ≤ F (base a) + t * deriv (fun s => F (R a s)) 0 + L * t ^ 2 / 2 ∧
        dist (R a t) (base a) ≤ C * t := by
  obtain ⟨v, hv, hlen⟩ := h.speed
  have hc : IsCompact ((univ : Set α) ×ˢ Icc 0 r) := isCompact_univ.prod isCompact_Icc
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuousOn h.curvature
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hv
  refine ⟨|L|, abs_nonneg _, |C|, abs_nonneg _, fun a t ht => ?_⟩
  rw [← h.zero a]
  constructor
  · refine quadratic (fun s => F (R a s)) r |L| (h.smooth a) ?_ t ht
    intro s hs
    exact (le_abs_self _).trans ((hL (a, s) ⟨mem_univ _, hs⟩).trans (le_abs_self L))
  · apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg _) ht.1)).mp
    apply (hlen a t ht).trans
    calc
      _ ≤ ∫⁻ _s in Icc 0 t, ENNReal.ofReal |C| := by
        apply setLIntegral_mono' measurableSet_Icc
        intro s hs
        have hv' := hC (a, s) ⟨mem_univ _, hs.1, hs.2.trans ht.2⟩
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hv'.trans (le_abs_self C)))
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_mul (abs_nonneg _)]

end Divergence.Retraction
