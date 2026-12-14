import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Normed.Module.FiniteDimension


/-! A density theorem for ordinary Euclidean submersions.
At each regular point choose a right inverse L of Df. The square map
(x,u) ↦ (x + L u, f x) has invertible derivative. Its local inverse
preserves null sets by the finite-dimensional Jacobian theorem. This
argument avoids choosing a measurable family of complementary spaces. -/
open Set Topology Filter MeasureTheory
open scoped ContDiff
noncomputable section
namespace Divergence.ProjectionSubmersion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
theorem square {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hs : Function.Surjective (fderiv ℝ f x)) (u : F) :
    ∃ (g : E × F → E × F) (e : (E × F) ≃L[ℝ] (E × F)),
      (∀ p, (g p).2 = f p.1) ∧ ContDiffAt ℝ 2 g (x,u) ∧
        HasFDerivAt g e.toContinuousLinearMap (x,u) := by
  let D := fderiv ℝ f x
  obtain ⟨L,hl⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hL (v : F) : D (L v) = v := congrArg (fun R : F →L[ℝ] F => R v) hl
  let a := ContinuousLinearMap.fst ℝ E F
  let b := ContinuousLinearMap.snd ℝ E F
  let A := a + L.comp b
  let R := A.prod (D.comp a)
  have surj : Function.Surjective R := by
    rintro ⟨y,v⟩
    refine ⟨(y - L (D y - v), D y - v),?_⟩
    change (y - L (D y - v) + L (D y - v), D (y - L (D y - v))) = (y,v)
    rw [sub_add_cancel,map_sub,hL,sub_sub_cancel]
  let e := (LinearEquiv.ofBijective R.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩).toContinuousLinearEquiv
  have h1 : HasFDerivAt f D (a (x,u)) := (hf.differentiableAt (by decide)).hasFDerivAt
  have h2 : ContDiffAt ℝ 2 f (a (x,u)) := hf
  exact ⟨fun p => (A p,f (a p)),e,fun _ => rfl,
    A.contDiff.contDiffAt.prodMk (h2.comp _ a.contDiff.contDiffAt),
    A.hasFDerivAt.prodMk (h1.comp _ a.hasFDerivAt)⟩

/-- Pulling an almost-sure statement back through any map smooth
with surjective differential at the points under consideration.
No measurability assumption on the null exceptional set is needed. -/
theorem pull (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    {P : F → Prop} (h : ∀ᵐ y ∂ν, P y) (f : E → F) :
    ∀ᵐ x ∂μ, ContDiffAt ℝ 2 f x → Function.Surjective (fderiv ℝ f x) → P (f x) := by
  let R := fun x => ContDiffAt ℝ 2 f x ∧ Function.Surjective (fderiv ℝ f x)
  let N := {p : E × F | ¬ P p.2}
  have hn : (μ.prod ν) N = 0 := ae_iff.mp (Measure.quasiMeasurePreserving_snd.ae h)
  let S := {p : E × F | R p.1 ∧ ¬ P (f p.1)}
  have hs : (μ.prod ν) S = 0 := by
    apply measure_null_of_locally_null
    rintro ⟨x,u⟩ ⟨⟨hx,hs⟩,_⟩
    obtain ⟨g,e,he,hg,hd⟩ := square hx hs u
    have hnz : (2 : WithTop ℕ∞) ≠ 0 := by decide
    have : CompleteSpace (E × F) := FiniteDimensional.complete ℝ (E × F)
    let k := hg.localInverse (f' := e) hd hnz
    have hk : ContDiffAt ℝ 2 k (g (x,u)) := hg.to_localInverse (f' := e) hd hnz
    let U := {p : E × F | ContDiffAt ℝ 2 k p}
    have hu : U ∈ 𝓝 (g (x,u)) := hk.eventually (by decide)
    have hu' : DifferentiableOn ℝ k (N ∩ U) :=
      fun p hp => (show ContDiffAt ℝ 2 k p from hp.2).differentiableAt hnz |>.differentiableWithinAt
    refine ⟨k '' (N ∩ U),?_,addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      hu' (measure_mono_null inter_subset_left hn)⟩
    have hd' : HasStrictFDerivAt g e.toContinuousLinearMap (x,u) :=
      (hg.hasStrictFDerivAt hnz).congr_fderiv hd.fderiv
    have hi : ∀ᶠ p in 𝓝 (x,u), k (g p) = p := hd'.eventually_left_inverse
    filter_upwards [self_mem_nhdsWithin,hi.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (hg.continuousAt.preimage_mem_nhds hu)] with p hp hp' hp''
    exact ⟨g p,⟨show ¬ P (g p).2 by rw [he]; exact hp.2,hp''⟩,hp'⟩
  have ha : ∀ᵐ p ∂(μ.prod ν), p ∉ S := by simpa [ae_iff] using hs
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with x hx hf hs'
  exact Classical.byContradiction fun hn' => hx.exists.choose_spec ⟨⟨hf,hs'⟩,hn'⟩

end Divergence.ProjectionSubmersion
