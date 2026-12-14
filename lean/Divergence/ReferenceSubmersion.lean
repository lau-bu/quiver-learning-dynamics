import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Linear

/-! An analytic submersion straightened by a local inverse. The
derivative of the coordinate change at the base point is the identity.
The auxiliary fibre theorem integrates zero derivatives along short
segments parallel to the kernel. -/

open Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace Divergence.ReferenceSubmersion
variable {T P V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem inverse [CompleteSpace T] {f : T → T} {x : T} (ha : AnalyticAt ℝ f x)
    (hf : HasFDerivAt f (ContinuousLinearMap.id ℝ T) x) (hz : f x = 0) :
    ∃ l : T → T, AnalyticAt ℝ l 0 ∧ l 0 = x ∧
      (∀ᶠ y in 𝓝 x, l (f y) = y) ∧ ∀ᶠ y in 𝓝 (0:T), f (l y) = y := by
  have hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ T).toContinuousLinearMap x := hf
  have hc : ContDiffAt ℝ ω f x := ha.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have hh := hc.hasStrictFDerivAt' hd hn
  rw [← hz]
  exact ⟨hc.localInverse hd hn,(hc.to_localInverse hd hn).analyticAt,
    hc.localInverse_apply_image hd hn,hh.eventually_left_inverse,hh.eventually_right_inverse⟩

/-- In the new coordinates u is exactly the linear map A, with a
continuous linear section J. -/
theorem straighten [CompleteSpace T] {u : T → P} {x : T} (ha : AnalyticAt ℝ u x)
    (hz : u x = 0) (A : T →L[ℝ] P) (hu : HasFDerivAt u A x)
    (J : P →L[ℝ] T) (hj : ∀ p, A (J p) = p) :
    ∃ (f l : T → T), ContinuousAt f x ∧ f x = 0 ∧ AnalyticAt ℝ l 0 ∧ l 0 = x ∧
      (∀ᶠ y in 𝓝 x, l (f y) = y) ∧ (∀ y, A (f y) = u y) ∧
      ∀ᶠ v in 𝓝 (0:T), u (l v) = A v := by
  let f := fun y => y-x + J (u y - A (y-x))
  have hf : AnalyticAt ℝ f x := by
    have h : AnalyticAt ℝ (fun y => y-x) x := analyticAt_id.sub analyticAt_const
    exact h.add ((J.analyticAt _).comp (ha.sub ((A.analyticAt _).comp h)))
  have h0 : f x = 0 := by simp [f,hz]
  have df : HasFDerivAt f (ContinuousLinearMap.id ℝ T) x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x
    have d := h.add (J.hasFDerivAt.comp x (hu.sub (A.hasFDerivAt.comp x h)))
    simpa only [ContinuousLinearMap.comp_id,sub_self,ContinuousLinearMap.comp_zero,add_zero]
      using! d
  have he (y) : A (f y) = u y := by simp [f,map_add,hj]
  obtain ⟨l,hl,hl0,left,right⟩ := inverse hf df h0
  refine ⟨f,l,hf.continuousAt,h0,hl,hl0,left,he,?_⟩
  filter_upwards [right] with y hy
  rw [← he,hy]

/-- If the derivatives vanish on ker A near zero, the function takes
the same value on y and on the section J(Ay). -/
theorem fibres (A : T →L[ℝ] P) (J : P →L[ℝ] T) (hj : ∀ p, A (J p) = p)
    {F : T → V}
    (h : ∀ᶠ x in 𝓝 (0:T), DifferentiableAt ℝ F x ∧
      ∀ v, A v = 0 → fderiv ℝ F x v = 0) :
    ∀ᶠ y in 𝓝 (0:T), F y = F (J (A y)) := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h
  have hn := ball_mem_nhds (0:T) hr
  have ht : Tendsto (fun y => J (A y)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply,map_zero] using! (J.continuous.comp A.continuous).continuousAt (x := (0:T)) |>.tendsto
  filter_upwards [hn,ht.eventually (eventually_mem_set.mpr hn)] with y hy hz
  let z := J (A y)
  let f := fun s : ℝ => y + s • (z-y)
  have mem (s) (hs : s ∈ Icc (0:ℝ) 1) : f s ∈ ball (0:T) r := by
    have e : f s = (1-s) • y + s • z := by
      simp only [f,sub_smul,smul_sub,one_smul]
      abel
    rw [e]
    exact convex_ball (0:T) r hy hz (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)
  have hder (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt (F ∘ f) 0 s := by
    have df : HasDerivAt f (z-y) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (z-y)).const_add y
    obtain ⟨hf,hv⟩ := hh (mem s hs)
    have d := hf.hasFDerivAt.comp_hasDerivAt s df
    rw [hv _ (by simp [z,hj])] at d
    exact d
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F ∘ f)
    (f' := fun _ => 0) (C := (0:ℝ)) (fun s hs => (hder s hs).hasDerivWithinAt)
    (fun _ _ => (norm_zero).le) (convex_Icc 0 1) (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one)
  simpa [f,z,sub_eq_zero] using e

end Divergence.ReferenceSubmersion
