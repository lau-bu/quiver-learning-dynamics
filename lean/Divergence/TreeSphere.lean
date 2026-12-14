import Divergence.TreeGeneric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Realization of the face and its variations.
The space C parametrizes the descendant frames. X and L give respectively
the target and activated child coefficients, both linear in the root arrows. -/

open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.TreeSphere
open Divergence.Tree Divergence.TreeGeneric

variable {W G H C : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace C]

abbrev Face (W G C : Type*) [NormedAddCommGroup W] [NormedAddCommGroup G] :=
  {p : W × G | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} × C



variable (X L : C → W →L[ℝ] H) (cx : Continuous X) (cl : Continuous L)

def data (X L : C → W →L[ℝ] H) (cx : Continuous X) (cl : Continuous L) :
    Data (Face W G C) G H where
  x p := X p.2 p.1.val.1
  g p := p.1.val.2
  penalty p := ‖X p.2 p.1.val.1 - L p.2 p.1.val.1‖ ^ 2
  cx := by fun_prop
  cg := by fun_prop
  cp := by fun_prop
  nonneg _ := sq_nonneg _
  unit p := by
    have e : ‖p.1.val.1‖ ^ 2 + ‖p.1.val.2‖ ^ 2 = 1 := p.1.property
    nlinarith [sq_nonneg ‖p.1.val.1‖]

theorem variations [Nontrivial G] [Nonempty C] :
    Variations (data (G := G) X L cx cl) := by
  classical
  constructor
  · obtain ⟨b,hb⟩ := exists_ne (0:G)
    let v := (‖b‖⁻¹ : ℝ) • b
    have h : ‖v‖ = 1 := by
      simp [v,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]
    refine ⟨(⟨(0,v),by simp [h]⟩,Classical.arbitrary C),?_,?_,?_⟩
    · exact norm_ne_zero_iff.mp (by change ‖v‖ ≠ 0; rw [h]; norm_num)
    · exact map_zero _
    · simp [data]
  rintro ⟨⟨⟨u,g⟩,hu⟩,c⟩ hg v
  change g = 0 at hg
  subst g
  change ‖u‖ ^ 2 + ‖(0 : G)‖ ^ 2 = 1 at hu
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at hu
  let r (t : ℝ) := 1 - t * t * ‖v‖^2
  let a (t : ℝ) := Real.sqrt (r t)
  have eq (t : ℝ) (h : 0 ≤ r t) : ‖a t • u‖^2 + ‖t • v‖^2 = 1 := by
    rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,hu,show a t ^ 2 = r t from Real.sq_sqrt h]
    unfold r
    ring
  let path (t : ℝ) : Face W G C :=
    if h : 0 ≤ r t then (⟨(a t • u,t • v),eq t h⟩,c) else (⟨(u,0),by simpa using hu⟩,c)
  have it := hasDerivAt_id' (0:ℝ)
  have dr : HasDerivAt r 0 0 := by simpa [r] using ((it.fun_mul it).mul_const (‖v‖^2)).const_sub 1
  have da : HasDerivAt a 0 0 := by
    simpa [a,r] using dr.sqrt (by simp [r])
  have h : ∀ᶠ t in 𝓝 0, 0 ≤ r t :=
    (dr.continuousAt.eventually (lt_mem_nhds (show 0 < r 0 by simp [r]))).mono fun _ z => z.le
  refine ⟨path,?_,?_,?_,?_⟩
  · simp [path,r,a]
  · apply (show HasDerivAt (fun t : ℝ => t • v) v 0 by simpa using it.smul_const v).congr_of_eventuallyEq
    filter_upwards [h] with t ht using by simp [path,data,ht]
  · apply (show HasDerivAt (fun t => a t • X c u) 0 0 by
      simpa using da.smul_const (X c u)).congr_of_eventuallyEq
    filter_upwards [h] with t ht using by simp [path,data,ht]
  · apply (show HasDerivAt (fun t => r t * ‖X c u - L c u‖^2) 0 0 by
      simpa using dr.mul_const (‖X c u - L c u‖^2)).congr_of_eventuallyEq
    filter_upwards [h] with t ht
    simp only [path,dif_pos ht,data,map_smul,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,show a t ^ 2 = r t from Real.sq_sqrt ht]

theorem normal (x h : H) (p : ℝ) :
    HasDerivAt (fun t : ℝ => ‖Real.sqrt (1-t*t) • x + t • h‖^2 - (1-t*t)*p)
      (2 * ⟪x,h⟫) 0 := by
  have it := hasDerivAt_id' (0:ℝ)
  have dr : HasDerivAt (fun t : ℝ => 1 - t*t) 0 0 := by simpa using (it.fun_mul it).const_sub 1
  have d : HasDerivAt (fun t : ℝ => Real.sqrt (1-t*t) • x + t • h) h 0 := by
    simpa using ((dr.sqrt (by norm_num)).smul_const x).fun_add (it.smul_const h)
  simpa [real_inner_self_eq_norm_sq,real_inner_comm x,two_mul] using
    (d.inner ℝ d).fun_sub (dr.mul_const p)

end Divergence.TreeSphere
