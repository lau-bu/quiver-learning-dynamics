import Divergence.ReferenceSection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Second derivatives along a parametrization. The first chain rule
is differentiated as a local equality of functions. -/

open Set Filter Topology Metric
noncomputable section
namespace Divergence.ReferenceSecond

variable {T W Y : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Hess (f : T → W) (x : T) := fderiv ℝ (fderiv ℝ f) x

theorem congr {x : T} {f g : T → W} (h : f =ᶠ[𝓝 x] g) : Hess f x = Hess g x :=
  (h.fderiv (𝕜 := ℝ)).fderiv_eq

theorem chain [CompleteSpace W] [CompleteSpace Y] {x : T} {f : T → W} {g : W → Y}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g (f x)) (v w : T) :
    Hess (g ∘ f) x v w =
      fderiv ℝ g (f x) (Hess f x v w) +
      Hess g (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have eq : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x]
      fun a => (fderiv ℝ g (f a)).comp (fderiv ℝ f a) := by
    filter_upwards [hf.eventually_analyticAt,hf.continuousAt.eventually hg.eventually_analyticAt]
      with a af ag
    exact (ag.differentiableAt.hasFDerivAt.comp a af.differentiableAt.hasFDerivAt).fderiv
  have d := (hg.fderiv.differentiableAt.hasFDerivAt.comp x
    hf.differentiableAt.hasFDerivAt).clm_comp hf.fderiv.differentiableAt.hasFDerivAt
  unfold Hess
  rw [(d.congr_of_eventuallyEq eq).fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply]
  rfl

theorem project [CompleteSpace W] {x : T} {f : T → W} (hf : AnalyticAt ℝ f x)
    (A : W →L[ℝ] Y) (b : W) (v w : T) :
    Hess (fun a => A (f a-b)) x v w = A (Hess f x v w) := by
  have eq : fderiv ℝ (fun a => A (f a-b)) =ᶠ[𝓝 x]
      fun a => A.comp (fderiv ℝ f a) := by
    filter_upwards [hf.eventually_analyticAt] with a af
    exact (A.hasFDerivAt.comp a (af.differentiableAt.hasFDerivAt.sub_const b)).fderiv
  have d := (hasFDerivAt_const (𝕜 := ℝ) A x).clm_comp hf.fderiv.differentiableAt.hasFDerivAt
  unfold Hess
  rw [(d.congr_of_eventuallyEq eq).fderiv]
  simp

theorem affine (A : T →L[ℝ] W) (b : W) (x : T) :
    Hess (fun t => b + A t) x = 0 := by
  have e : fderiv ℝ (fun t => b+A t) = fun _ => A := funext fun t =>
    (A.hasFDerivAt.const_add b).fderiv
  unfold Hess
  rw [e]
  exact (hasFDerivAt_const A x).fderiv

theorem partial_second [CompleteSpace T] [CompleteSpace W] [CompleteSpace Y]
    {H : T × W → Y} {a : T} {x : W} (ha : AnalyticAt ℝ H (a,x)) (v w : W) :
    Hess (fun y => H (a,y)) x v w = Hess H (a,x) (0,v) (0,w) := by
  let f := fun y : W => ((a,0) : T × W) + ContinuousLinearMap.inr ℝ T W y
  have e : f = fun y => (a,y) := by ext <;> simp [f]
  have hf : AnalyticAt ℝ f x := analyticAt_const.add ((ContinuousLinearMap.inr ℝ T W).analyticAt x)
  have hu : AnalyticAt ℝ H (f x) := by rw [e]; exact ha
  have df : fderiv ℝ f x = ContinuousLinearMap.inr ℝ T W :=
    ((ContinuousLinearMap.inr ℝ T W).hasFDerivAt.const_add _).fderiv
  have h := chain hf hu v w
  rw [show Hess f x = 0 from affine _ _ _,df,e] at h
  simpa only [zero_apply,map_zero,zero_add] using! h

theorem local_constant {f : T → W} {x : T}
    (h : ∀ᶠ a in 𝓝 x, HasFDerivAt (𝕜 := ℝ) f 0 a) :
    ∀ᶠ a in 𝓝 x, f a = f x := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds x hr] with a ha
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
    (fun _ hy => (hb hy).differentiableAt.differentiableWithinAt)
    (fun _ hy => (hb hy).fderiv) ha (mem_ball_self hr)

theorem locally_affine [CompleteSpace W] {f : T → W} {x : T}
    (ha : AnalyticAt ℝ f x) (h : ∀ᶠ a in 𝓝 x, Hess f a = 0) :
    ∀ᶠ a in 𝓝 x, f a - f x = fderiv ℝ f x (a-x) := by
  have dh : ∀ᶠ a in 𝓝 x, HasFDerivAt (𝕜 := ℝ) (fderiv ℝ f) 0 a := by
    filter_upwards [ha.eventually_analyticAt,h] with a aa hh
    rw [← hh]
    exact aa.fderiv.differentiableAt.hasFDerivAt
  have d : ∀ᶠ a in 𝓝 x, HasFDerivAt (𝕜 := ℝ) (fun a => f a - fderiv ℝ f x a) 0 a := by
    filter_upwards [ha.eventually_analyticAt,local_constant dh] with a aa hh
    have hd := aa.differentiableAt.hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
    rw [hh,sub_self] at hd
    exact hd
  filter_upwards [local_constant d] with a he
  rw [map_sub]
  change f a - fderiv ℝ f x a = f x - fderiv ℝ f x x at he
  calc
    _ = (f a - fderiv ℝ f x a) + (fderiv ℝ f x a - f x) := by abel
    _ = _ := by rw [he]; abel

end Divergence.ReferenceSecond
