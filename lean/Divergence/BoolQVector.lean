import Divergence.BoolQBounded
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Lift the child circle to the real angle and write the projected
root equations in three ambient coordinates. The root stays on the
unit sphere because its squared norm minus one solves a homogeneous
scalar equation. -/
open Real Set
noncomputable section
namespace Divergence.BoolQVector
open BoolQAngular BoolQCompact
open BoolQBoth (Model)

variable (c : Arc)

def Q (x : Model) := radial c x.1 x.2.1 x.2.2.1 x.2.2.2

def vector (x : Model) : Model :=
  (angular c x.1 x.2.1 x.2.2.1 x.2.2.2,
   (first c x.1 x.2.1 x.2.2.1 x.2.2.2 - x.2.1 * Q c x)/2,
   (second c x.1 x.2.1 x.2.2.1 x.2.2.2 - x.2.2.1 * Q c x)/2,
   (third c x.1 x.2.1 x.2.2.1 x.2.2.2 - x.2.2.2 * Q c x)/2)

def sphere : Set Model := {x | x.2.1^2 + x.2.2.1^2 + x.2.2.2^2 = 1}

theorem smooth_b (arc : ∀ u, HasDerivAt c.m (2*c.b u) u) (h : ContDiff ℝ 2 c.m) :
    ContDiff ℝ 1 c.b := by
  have h1 : ContDiff ℝ (1+1) c.m := h
  have e : c.b = fun u => deriv c.m u / 2 := by
    funext u
    rw [(arc u).deriv]
    ring
  rw [e]
  exact h1.deriv'.div_const _

theorem periodic_b (arc : ∀ u, HasDerivAt c.m (2*c.b u) u)
    (per : Function.Periodic c.m (2*π)) : Function.Periodic c.b (2*π) := by
  intro u
  have hh := (arc (u+2*π)).comp u ((hasDerivAt_id' u).add_const (2*π))
  have e : c.m ∘ (fun x => x + 2*π) = c.m := funext per
  rw [e,mul_one] at hh
  linarith only [hh.unique (arc u)]

theorem smooth_Q (hm : ContDiff ℝ 1 c.m) : ContDiff ℝ 1 (Q c) := by
  unfold Q radial first second third k g
  fun_prop

theorem smooth (arc : ∀ u, HasDerivAt c.m (2*c.b u) u) (h : ContDiff ℝ 2 c.m) :
    ContDiff ℝ 1 (vector c) := by
  have hm : ContDiff ℝ 1 c.m := h.of_le (by decide)
  have hb := smooth_b c arc h
  have hq := smooth_Q c hm
  unfold vector angular dk dg first second third k g
  fun_prop (disch := intros; positivity)

/-- Subtracting integer multiples of a full turn puts the model in a
fixed compact box while preserving the field everywhere. -/
theorem cover (arc : ∀ u, HasDerivAt c.m (2*c.b u) u)
    (per : Function.Periodic c.m (2*π)) :
    ∃ K : Set Model, IsCompact K ∧ ∀ x ∈ sphere, GlobalODE.Covered (vector c) K x := by
  refine ⟨Icc (0,-1,-1,-1) (2*π,1,1,1),isCompact_Icc,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := (existsUnique_sub_zsmul_mem_Ico
    (show 0 < (2:ℝ)*π by positivity) x.1 0).exists
  refine ⟨(n • (2*π),0,0,0),?_,?_⟩
  · obtain ⟨a,b,d,e,f,g'⟩ := BoolQBounded.bounds
      (show x.2.1^2+x.2.2.1^2+x.2.2.2^2 = 1 from hx)
    simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,Prod.le_def,mem_Icc]
    exact ⟨⟨hn.1,a,b,d⟩,⟨by simpa using hn.2.le,e,f,g'⟩⟩
  · intro y
    simp only [vector,angular,Q,radial,first,second,third,k,g,dk,dg,Prod.fst_add,
      Prod.snd_add,add_zero,per.zsmul n y.1,(periodic_b c arc per).zsmul n y.1,
      sin_periodic.zsmul n y.1,cos_periodic.zsmul n y.1]

def error (x : Model) := x.2.1^2+x.2.2.1^2+x.2.2.2^2 - 1

private theorem scalar {θ : ℝ → Model} {η t : ℝ}
    (ht : HasDerivAt θ (η • vector c (θ t)) t) :
    HasDerivAt (fun u => error (θ u)) ((-η * Q c (θ t))*error (θ t)) t := by
  have ha : HasDerivAt (fun u => (θ u).2.1) (η • vector c (θ t)).2.1 t := ht.snd.fst
  have hb : HasDerivAt (fun u => (θ u).2.2.1) (η • vector c (θ t)).2.2.1 t := ht.snd.snd.fst
  have hd : HasDerivAt (fun u => (θ u).2.2.2) (η • vector c (θ t)).2.2.2 t := ht.snd.snd.snd
  have d := (((ha.pow 2).fun_add (hb.pow 2)).fun_add (hd.pow 2)).sub_const 1
  convert! d using 1
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,vector,error,Q,radial,
    Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem invariant (hm : ContDiff ℝ 1 c.m) :
    PeriodicFlow.Invariant (vector c) sphere := by
  rintro η x hx T hT θ ⟨init,sol⟩
  let f := fun t => error (θ t)
  let m := fun t => -η * Q c (θ t)
  have ds : ∀ t ∈ Icc 0 T, HasDerivAt f (m t*f t) t := fun t ht => scalar c (sol t ht)
  have co : ContinuousOn θ (Icc 0 T) := fun t ht => (sol t ht).continuousAt.continuousWithinAt
  have cm : ContinuousOn m (Icc 0 T) :=
    continuousOn_const.mul ((smooth_Q c hm).continuous.comp_continuousOn co)
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn cm.norm).bddAbove
  have fs : f 0 = 0 := by unfold f error; rw [init]; exact sub_eq_zero.mpr hx
  refine sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := f) (f' := fun t => m t*f t) (K := K)
    (fun t ht => (ds t ht).continuousAt.continuousWithinAt)
    (fun t ht => (ds t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    fs ?_ T (right_mem_Icc.mpr hT))
  intro t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK ⟨t,Ico_subset_Icc_self ht,rfl⟩) (norm_nonneg _)

end Divergence.BoolQVector
