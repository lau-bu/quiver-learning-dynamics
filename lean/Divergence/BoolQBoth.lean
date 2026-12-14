import Divergence.BoolQFlow
import Divergence.BoolQCompact

/-! Corollary 9. Both trajectories are expressed in the same normalized
coordinates, so that the numerical slope at a limit is taken along
a unit-speed great circle of the root sphere. -/
open Set Filter Topology Real
noncomputable section
namespace Divergence.BoolQBoth
open BoolQ BoolQAngular BoolQCompact BoolQGradient
open Divergence.BoolQEuclidean (E)

abbrev Model := ℝ × ℝ × ℝ × ℝ

def model (x : E) : Model :=
  let d := BoolQFlow.pivot x
  (arctan (x 0),d*x 1*√(1+(x 0)^2),d*x 2,d)

variable (q : Profile) (c : Arc) (same : Compatible c q)

include same in
theorem lower (z : ℝ) (hz : 0.70 ≤ z) : 0.55*(1+z^2) ≤ q.M z := by
  have e : arctan z ∈ Icc left right := by
    refine ⟨arctan_mono (by linarith : 0.09 ≤ z),?_⟩
    unfold right
    linarith [arctan_lt_pi_div_two z,Real.pi_pos]
  rw [same.m,mul_comm]
  exact mul_le_mul_of_nonneg_left (c.low _ e).le (by positivity)

def good : Set Model := {v | 0 ≤ v.2.1 ∧ 0 ≤ v.2.2.1 ∧
  v.2.1^2+v.2.2.1^2+v.2.2.2^2 = 1 ∧ 0.19 ≤ BoolQAngular.g c v.1}

theorem closed : IsClosed (good c) := by
  have a : Continuous (fun v : Model => v.2.1) := by fun_prop
  have b : Continuous (fun v : Model => v.2.2.1) := by fun_prop
  have e : Continuous (fun v : Model => v.2.1^2 + v.2.2.1^2 + v.2.2.2^2) := by fun_prop
  have g : Continuous (fun v : Model => BoolQAngular.g c v.1) := by unfold BoolQAngular.g; fun_prop
  exact (isClosed_le continuous_const a).inter ((isClosed_le continuous_const b).inter
    ((isClosed_eq e continuous_const).inter (isClosed_le continuous_const g)))

include same in
theorem image (x : E) (ht : tail (x 0) (x 1) (x 2)) : model x ∈ good c := by
  obtain ⟨pos,u⟩ := BoolQFlow.unit x
  have h := BoolQClosure.bounds (BoolQClosure.ofTail q (lower q c same) ht pos u)
  obtain ⟨a,b,d,e,_,l,_⟩ := h
  refine ⟨d,a.trans b,e,?_⟩
  change 0.19 ≤ (q.u*x 0+q.y) / √(1+(x 0)^2) at l
  change 0.19 ≤ c.u * sin (arctan (x 0)) + c.v * cos (arctan (x 0))
  rw [sin_arctan,cos_arctan]
  rw [same.u,same.y] at l
  convert! l using 1
  rw [add_div]
  ring

/-- A unit-speed variation through a limiting model. Its initial
velocity has only the pivot component −1. -/
def Improves (C : ℝ) (v : Model) : Prop :=
  let a := v.2.1
  let b := v.2.2.1
  v.2.2.2 = 0 ∧ (∀ t, (a*cos t)^2 + (b*cos t)^2 + (-sin t)^2 = 1) ∧
    (∀ t, (-a*sin t)^2 + (-b*sin t)^2 + (-cos t)^2 = 1) ∧
    ∃ s ≤ (-0.095:ℝ), HasDerivAt
      (fun t => BoolQCompact.loss c C v.1 (a*cos t) (b*cos t) (-sin t)) s 0

include same in
theorem limits {θ : ℝ → E} (C : ℝ)
    (e : ∃ s ≥ (0:ℝ), ∀ t ≥ s, tail (θ t 0) (θ t 1) (θ t 2))
    (hd : Tendsto (fun t => BoolQFlow.pivot (θ t)) atTop (𝓝 0))
    (v : Model) (h : MapClusterPt v atTop (model ∘ θ)) : Improves c C v := by
  obtain ⟨s,_,hs⟩ := e
  have m := (closed c).mem_of_mapClusterPt h
    ((eventually_ge_atTop s).mono fun t ht => image q c same _ (hs t ht))
  have d : v.2.2.2 = 0 := by
    let : (𝓝 v ⊓ map (model ∘ θ) atTop).NeBot := h
    have f : Tendsto (fun x : Model => x.2.2.2) (map (model ∘ θ) atTop) (𝓝 0) := by
      rw [tendsto_map'_iff]; exact hd
    have g : Continuous (fun x : Model => x.2.2.2) := by fun_prop
    exact tendsto_nhds_unique (g.continuousAt.tendsto.mono_left inf_le_left)
      (f.mono_left inf_le_right)
  obtain ⟨a,b,u,g⟩ := m
  rw [d] at u
  have eq : v.2.1^2 + v.2.2.1^2 = 1 := by linarith only [u]
  obtain ⟨l,r,_,_,_,der,av⟩ := normal_derivative q C (c.m v.1) (BoolQAngular.k c v.1)
    (BoolQAngular.g c v.1) _ _ eq
  simp_rw [root_eq c q same] at der
  refine ⟨d,l,r,_,?_,der⟩
  rw [av,same.h]
  exact Geometry.boolq_normal _ _ _ _ a b eq g (by linarith [c.hh.1])

include same in
theorem flows (C : ℝ) (hm : ∀ t, HasDerivAt q.M (2*q.P t) t)
    (arc : ∀ t, HasDerivAt c.m (2*c.b t) t) (cb : Continuous c.b)
    (bounds : intervals q) (smooth : ContDiff ℝ 2 (BoolQEuclidean.loss q C))
    (hb : BddBelow (range (BoolQEuclidean.loss q C))) (global : Global c C) :
    (∀ θ : ℝ → E, (∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (BoolQEuclidean.loss q C) (θ t)) t) →
      (box (θ 0 0) (θ 0 1) (θ 0 2) ∨ tail (θ 0 0) (θ 0 1) (θ 0 2)) →
      (∀ t ≥ 0, box (θ t 0) (θ t 1) (θ t 2) ∨ tail (θ t 0) (θ t 1) (θ t 2)) ∧
      (∃ s ≥ (0:ℝ), ∀ t ≥ s, tail (θ t 0) (θ t 1) (θ t 2)) ∧
      Tendsto (fun t => -θ t 2) atTop atBot ∧
      ∀ v, MapClusterPt v atTop (model ∘ θ) → Improves c C v) ∧
    From c C (1718481744673501/18014398509481984) (1533319597989313/2251799813685248)
      (6448872013598217/9007199254740992) ∧
    From c C (1250835146489039/281474976710656) (2162628076653577/1125899906842624)
      (5191295049013661/562949953421312) := by
  refine ⟨fun θ flow init => ?_,BoolQCompact.recorded c arc cb global⟩
  obtain ⟨i,e,w,d,_⟩ := BoolQFlow.divergence q (lower q c same) C hm bounds smooth hb flow init
  exact ⟨i,e,w,limits q c same C e d⟩

end Divergence.BoolQBoth
