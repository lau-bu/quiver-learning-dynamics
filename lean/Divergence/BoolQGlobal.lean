import Divergence.BoolQVector

/-! Existence of the actual compact BoolQ gradient flow.
The solution of the lifted field stays on the unit root sphere.
Its directional derivatives satisfy the gradient identity for the
path metric, including at the missing face. -/

open Real Set
noncomputable section
namespace Divergence.BoolQGlobal
open BoolQAngular BoolQCompact BoolQVector

variable (c : Arc) {E : ℝ}

/-- The projected velocities pair with every tangent direction
as the negative differential of the loss. -/
theorem gradient (arc : ∀ u, HasDerivAt c.m (2*c.b u) u)
    {θ α β d : ℝ → ℝ} (unit : ∀ t, α t^2 + β t^2 + d t^2 = 1)
    (eq : ∀ t, Projected c θ α β d t) : BoolQCompact.Flow c E θ α β d := by
  refine ⟨unit,?_⟩
  intro t
  obtain ⟨hi,hj,hl,hn⟩ := eq t
  refine ⟨_,_,_,_,hi,hj,hl,hn,?_⟩
  intro T A B D tan
  have ew : (1+α t^2)*angular c (θ t) (α t) (β t) (d t) =
      α t * (c.b (θ t)*α t + dk c (θ t)*β t - dg c (θ t)*d t) / 2 := by
    unfold angular
    have hp : 0 < 1+α t^2 := by positivity
    field_simp
  convert! differential c arc E (θ t) (α t) (β t) (d t) T A B D using 1
  rw [ew]
  linarith only [congrArg (fun s => s * radial c (θ t) (α t) (β t) (d t)) tan]

/-- A global solution through every unit initial frame, with no
assumption that the positive affine chart remains valid. -/
theorem complete (arc : ∀ u, HasDerivAt c.m (2*c.b u) u)
    (h : ContDiff ℝ 2 c.m) (per : Function.Periodic c.m (2*π)) :
    Global c E := by
  intro u a b r unit
  obtain ⟨K,hK,hcov⟩ := cover c arc per
  obtain ⟨v,h0,hu,hv⟩ := PeriodicFlow.complete (smooth c arc h) hK hcov
    (invariant c (h.of_le (by decide))) (x := (u,a,b,r)) unit
  refine ⟨fun t => (v t).1,fun t => (v t).2.1,fun t => (v t).2.2.1,fun t => (v t).2.2.2,
    gradient c arc hu ?_,by simp only [h0],by simp only [h0],by simp only [h0],by simp only [h0]⟩
  exact fun t => ⟨(hv t).fst,(hv t).snd.fst,(hv t).snd.snd.fst,(hv t).snd.snd.snd⟩

/-- Both recorded starts cross the missing face in finite time. -/
theorem recorded (arc : ∀ u, HasDerivAt c.m (2*c.b u) u)
    (h : ContDiff ℝ 2 c.m) (per : Function.Periodic c.m (2*π)) :
    From c E (1718481744673501/18014398509481984) (1533319597989313/2251799813685248)
      (6448872013598217/9007199254740992) ∧
    From c E (1250835146489039/281474976710656) (2162628076653577/1125899906842624)
      (5191295049013661/562949953421312) :=
  BoolQCompact.recorded c arc (smooth_b c arc h).continuous (complete c arc h per)

end Divergence.BoolQGlobal
