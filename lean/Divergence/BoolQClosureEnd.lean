import Divergence.BoolQClosure
import Divergence.BoolQRoot

/-! The normalized pivot and framing velocities are continuous on
the compact set K. Their signs hold at every point of that set,
including the part of the face omitted by the chart. -/
noncomputable section
namespace Divergence.BoolQClosureEnd
open Divergence.BoolQGradient Divergence.BoolQClosure

variable (q : Profile)

def D (x : K) := BoolQRoot.D q (m x) (k x) (g x) (α x) (β x) (d x)
def B (x : K) := BoolQRoot.B q (m x) (k x) (g x) (α x) (β x) (d x)

theorem cD : Continuous (D q) := by
  unfold D BoolQRoot.D m k g α β d
  fun_prop

theorem cB : Continuous (B q) := by
  unfold B BoolQRoot.B m k g α β d
  fun_prop

theorem signs (x : K) : BoolQEnd.Signs (d x) (β x) (D q x) (B q x) := by
  obtain ⟨hd,hb,ha,hu,hk,hg,hm⟩ := bounds x
  exact BoolQRoot.signs q hd hb ha hu hk hg hm

end Divergence.BoolQClosureEnd
