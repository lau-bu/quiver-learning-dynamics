import Divergence.FaceSmooth
import Divergence.PeriodicFlow

/-! Global angular flow on a product of real projective lines.
Each angle has period π. Reducing the lifted coordinates into a closed
box gives a uniformly positive local existence time. The solutions
themselves keep their unwrapped angles throughout. -/

open Real Set Filter Topology
noncomputable section
namespace Divergence.LanguageAngles
open FaceSmoothSpeed

variable {ι : Type*} [Fintype ι] {G : ℝ × (ι → ℝ) → ℝ}
local notation "E" => EuclideanSpace ℝ (Option ι)
local notation "X" => ℝ × (ι → ℝ)

/-- The first angle has index none. The other angles have indices some i. -/
def shift (n : Option ι → ℤ) : E := WithLp.toLp 2 (fun i => n i • π)

/-- Adding any integral number of half turns in each factor preserves G. -/
def Periodic (G : X → ℝ) : Prop :=
  ∀ n : Option ι → ℤ, ∀ x : E, G (split (x + shift n)) = G (split x)

/-- Translating a differentiable periodic function by a period preserves
its Euclidean gradient. -/
theorem gradient_shift {H : E → ℝ} (h : Differentiable ℝ H) {p : E}
    (hp : ∀ x, H (x+p) = H x) (x : E) :
    gradient H (x+p) = gradient H x := by
  have d := (h (x+p)).hasGradientAt.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const p)
  have e : H ∘ (fun u => id u + p) = H := funext hp
  rw [e,ContinuousLinearMap.comp_id] at d
  exact HasGradientAt.unique d (h x).hasGradientAt

/-- A compact fundamental box for the lifted angular gradient field. -/
theorem cover (h : ContDiff ℝ 2 G) (per : Periodic G) :
    ∃ K : Set E, IsCompact K ∧ ∀ x, GlobalODE.Covered
      (fun y => -gradient (G ∘ split) y) K x := by
  let box : Set (Option ι → ℝ) := Icc 0 (fun _ => π)
  refine ⟨WithLp.toLp 2 '' box,isCompact_Icc.image (PiLp.continuous_toLp 2 _),?_⟩
  intro x
  choose n hn using fun i => (existsUnique_sub_zsmul_mem_Ico pi_pos (x i) 0).exists
  refine ⟨shift n,⟨fun i => x i - n i • π,?_,rfl⟩,?_⟩
  · exact ⟨fun i => (hn i).1,fun i => by simpa using (hn i).2.le⟩
  · exact fun y => congrArg Neg.neg (gradient_shift
      ((h.comp split_smooth).differentiable (by decide)) (p := shift n) (per n) y)

/-- The complete gradient flow in the angular metric. Ordinary derivatives
hold at all real times. Any forward solution from x agrees with this one. -/
theorem complete (h : ContDiff ℝ 2 G) (per : Periodic G) (x : E) :
    ∃ β : ℝ → E, β 0 = x ∧
      (∀ t, HasDerivAt β (-gradient (G ∘ split) (β t)) t) ∧
      ∀ (γ : ℝ → E) (T : ℝ), γ 0 = x →
        (∀ t ∈ Icc 0 T, HasDerivAt γ (-gradient (G ∘ split) (γ t)) t) →
        EqOn β γ (Icc 0 T) := by
  let v := fun y : E => -gradient (G ∘ split) y
  have hv : ContDiff ℝ 1 v :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      ((h.comp split_smooth).fderiv_right (by decide))).neg
  obtain ⟨K,hk,hK⟩ := cover h per
  obtain ⟨β,init,_,sol⟩ := PeriodicFlow.complete hv hk (S := univ)
    (fun y _ => hK y) (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ x)
  exact ⟨β,init,sol,fun γ T hγ dγ =>
    GlobalODE.Sol.unique hv (x := x) (t := T) ⟨init,fun t _ => sol t⟩ ⟨hγ,dγ⟩⟩

end Divergence.LanguageAngles
