import Divergence.ReferenceBox
import Divergence.ReferenceGraph
import Divergence.ReferenceCoercive

/-! Convergence and the asymptotic rate in constant-rank coordinates.
The raw state consists of the coefficient a and all network parameters.
A graph and a local section are the usual constant-rank data. -/

open Filter Topology Set
noncomputable section
namespace Divergence.ReferenceLocal
open ReferenceData ReferenceRectangle ReferenceField

variable {T P Y : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {u : T → P} {h : T → Y} {Q : P → Y} {t₀ : T} {z₀ : P} {y : Y}

def Behavior (u : T → P) (h : T → Y) (z₀ : P) (y : Y) (k : ℝ) :=
    (∃ x, loss u h z₀ y x < ‖y‖^2/2) ∧
    ∃ V : Set (State T), IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, ∃ α : ℝ → State T,
      α 0 = x ∧ (∀ t, 0 ≤ t → HasDerivAt α (-_root_.gradient (loss u h z₀ y) (α t)) t) ∧
      Tendsto (fun t => loss u h z₀ y (α t)) atTop (𝓝 (‖y‖^2/2)) ∧
      Tendsto (fun t => prediction u h (α t)) atTop (𝓝 (z₀,0)) ∧
      Tendsto (fun t => |coeff (α t)| / (3 * |k| *t)^((1:ℝ)/3)) atTop (𝓝 1)

theorem divergence [ProperSpace (State T)]
    (su : ContDiff ℝ 2 u) (sh : ContDiff ℝ 2 h) (sQ : ContDiffAt ℝ 2 Q 0)
    (hQ : Q 0 = 0) (dQ : fderiv ℝ Q 0 = 0)
    (surj : Function.Surjective (fderiv ℝ u t₀))
    (sectionU : ∃ lift : P → T, lift 0 = t₀ ∧ ContinuousAt lift 0 ∧
      ∀ᶠ v in 𝓝 (0:P), u (lift v) = v)
    (graph : h =ᶠ[𝓝 t₀] Q ∘ u)
    (ext : ∀ ε : ℝ, ε^2 = 1 → Nonempty (ReferenceBox.Smooth ε Q z₀ y))
    (curved : coefficient Q z₀ y ≠ 0) : Behavior u h z₀ y (coefficient Q z₀ y) := by
  obtain ⟨lift,a,b,e⟩ := sectionU
  have s : ∃ ε : ℝ, ε^2 = 1 ∧ ε * coefficient Q z₀ y = |coefficient Q z₀ y| := by
    rcases lt_or_gt_of_ne curved with n|n
    · exact ⟨-1,by norm_num, by rw [abs_of_neg n,neg_one_mul]⟩
    · exact ⟨1,by norm_num, by rw [abs_of_pos n,one_mul]⟩
  obtain ⟨ε,sign,oriented⟩ := s
  obtain ⟨f⟩ := ext ε sign
  have j : ContinuousAt (fderiv ℝ u) t₀ := (su.continuous_fderiv (by decide)).continuousAt
  have k := ReferenceCoercive.coercive j surj f.cA f.A0
  obtain ⟨data⟩ := ReferenceBox.build su sh sQ hQ dQ sign oriented curved lift a b e graph f k
  exact ReferenceGraph.fixed_reference data

end Divergence.ReferenceLocal
