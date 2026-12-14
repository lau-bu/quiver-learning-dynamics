import Divergence.LanguageVerified
import Divergence.LanguageObjective

/-! Appendix C uses the finite cross-entropy objective with the
observation-dependent score offsets of Section 10.3. The supplied
chart centers and coefficients are exact reals. The inequalities in
LanguageStrip.Checks are hypotheses for each numerical application.
Both flows are constructed here, and the conclusions apply to every
trajectory satisfying the corresponding equation. -/
open Real Set Filter Topology
noncomputable section
namespace Divergence.LanguageNextByte
open LanguageObjective LanguageVerified LanguageStrip LanguageChart
open FaceSmooth FaceSmoothSpeed

variable {ι I B : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype B] [Nonempty B]
local notation "X" => EuclideanSpace ℝ (Option ι)

/-- All-time conclusions on the tested strip. The angular trajectory is
only required to solve the equation for nonnegative time. -/
theorem trajectories (D : Data ι I B) {y₀ p : ι → ℝ}
    {T : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)}
    {r m ε δ ν d Q₀ p₁ c σ : ℝ} {Q : ι → ℝ}
    (hc : c = p₁ + σ*(π/2)) (hs : σ = 1 ∨ σ = -1)
    (b : Checks (oriented (objective D) c σ) y₀ p T r m ε δ ν d Q₀ Q) :
    let G := objective D
    let S := starts G c σ y₀ p T r ε δ
    let fixed := fun (z : X) (θ : ℝ → X) => θ 0 = z ∧
      ∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (loss G p₁ p) (θ t)) t
    let angular := fun (z : X) (β : ℝ → X) => β 0 = lift p₁ p z ∧
      ∀ t ≥ (0:ℝ), HasDerivAt β (-gradient (G ∘ split) (β t)) t
    (interior S).Nonempty ∧ ∀ z ∈ S,
      (∃ θ, fixed z θ) ∧ (∃ β, angular z β) ∧
      (∀ θ, fixed z θ → (∀ t ≥ (0:ℝ), θ t ∈ S) ∧ Tendsto (fun t => ‖θ t‖) atTop atTop) ∧
      ∀ β, angular z β →
        ∃ u > (0:ℝ), σ * (β u none - c) > 0 ∧ ∃ t ∈ Ioo 0 u, β t none = c := by
  intro G S fixed angular
  obtain ⟨ne,all⟩ := LanguageVerified.language (LanguageObjective.smooth D)
    (periodic D) hc hs b
  refine ⟨ne,?_⟩
  intro z hz
  obtain ⟨⟨θ,hθ,sol,stay,unbd,uniq⟩,⟨β,hβ,ang,cross,uniq'⟩⟩ := all z hz
  refine ⟨⟨θ,hθ,sol⟩,⟨β,hβ,fun t _ => ang t⟩,?_,?_⟩
  · rintro γ ⟨h0,dγ⟩
    have eq (t : ℝ) (ht : 0 ≤ t) : θ t = γ t :=
      uniq γ t h0 (fun u hu => dγ u hu.1) (right_mem_Icc.mpr ht)
    exact ⟨fun t ht => eq t ht ▸ stay t ht,unbd.congr' ((eventually_ge_atTop 0).mono
      fun t ht => congrArg norm (eq t ht))⟩
  · rintro γ ⟨h0,dγ⟩
    obtain ⟨u,hu,far,t,ht,hit⟩ := cross
    have eq := uniq' γ u h0 (fun s hs => dγ s hs.1)
    rw [eq (right_mem_Icc.mpr hu.le)] at far
    rw [eq (Ioo_subset_Icc_self ht)] at hit
    exact ⟨u,hu,far,t,ht,hit⟩

end Divergence.LanguageNextByte
