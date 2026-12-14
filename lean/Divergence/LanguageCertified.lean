import Divergence.LanguageCandidate

/-! From interval tests to an open family of divergent starts. The real
hypotheses are a uniform Hessian bound on the candidate ball, a bound on
the gradient at its center, and chart and outward tests on the enclosing
box. The location of the minimum is not a hypothesis. -/
open Real Metric Set Filter Topology
noncomputable section
namespace Divergence.LanguageCertified
open LanguageBall LanguageCandidate LanguageAngles LanguageChart FaceSmoothSpeed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ℝ × (ι → ℝ) → ℝ}

local notation "Y" => ι → ℝ
local notation "E" => EuclideanSpace ℝ ι
local notation "X" => EuclideanSpace ℝ (Option ι)

/-- The i-th row of the square preconditioner is a real linear
functional on the Euclidean input space. -/
def row (T : E →L[ℝ] (ι → ℝ)) (i : ι) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp T

def box (y₀ : Y) (T : E →L[ℝ] (ι → ℝ)) (r : ℝ) : Set (ι → ℝ) :=
  {y | ∀ i, |y i - y₀ i| ≤ r * ‖row T i‖}

omit [DecidableEq ι] in
theorem enclosure (y₀ : Y) (T : E →L[ℝ] (ι → ℝ)) {r : ℝ} {x : E}
    (hx : x ∈ closedBall 0 r) : y₀ + T x ∈ box y₀ T r := by
  intro i
  rw [Pi.add_apply,add_sub_cancel_left,mul_comm,← Real.norm_eq_abs]
  have bx : ‖x‖ ≤ r := by simpa using hx
  exact ((row T i).le_opNorm x).trans (mul_le_mul_of_nonneg_left bx (norm_nonneg _))

/-- At a candidate satisfying the real interval bounds, the chart
contains divergent Euclidean starts from which the angular flow
crosses the omitted face. -/
theorem language (h : ContDiff ℝ 2 G) (per : Periodic G)
    (y₀ p : Y) (T : E →L[ℝ] (ι → ℝ)) (p₁ c σ : ℝ)
    (hc : c = p₁ + σ*(π/2)) (hs : σ = 1 ∨ σ = -1)
    {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (H : Curvature (W y₀ T (fun y => G (c,y))) r m)
    (small : ‖fderiv ℝ (W y₀ T (fun y => G (c,y))) 0‖ < m*r/4)
    (chart : ∀ y ∈ box y₀ T r, ∀ i, y i - p i ∈ Ioo (-(π/2)) (π/2))
    (out : ∀ y ∈ box y₀ T r, 0 < -σ * fderiv ℝ G (c,y) (1,0)) :
    Function.Bijective T ∧
    ∃ a ∈ box y₀ T r, fderiv ℝ (fun y => G (c,y)) a = 0 ∧
      (∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (fun y => G (c,y))) a v v) ∧
      ∃ K : Set (ι → ℝ), IsCompact K ∧ K ∈ 𝓝 a ∧
        (∀ y ∈ K, ∀ i, y i - p i ∈ Ioo (-(π/2)) (π/2)) ∧
        ∃ δ ∈ Ioo (0 : ℝ) (π/2), ∀ z : X, others p z ∈ K → cot δ ≤ σ*z none →
          (∃ θ : ℝ → X, θ 0 = z ∧
            (∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (loss G p₁ p) (θ t)) t) ∧
            Tendsto (fun t => ‖θ t‖) atTop atTop) ∧
          (∃ β : ℝ → X, β 0 = lift p₁ p z ∧
            (∀ t, HasDerivAt β (-gradient (G ∘ split) (β t)) t) ∧
            ∃ D > (0:ℝ), σ * (β D none - c) > 0 ∧ ∃ t ∈ Ioo 0 D, β t none = c) := by
  have hv : ContDiff ℝ 2 (fun y => G (c,y)) := h.comp (contDiff_const.prodMk contDiff_id)
  have dim : Module.finrank ℝ E = Module.finrank ℝ (ι → ℝ) := by
    rw [finrank_euclideanSpace,Module.finrank_pi]
  obtain ⟨inv,x,hx,crit,pos⟩ := certify y₀ T hv dim hr hm H small
  have bx := enclosure y₀ T (ball_subset_closedBall hx)
  obtain ⟨K,hK,hk,sub,δ,hδ,flows⟩ :=
    LanguageFlow.language h per _ p p₁ c σ hc hs (chart _ bx) (out _ bx) crit pos
  refine ⟨inv,_,bx,crit,pos,K,hK,hk,sub,δ,hδ,?_⟩
  intro z hy hz
  obtain ⟨⟨θ,hθ,sol,_,unbd,_⟩,⟨β,hβ,ang,cross,_⟩⟩ := flows z hy hz
  exact ⟨⟨θ,hθ,sol,unbd⟩,⟨β,hβ,ang,cross⟩⟩

end Divergence.LanguageCertified
