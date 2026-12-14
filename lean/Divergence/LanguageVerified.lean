import Divergence.LanguageStrip

/-! The precise initial region for the signed choice of the omitted
line. Once the interval inequalities in LanguageStrip.Checks hold,
the actual tested width and sublevel apply to a nonempty open set
of starts in the original Euclidean parameters. -/
open Set Real Metric Filter Topology
noncomputable section
namespace Divergence.LanguageVerified
open FaceSmoothField FaceSmoothSpeed FaceSmooth LanguageChart LanguageAngles
open LanguageRegion LanguageStrip LanguageCertified

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Y" => ι → ℝ
local notation "E" => EuclideanSpace ℝ ι
local notation "X" => EuclideanSpace ℝ (Option ι)

variable {G : ℝ × (ι → ℝ) → ℝ} {y₀ p : ι → ℝ} {T : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)}
    {r m ε δ ν d Q₀ p₁ c σ : ℝ} {Q : ι → ℝ}

def starts (G : ℝ × (ι → ℝ) → ℝ) (c σ : ℝ) (y₀ p : Y) (T : E →L[ℝ] (ι → ℝ))
    (r ε δ : ℝ) : Set X :=
  {z | others p z ∈ K (fun y => G (c,y)) y₀ T r ε ∧ cot δ ≤ σ*z none}

omit [DecidableEq ι] [Fintype ι] in
private theorem face :
    slice (oriented G c σ) = fun y => G (c,y) := by
  funext y
  simp [slice,oriented]

theorem interior_nonempty (h : ContDiff ℝ 2 G) (hs : σ = 1 ∨ σ = -1)
    (b : Checks (oriented G c σ) y₀ p T r m ε δ ν d Q₀ Q) :
    (interior (starts G c σ y₀ p T r ε δ)).Nonempty := by
  let z : X := WithLp.toLp 2 (fun i => Option.elim i (σ*(cot δ+1)) (fun j => tan (y₀ j-p j)))
  have inBox : y₀ ∈ box y₀ T r := by
    simpa using enclosure y₀ T (mem_closedBall_self b.radius.le)
  have e : others p z = y₀ := by
    funext i
    change p i + arctan (tan (y₀ i-p i)) = y₀ i
    have hi := b.chart y₀ inBox i
    rw [arctan_tan hi.1 hi.2]
    ring
  have speed : cot δ < σ*z none := by
    change cot δ < σ*(σ*(cot δ+1))
    rcases hs with eq|eq <;> rw [eq] <;> linarith
  let k := LanguageStrip.strip (FaceSmooth.smooth h c σ) b
  have base : K (slice (oriented G c σ)) y₀ T r ε ∈ 𝓝 y₀ := k.near
  rw [face] at base
  have nb : K (fun y => G (c,y)) y₀ T r ε ∈ 𝓝 (others p z) := by rw [e]; exact base
  have proj : Continuous (fun u : X => σ*u none) :=
    continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Option ι) none).continuous
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact inter_mem ((continuous_others p).continuousAt nb)
    ((proj.continuousAt.eventually (lt_mem_nhds speed)).mono fun _ hu => le_of_lt hu)

omit [DecidableEq ι] [Fintype ι] in
private theorem lower (h : Continuous G) (p₁ : ℝ) (p : Y) :
    ∃ a, ∀ z : X, a ≤ loss G p₁ p z := by
  let B : Set (ℝ × (ι → ℝ)) := Icc (p₁-π/2,fun i => p i-π/2) (p₁+π/2,fun i => p i+π/2)
  obtain ⟨a,ha⟩ := ((show IsCompact B from isCompact_Icc).image h).bddBelow
  refine ⟨a,fun z => ha ⟨split (lift p₁ p z),?_,rfl⟩⟩
  have lo (x t : ℝ) : x-π/2 ≤ x+arctan t := by linarith [neg_pi_div_two_lt_arctan t]
  have hi (x t : ℝ) : x+arctan t ≤ x+π/2 := by linarith [arctan_lt_pi_div_two t]
  exact ⟨⟨lo p₁ (z none),fun i => lo (p i) (z (some i))⟩,
    ⟨hi p₁ (z none),fun i => hi (p i) (z (some i))⟩⟩


set_option maxHeartbeats 1000000 in
/-- The actual tested region, including its boundary, is forward
invariant in the fixed coordinates. Every fixed-chart flow from it
diverges in norm. Every angular flow from the same initial predictor
goes through the missing face in finite time. -/
theorem language (h : ContDiff ℝ 2 G) (per : Periodic G)
    (hc : c = p₁ + σ*(π/2)) (hs : σ = 1 ∨ σ = -1)
    (b : Checks (oriented G c σ) y₀ p T r m ε δ ν d Q₀ Q) :
    let S := starts G c σ y₀ p T r ε δ
    (interior S).Nonempty ∧ ∀ z ∈ S,
      (∃ θ : ℝ → X, θ 0 = z ∧
        (∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (loss G p₁ p) (θ t)) t) ∧
        (∀ t ≥ (0:ℝ), θ t ∈ S) ∧ Tendsto (fun t => ‖θ t‖) atTop atTop ∧
        ∀ (γ : ℝ → X) (D : ℝ), γ 0 = z →
          (∀ t ∈ Icc 0 D, HasDerivAt γ (-gradient (loss G p₁ p) (γ t)) t) →
          EqOn θ γ (Icc 0 D)) ∧
      (∃ β : ℝ → X, β 0 = lift p₁ p z ∧
        (∀ t, HasDerivAt β (-gradient (G ∘ split) (β t)) t) ∧
        (∃ D > (0:ℝ), σ * (β D none - c) > 0 ∧ ∃ t ∈ Ioo 0 D, β t none = c) ∧
        ∀ (γ : ℝ → X) (D : ℝ), γ 0 = lift p₁ p z →
          (∀ t ∈ Icc 0 D, HasDerivAt γ (-gradient (G ∘ split) (γ t)) t) →
          EqOn β γ (Icc 0 D)) := by
  intro S
  refine ⟨interior_nonempty h hs b,?_⟩
  rintro z ⟨hy,hz⟩
  let k := LanguageStrip.strip (FaceSmooth.smooth h c σ) b
  have sub : k.K = K (fun y => G (c,y)) y₀ T r ε :=
    congrArg (fun v => K v y₀ T r ε) (face (G := G) (c := c) (σ := σ))
  have ew : tan (π/2-k.width) = cot δ := by
    change tan (π/2-δ) = cot δ
    rw [tan_pi_div_two_sub,tan_eq_sin_div_cos,cot_eq_cos_div_sin,inv_div]
  have hbase : others p z ∈ k.K := by rw [sub]; exact hy
  constructor
  · obtain ⟨θ,h0,sol,stay,div,uniq⟩ := Face.euclidean k (fun u : X => σ*u none)
      (others p) (loss G p₁ p)
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Option ι) none).continuous)
      (continuous_others p) (smooth_loss h p₁ p) (lower h.continuous p₁ p)
      (fun u _ _ => fixed_velocity h p hc hs u) hbase (by rw [ew]; exact hz)
    rw [sub,ew] at stay
    exact ⟨θ,h0,sol,stay,div,uniq⟩
  · obtain ⟨β,h0,sol,uniq⟩ := LanguageAngles.complete h per (lift p₁ p z)
    exact ⟨β,h0,sol,LanguageFlow.crosses h hc hs k hbase hz β h0 sol,uniq⟩

end Divergence.LanguageVerified
