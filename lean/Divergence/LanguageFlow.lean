import Divergence.LanguageChart

/-! The minimum along a missing face for next-byte prediction. The
Euclidean weights z use the tangent charts in the paper. The lifted
trajectory starts at precisely their inverse-tangent angles and exists
for all time by periodicity. -/

open Real Set Filter Topology
noncomputable section
namespace Divergence.LanguageFlow
open FaceSmoothField FaceSmoothSpeed FaceSmooth LanguageChart LanguageAngles

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ℝ × (ι → ℝ) → ℝ}
    {c p₁ σ : ℝ}

local notation "Y" => ι → ℝ
local notation "E" => EuclideanSpace ℝ (Option ι)

omit [DecidableEq ι] [Fintype ι] in
private theorem cotangent (δ : ℝ) : tan (π/2-δ) = cot δ := by
  rw [tan_pi_div_two_sub,tan_eq_sin_div_cos,cot_eq_cos_div_sin,inv_div]

omit [DecidableEq ι] [Fintype ι] in
private theorem lower (h : Continuous G) (p₁ : ℝ) (p : Y) :
    ∃ b, ∀ z : E, b ≤ loss G p₁ p z := by
  obtain ⟨b,hb⟩ := FaceSmooth.lower_bound
    (G := fun u => G (p₁ + π/2 - u.1,u.2))
    (h.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)) p
  refine ⟨b,fun z => ?_⟩
  have l := hb z
  change b ≤ G (p₁ + π/2 - (π/2 - arctan (z none)),others p z) at l
  rw [show p₁ + π/2 - (π/2 - arctan (z none)) = p₁ + arctan (z none) by ring] at l
  exact l

/-- The lifted trajectory attains the missing angle, then takes a value
strictly on its opposite side in finite time. -/
theorem crosses (h : ContDiff ℝ 2 G) (hc : c = p₁ + σ*(π/2))
    (hs : σ = 1 ∨ σ = -1) {a p : Y}
    (k : Face.Strip (slice (oriented G c σ)) (normal (oriented G c σ))
      (fixed (oriented G c σ) p) (angular (oriented G c σ)) a)
    {z : E} (hy : others p z ∈ k.K) (hz : cot k.width ≤ σ*z none)
    (β : ℝ → E) (start : β 0 = lift p₁ p z)
    (der : ∀ t, HasDerivAt β (-gradient (G ∘ split) (β t)) t) :
    ∃ T > (0:ℝ), σ * (β T none - c) > 0 ∧ ∃ t ∈ Ioo 0 T, β t none = c := by
  let s := fun t => σ * (c - β t none)
  let y := fun t => (split (β t)).2
  have ang (t) := angular_velocity h c hs (β t)
  have ds (t) := (ang t).1 β t rfl (der t)
  have cs : Continuous s := continuous_iff_continuousAt.mpr fun t => (ds t).continuousAt
  have cy (t) : ContinuousAt y t :=
    (split_smooth.continuous.continuousAt.comp (der t).continuousAt).snd
  have e : s 0 = Face.angle (σ*z none) := by
    unfold s
    rw [start]
    exact distance hc hs _
  have zero : s 0 ∈ Icc 0 k.width := by
    rw [e]
    exact Face.width k (by rw [cotangent]; exact hz)
  have pos : 0 < s 0 := by
    rw [e]
    exact sub_pos.mpr (arctan_lt_pi_div_two _)
  obtain ⟨T,hT,neg⟩ := Face.crossing k s y (fun t _ => cs.continuousAt)
    (fun t _ => cy t) (fun t _ _ _ => ⟨ds t,(ang t).2 β t rfl (der t)⟩)
    (by unfold y; rw [start]; exact hy) zero
  obtain ⟨t,ht,hit⟩ := intermediate_value_Icc' hT.le cs.continuousOn ⟨neg.le,pos.le⟩
  have lo : 0 < t := ht.1.lt_of_ne fun e => pos.ne (e.symm ▸ hit).symm
  have hi : t < T := ht.2.lt_of_ne fun e => neg.ne (e ▸ hit)
  refine ⟨T,hT,?_,t,⟨lo,hi⟩,?_⟩
  · rw [← neg_sub (c),mul_neg]
    exact neg_pos.mpr neg
  · have nonzero : σ ≠ 0 := by rcases hs with e|e <;> rw [e] <;> norm_num
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hit).resolve_left nonzero)).symm

set_option maxHeartbeats 1000000 in
/-- Proposition 12. For a C² π-periodic angular loss and the signed
choice of omitted endpoint, a positive tangential Hessian at a critical
point and an outward normal derivative give one compact neighborhood
and one width valid for all starts in the stated region. Both flows
exist and are unique. -/
theorem language (h : ContDiff ℝ 2 G) (per : Periodic G)
    (a p : Y) (p₁ c σ : ℝ) (hc : c = p₁ + σ*(π/2)) (hs : σ = 1 ∨ σ = -1)
    (chart : ∀ i, a i - p i ∈ Ioo (-(π/2)) (π/2))
    (out : 0 < -σ * fderiv ℝ G (c,a) (1,0))
    (crit : fderiv ℝ (fun y => G (c,y)) a = 0)
    (hess : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (fun y => G (c,y))) a v v) :
    ∃ K : Set (ι → ℝ), IsCompact K ∧ K ∈ 𝓝 a ∧
      (∀ y ∈ K, ∀ i, y i - p i ∈ Ioo (-(π/2)) (π/2)) ∧
      ∃ δ ∈ Ioo (0 : ℝ) (π/2), ∀ z : E, others p z ∈ K → cot δ ≤ σ*z none →
        (∃ θ : ℝ → E, θ 0 = z ∧
          (∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (loss G p₁ p) (θ t)) t) ∧
          (∀ t ≥ (0:ℝ), others p (θ t) ∈ K ∧ cot δ ≤ σ*θ t none) ∧
          Tendsto (fun t => ‖θ t‖) atTop atTop ∧
          ∀ (γ : ℝ → E) (T : ℝ), γ 0 = z →
            (∀ t ∈ Icc 0 T, HasDerivAt γ (-gradient (loss G p₁ p) (γ t)) t) →
            EqOn θ γ (Icc 0 T)) ∧
        (∃ β : ℝ → E, β 0 = lift p₁ p z ∧
          (∀ t, HasDerivAt β (-gradient (G ∘ split) (β t)) t) ∧
          (∃ T > (0:ℝ), σ * (β T none - c) > 0 ∧ ∃ t ∈ Ioo 0 T, β t none = c) ∧
          ∀ (γ : ℝ → E) (T : ℝ), γ 0 = lift p₁ p z →
            (∀ t ∈ Icc 0 T, HasDerivAt γ (-gradient (G ∘ split) (γ t)) t) →
            EqOn β γ (Icc 0 T)) := by
  have e : slice (oriented G c σ) = (fun y => G (c,y)) := by
    funext y
    simp [slice,oriented]
  rw [← e] at crit hess
  rw [← outward h] at out
  obtain ⟨k,hk⟩ := strip (FaceSmooth.smooth h c σ) a p chart out crit hess
  refine ⟨k.K,k.compact,k.near,hk,k.width,⟨k.hw,k.small⟩,fun z hy hz => ⟨?_,?_⟩⟩
  · rw [← cotangent] at hz ⊢
    exact Face.euclidean k (fun u : E => σ*u none) (others p) (loss G p₁ p)
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Option ι) none).continuous)
      (continuous_others p) (smooth_loss h p₁ p) (lower h.continuous p₁ p)
      (fun u _ _ => fixed_velocity h p hc hs u) hy hz
  · obtain ⟨β,h0,sol,unique⟩ := LanguageAngles.complete h per (lift p₁ p z)
    exact ⟨β,h0,sol,crosses h hc hs k hy hz β h0 sol,unique⟩

end Divergence.LanguageFlow
