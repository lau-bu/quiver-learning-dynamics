import Divergence.LanguageWidth
import Divergence.LanguageMatrix

/-! The actual certified set in the physical angle coordinates.
A strict boundary gap excludes the sphere from the sublevel, so local
membership depends only on the inequality for the loss. -/
open Set Real Metric Filter Topology
noncomputable section
namespace Divergence.LanguageRegion
open LanguageBall LanguageCandidate LanguageCertified

variable {ι : Type*} [Fintype ι]
local notation "Y" => ι → ℝ
local notation "E" => EuclideanSpace ℝ ι

def K (V : (ι → ℝ) → ℝ) (y₀ : Y) (T : E →L[ℝ] (ι → ℝ)) (r ε : ℝ) :=
  ((fun x => y₀ + T x) '' closedBall 0 r) ∩ {y | V y ≤ V y₀ + ε}

theorem compact {V : (ι → ℝ) → ℝ} (h : ContDiff ℝ 2 V)
    (y₀ : Y) (T : E →L[ℝ] (ι → ℝ)) (r ε : ℝ) : IsCompact (K V y₀ T r ε) :=
  ((isCompact_closedBall _ _).image (continuous_const.add T.continuous)).inter_right
    (isClosed_le h.continuous continuous_const)

private theorem neighborhood (y₀ : Y) (T : E →L[ℝ] (ι → ℝ))
    (inv : Function.Bijective T) {r : ℝ} {x : E} (hx : x ∈ ball 0 r) :
    (fun x => y₀ + T x) '' closedBall 0 r ∈ 𝓝 (y₀ + T x) := by
  let L := (LinearEquiv.ofBijective T.toLinearMap inv).toContinuousLinearEquiv
  have op : IsOpenMap (fun x => y₀ + T x) := (isOpenMap_add_left y₀).comp L.isOpenMap
  exact op.image_mem_nhds (closedBall_mem_nhds_of_mem hx)

theorem near {V : (ι → ℝ) → ℝ} (h : ContDiff ℝ 2 V)
    (y₀ : Y) (T : E →L[ℝ] (ι → ℝ))
    (inv : Function.Bijective T) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    K V y₀ T r ε ∈ 𝓝 y₀ := by
  have n := neighborhood y₀ T inv (mem_ball_self hr)
  rw [map_zero,add_zero] at n
  exact inter_mem n ((h.continuous.continuousAt.eventually
    (gt_mem_nhds (lt_add_of_pos_right (V y₀) he))).mono fun _ hy => le_of_lt hy)

theorem sublevel {V : (ι → ℝ) → ℝ} (h : ContDiff ℝ 2 V)
    (y₀ : Y) (T : E →L[ℝ] (ι → ℝ)) (inv : Function.Bijective T)
    {r m ε : ℝ} (hr : 0 < r) (hm : 0 < m) (he : ε ≤ m*r^2/8)
    (H : Curvature (W y₀ T V) r m)
    (small : ‖fderiv ℝ (W y₀ T V) 0‖ < m*r/4) :
    ∀ y ∈ K V y₀ T r ε, V y ≤ V y₀ + ε ∧
      ∀ᶠ z in 𝓝 y, V z ≤ V y₀ + ε → z ∈ K V y₀ T r ε := by
  rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
  have hi : x ∈ ball 0 r := by
    refine (mem_closedBall.mp hx).lt_of_ne ?_
    rw [dist_zero_right]
    intro e
    have sep := separation (smooth y₀ T h) H hr small e
    simp only [W,map_zero,add_zero] at sep
    change V (y₀ + T x) ≤ V y₀ + ε at hy
    linarith only [hy,he,sep,show 0 < m*r^2 by positivity]
  exact ⟨hy,(eventually_mem_set.mpr (neighborhood y₀ T inv hi)).mono
    fun _ hz hle => ⟨hz,hle⟩⟩

end Divergence.LanguageRegion
