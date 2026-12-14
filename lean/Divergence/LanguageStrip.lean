import Divergence.LanguageRegion
import Divergence.LanguageColumn

/-! Explicit strip certificate of the next-byte appendix.
The width tests are cross-multiplied and squared, so a zero Hessian
bound does not require a special convention for division. -/
open Set Real Metric
noncomputable section
namespace Divergence.LanguageStrip
open FaceSmoothField LanguageBall LanguageCandidate LanguageCertified
open LanguageWidth LanguageRegion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Y" => ι → ℝ
local notation "E" => EuclideanSpace ℝ ι

/-- Real inequalities to be checked by the interval calculation.
The angular loss F takes signed distance s as its first argument.
Q₀ bounds the normal second derivative, and Q the mixed entries. -/
structure Checks (F : ℝ × (ι → ℝ) → ℝ) (y₀ p : Y)
    (T : E →L[ℝ] (ι → ℝ)) (r m ε δ ν d Q₀ : ℝ) (Q : Y) : Prop where
  radius : 0 < r
  lower : 0 < m
  εpos : 0 < ε
  gap : ε ≤ m*r^2/8
  width : δ ∈ Ioc 0 (1/4)
  speed : 0 < ν
  weight : d ∈ Ioc 0 1
  diag : ∀ x ∈ closedBall 0 r, ∀ i,
    let A := LanguageMatrix.matrix (W y₀ T (slice F)) x
    m ≤ A i i - ∑ j ∈ Finset.univ.erase i, |A i j|
  center : ‖fderiv ℝ (W y₀ T (slice F)) 0‖ < m*r/4
  chart : ∀ y ∈ box y₀ T r, ∀ i, y i - p i ∈ Ioo (-(π/2)) (π/2)
  metric : ∀ y ∈ box y₀ T r, ∀ i, d ≤ cos (y i - p i)^4
  outward : ∀ y ∈ box y₀ T r, ν ≤ normal F (0,y)
  pure : ∀ y ∈ box y₀ T r, ∀ s ∈ Icc 0 δ, LanguageColumn.entry F (s,y) (1,0) ≤ Q₀
  mixed : ∀ y ∈ box y₀ T r, ∀ s ∈ Icc 0 δ, ∀ i,
    LanguageColumn.entry F (s,y) (0,Pi.single i 1) ≤ Q i
  normalWidth : Q₀ * δ ≤ ν/2
  lateralWidth : 4*frobeniusSq T*(δ^2 * ∑ i, Q i ^ 2) ≤ d^2*(2*m*ε)

variable {F : ℝ × (ι → ℝ) → ℝ} {y₀ p : ι → ℝ} {T : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)}
    {r m ε δ ν d Q₀ : ℝ} {Q : ι → ℝ}

private theorem ratio {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d)
    (h : a ≤ b*c) (small : 4*b*e ≤ d^2*a) : e < d^2*c := by
  have hp : 0 < b := lt_of_le_of_ne hb (by intro he; rw [← he,zero_mul] at h; linarith)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [small,mul_le_mul_of_nonneg_left h (sq_nonneg d),
    show 0 < d^2*a by positivity]

theorem curvature (h : ContDiff ℝ 2 F)
    (b : Checks F y₀ p T r m ε δ ν d Q₀ Q) : Curvature (W y₀ T (slice F)) r m :=
  LanguageMatrix.curvature (smooth y₀ T (smooth_slice h)) b.diag

set_option maxHeartbeats 600000 in
theorem inward (h : ContDiff ℝ 2 F)
    (b : Checks F y₀ p T r m ε δ ν d Q₀ Q)
    {y : Y} (hy : y ∈ K (slice F) y₀ T r ε)
    {s : ℝ} (hs : s ∈ Icc 0 δ) (eq : slice F y = slice F y₀ + ε) :
    fixed F p (s,y) < 0 ∧ angular F (s,y) < 0 := by
  obtain ⟨⟨x,hx,rfl⟩,_⟩ := hy
  have bx := enclosure y₀ T hx
  have l := level h y₀ T b.lower (curvature h b) hx eq
  have hp := b.lower
  have ep := b.εpos
  have err := (LanguageColumn.squared h _ Q hs (b.mixed _ bx)).trans_lt
    (ratio (by positivity) (by unfold frobeniusSq; positivity) b.weight.1 l b.lateralWidth)
  constructor
  · apply neg_neg_of_pos
    exact positive b.weight.1 (fun i => cos ((y₀ + T x) i - p i)^4) _ _
      (fun i => ⟨b.metric _ bx i,by
        rw [← Even.pow_abs (⟨2,rfl⟩ : Even 4)]
        exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)⟩) err
  · apply neg_neg_of_pos
    simpa only [one_mul] using positive b.weight.1 (fun _ => 1) _ _
      (fun _ => ⟨b.weight.2,le_rfl⟩) err


/-- The strip has the tested width δ and the exact tested sublevel as
its base. Both vector fields are strictly inward along its lateral edge. -/
def strip (h : ContDiff ℝ 2 F) (b : Checks F y₀ p T r m ε δ ν d Q₀ Q) :
    Face.Strip (slice F) (normal F) (fixed F p) (angular F) y₀ := by
  have hv := smooth_slice h
  have H := curvature h b
  have dim : Module.finrank ℝ E = Module.finrank ℝ (ι → ℝ) := by
    rw [finrank_euclideanSpace,Module.finrank_pi]
  have inv := (certify y₀ T hv dim b.radius b.lower H b.center).1
  refine ⟨K (slice F) y₀ T r ε,compact hv y₀ T r ε,near hv y₀ T inv b.radius b.εpos,
    δ,b.width.1,by linarith [b.width.2,two_le_pi],ν/2,half_pos b.speed,
    slice F y₀ + ε,?_,sublevel hv y₀ T inv b.radius b.lower b.gap H b.center⟩
  intro y hy s hs
  refine ⟨?_,LanguageStrip.inward h b hy hs⟩
  obtain ⟨⟨x,hx,rfl⟩,_⟩ := hy
  have bx := enclosure y₀ T hx
  exact LanguageColumn.speed h _ (b.outward _ bx) hs (b.pure _ bx) b.normalWidth

end Divergence.LanguageStrip
