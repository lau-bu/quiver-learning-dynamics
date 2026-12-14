import Divergence.EnlargedLower
import Divergence.EnlargedDecay
import Divergence.EnlargedSymmetry
import Divergence.MatrixChanceSector

/-! Proposition 1. We work with any fixed affine law admitting a continuous,
everywhere positive density. We show the two estimates for every positive
width, with an explicit linear bound for the logarithmic remainder. -/
open Set Real MeasureTheory
noncomputable section
namespace Divergence.EnlargedProbability
open Generic TheoremOne EnlargedRegression EnlargedMeasure EnlargedRectangle
open EnlargedNormal EnlargedDecay EnlargedSymmetry ChanceNormal

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
local notation "U" => EuclideanSpace ℝ (Option κ)
variable {σ : ℝ → ℝ} {d : Data ι κ} {D δ : ℝ}

/-- The probability space in prob is the product of independent pairs
and an independent random affine parameter. The pair arguments are the
standard deviations of the output and input weights respectively. -/
def estimates (σ : ℝ → ℝ) (d : Data ι κ) (D δ : ℝ) (μ : Measure U) : Prop :=
  ∀ c₀ C₀ : ℝ, 0 < c₀ → 0 < C₀ →
  ∃ C > 0, ∀ (J : Type) [Fintype J] [Nonempty J],
    let V := region J σ d D δ
    let m := Fintype.card J
    let ε := Real.sign (gamma (deriv σ 0) (deriv (deriv σ) 0) d)
    (∀ s : ℝ, 0 < s → c₀ ≤ m*s^2 → m*s^2 ≤ C₀ →
      exp (-C*m) ≤ prob V μ s s ∧ prob V μ s s ≤ (1/4)^m ∧
      prob (allLarge J (Option κ) ε) μ s s = Φ (-1/s) ^ m ∧
      Φ (-1/s) ^ m ≤ exp (-((m:ℝ)^2)/(2*C₀))) ∧
    (0 < prob V μ (scale J) 1 ∧
      |log (prob V μ (scale J) 1) + (m:ℝ)*log m/2| ≤ C*m)

theorem of_region (ν : Measure U) [IsProbabilityMeasure ν] (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    (hb : deriv σ 0 ≠ 0) (hd : good σ d) (hD : 0 < D) (hδ : 0 < δ)
    (hop : ∀ (J : Type) [Fintype J] [Nonempty J], IsOpen (region J σ d D δ))
    (hν : positiveDensity ν) : estimates σ d D δ ν := by
  have ht := DataBridge.tests d hb hd.1 hd.2
  let ε := Real.sign (gamma (deriv σ 0) (deriv (deriv σ) 0) d)
  have he : ε ^ 2 = 1 := by
    have hsign : ε = -1 ∨ ε = 1 := Real.sign_apply_eq_of_ne_zero _ hd.2
    rcases hsign with h|h <;> simp [h]
  intro c₀ C₀ hc hC
  let B := max 1 (Real.sqrt c₀)⁻¹
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨q,hq,p,hp,lower⟩ := EnlargedLower.lower (μ := ν)
    (DataBridge.X d) (DataBridge.beta d (deriv σ 0)) (labels d) (DataBridge.r d)
    hσ h0 he ht.2.2.1 ht.2.1 hD hδ (zero_lt_one.trans_le hB) hν
  let k := Module.finrank ℝ U
  let q₀ := q*(Real.sqrt C₀)⁻¹*(Real.sqrt C₀)⁻¹
  have hq₀ : 0 < q₀ := by unfold q₀; positivity
  let C := max (cost p q₀ k) (cost p q k + |log 2|)
  refine ⟨C,(cost_pos p q₀ k).trans_le (le_max_left _ _),?_⟩
  intro J _ _ V m _
  let M := Coordinates.model J (DataBridge.X d) (DataBridge.beta d (deriv σ 0))
    (labels d) (DataBridge.r d) ε σ
  let W := EnlargedRegion.V M D δ
  have hw : IsOpen W := by
    let P := Transfer.changeSign (κ := Option κ) (J := J) ε
    have hv : IsOpen (P ⁻¹' (P ⁻¹' W)) := (hop J).preimage P.continuous
    rwa [show P ⁻¹' (P ⁻¹' W) = W from Set.ext (fun x => by
      simp only [P,mem_preimage,Transfer.twice he])] at hv
  have eq (s t : ℝ) : prob V ν s t = prob W ν s t  := orient (μ := ν) he s t hw
  have hu (s t : ℝ) : prob W ν s t ≤ ((law s t).real {p | |p.2| < p.1}) ^ m :=
    upper (μ := ν) (fun _ hx => hx.2.2.2.2.1)
  obtain ⟨hsc,hsc1,_⟩ := sizes J
  constructor
  · intro s hs hlo hhi
    obtain ⟨hl,hr⟩ := ratios J hs hc hC hlo hhi
    have hb' : scale J/s ≤ B := hr.trans (le_max_right _ _)
    rw [eq]
    refine ⟨?_,(hu s s).trans (pow_le_pow_left₀ measureReal_nonneg (EnlargedSector.quarter s) m),
      EnlargedSymmetry.compare J ν he hs hC hhi⟩
    have hsmall : q₀ ≤ q*(scale J/s)*(scale J/s) := by
      unfold q₀
      gcongr
    have hle : exp (-C*m) ≤ exp (-cost p q₀ k*m) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (by positivity))
    refine (hle.trans (polynomial J hp hq₀ k)).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀.le hsmall m)
      (by positivity : 0 ≤ p * scale J ^ k)).trans (lower hs hs hb' hb' hw)
  · rw [eq]
    have hl := lower (J := J) hsc one_pos (by rw [div_self hsc.ne']; exact hB)
      (by rw [div_one]; exact hsc1.trans hB) hw
    rw [div_self hsc.ne',mul_one,div_one] at hl
    have hb' := (hu (scale J) 1).trans (pow_le_pow_left₀ measureReal_nonneg
      (MatrixChanceSector.mixed hsc) m)
    obtain ⟨hp',hle⟩ := mixed hp hq k hl hb'
    exact ⟨hp',hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- Simultaneous conclusions of the strengthened Theorem 1(ii) and
Proposition 1. The same open set works for both laws and all widths. -/
theorem proposition (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hd : good σ d) :
    ∃ D > 0, ∃ δ > 0, (∀ (J : Type) [Fintype J] [Nonempty J], conclusions J σ d D δ) ∧
      ∀ (μ : Measure U) [IsProbabilityMeasure μ], positiveDensity μ → estimates σ d D δ μ := by
  obtain ⟨D,hD,δ,hδ,h⟩ := EnlargedRegression.for_data hσ h0 hb d hd
  exact ⟨D,hD,δ,hδ,h,fun μ _ hμ => of_region μ hσ h0 hb hd hD hδ (fun J _ _ => (h J).1) hμ⟩

end Divergence.EnlargedProbability
