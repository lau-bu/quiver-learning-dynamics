import Divergence.EnlargedProbability

/-! Proposition 1 in the notation of the manuscript. For the affine
coordinates the law is specified by the nonsingular Gaussian density,
with a free mean and an invertible whitening map. Its normalizing
constant is fixed by total probability one. -/
open Real MeasureTheory
noncomputable section
namespace Divergence.EnlargedGaussian
open Generic TheoremOne EnlargedRegression EnlargedMeasure EnlargedRectangle
open EnlargedNormal EnlargedProbability EnlargedSymmetry

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
local notation "U" => EuclideanSpace ℝ (Option κ)
variable {σ : ℝ → ℝ} {d : Data ι κ} {D δ : ℝ}

/-- An invertible whitening map B represents covariance (BᵀB)⁻¹.
Equivalently the density is proportional to exp(-‖B (x-b)‖²/2). -/
def nonsingularGaussian (μ : Measure U) : Prop :=
  ∃ (b : U) (B : U ≃L[ℝ] U) (c : ℝ), 0 < c ∧
    ∀ D, MeasurableSet D → μ.real D = ∫ x in D, c * exp (-‖B (x - b)‖^2 / 2)

omit [DecidableEq κ] in
theorem density (μ : Measure U) [IsProbabilityMeasure μ] (h : nonsingularGaussian μ) :
    positiveDensity μ := by
  obtain ⟨b,B,c,hc,he⟩ := h
  let f : U → ℝ := fun x => c * exp (-‖B (x-b)‖^2 / 2)
  have hi : Integrable f := by
    by_contra hi
    have htotal : μ.real Set.univ = ∫ x in Set.univ, f x := he Set.univ MeasurableSet.univ
    rw [probReal_univ,setIntegral_univ,integral_undef hi] at htotal
    exact one_ne_zero htotal
  exact ⟨f,by unfold f; fun_prop,fun x => mul_pos hc (exp_pos _),hi,he⟩

/-- The variance of the output coordinate in the unequal-variance case. -/
theorem variance (J : Type) [Fintype J] [Nonempty J] :
    scale J^2 = 1/(Fintype.card J : ℝ) := by
  unfold scale
  rw [inv_pow,Real.sq_sqrt (by positivity),one_div]

/-- Theorem 1(ii) and Proposition 1 for the very same regions.
Expand estimates to see the probability bounds and the linear remainder
bound in the logarithmic estimate. -/
theorem proposition (hσ : ContDiff ℝ 3 σ) (h0 : σ 0 = 0) (hb : deriv σ 0 ≠ 0)
    (hd : good σ d) :
    ∃ D > 0, ∃ δ > 0, (∀ (J : Type) [Fintype J] [Nonempty J], conclusions J σ d D δ) ∧
      ∀ (μ : Measure U) [IsProbabilityMeasure μ], nonsingularGaussian μ →
        estimates σ d D δ μ := by
  obtain ⟨D,hD,δ,hδ,h,prob⟩ := EnlargedProbability.proposition (hσ.of_le (by decide)) h0 hb hd
  exact ⟨D,hD,δ,hδ,h,fun μ _ hμ => prob μ (density μ hμ)⟩

/-- Eventually the enlarged region has greater probability than every
region requiring all signed output weights to be above one. -/
theorem improvement (μ : Measure U) [IsProbabilityMeasure μ] (hp : estimates σ d D δ μ)
    {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J] [Nonempty J], N ≤ Fintype.card J →
    ∀ s : ℝ, 0 < s → c₀ ≤ Fintype.card J*s^2 → Fintype.card J*s^2 ≤ C₀ →
    let ε := Real.sign (gamma (deriv σ 0) (deriv (deriv σ) 0) d)
    ∀ S ⊆ allLarge J (Option κ) ε, prob S μ s s < prob (region J σ d D δ) μ s s := by
  obtain ⟨C,hc',h⟩ := hp c₀ C₀ hc hC
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C₀*C)
  refine ⟨N,?_⟩
  intro J _ _ hn s hs hlo hhi ε S hS
  obtain ⟨hlo',_,hprob,htail⟩ := (h J).1 s hs hlo hhi
  have hlt := hN.trans_le (show (N:ℝ) ≤ (Fintype.card J:ℝ) by exact_mod_cast hn)
  have hcomp : exp (-((Fintype.card J:ℝ)^2)/(2*C₀)) < exp (-C*Fintype.card J) := by
    rw [exp_lt_exp,div_lt_iff₀ (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right hlt (by positivity : 0 < (Fintype.card J:ℝ))]
  have hmono : prob S μ s s ≤ prob (allLarge J (Option κ) ε) μ s s :=
    measureReal_mono (fun _ h => hS h)
  exact hmono.trans_lt (hprob.le.trans_lt (htail.trans_lt (hcomp.trans_le hlo')))

end Divergence.EnlargedGaussian
