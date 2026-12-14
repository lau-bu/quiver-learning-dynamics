import BoxCheck
import PaperCheck
import BoolQRows
import Divergence.BoxPaper

/-! Proposition 13 for the same fitting rows as Corollary 12. The two
compiler-assisted premises check disjoint tasks: the fitting data and
the probability enclosure. No sampling of initial points is used. -/
open MeasureTheory ProbabilityTheory
namespace Divergence.BoxExample
open BoxProbability BoxDraw ChanceGaussianMass

theorem run16 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → ℝ × ℝ} {H : Ω → (ℝ × ℝ) × ℝ}
    (hG : MeasurePreserving G μ (γ.prod γ))
    (hH : MeasurePreserving H μ ((γ.prod γ).prod γ)) (hI : IndepFun G H μ) :
    0.00034887 < μ.real {ω | event (G ω) (H ω)} ∧
    μ.real {ω | event (G ω) (H ω)} < 0.00034941 ∧
    ∃ (q : BoolQGradient.Profile) (c : BoolQAngular.Arc),
      (∀ x : BoolQEuclidean.E, let v := BoolQBoth.model x
        BoolQEuclidean.loss q (NumLoss.constant BoolQRows.fitting) x =
          NumReal.mean BoolQRows.fitting (fun a => NumLoss.mse a v.1 v.2.1 v.2.2.1 v.2.2.2)) ∧
      NumExact.Euclidean q c (NumLoss.constant BoolQRows.fitting) ∧
      μ.real {ω | event (G ω) (H ω)} ≤ μ.real {ω | event (G ω) (H ω) ∧
        diverges q (NumLoss.constant BoolQRows.fitting) (draw (G ω) (H ω))} := by
  obtain ⟨_,q,c,_,_,_,_,loss,hf,_⟩ := NumEnd.corollary BoolQRows.fitting BoolQRows.passed
  obtain ⟨lo,hi⟩ := BoxPaper.gaussian hG hH hI PaperCheck.bounds
  refine ⟨lo,hi,q,c,loss,hf,measureReal_mono ?_⟩
  intro ω hw
  obtain ⟨θ,hθ,dθ,_,_,_,hd,_⟩ := hf _ hw.2.2.2.2.2
  exact ⟨hw,θ,hθ,dθ,hd⟩

#print axioms run16

/-- Independent arithmetic over the shorter interval, without a second
use of the fitting rows or the Appendix E.3 grid. -/
theorem alternate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → ℝ × ℝ} {H : Ω → (ℝ × ℝ) × ℝ}
    (hG : MeasurePreserving G μ (γ.prod γ))
    (hH : MeasurePreserving H μ ((γ.prod γ).prod γ)) (hI : IndepFun G H μ) :
    0.00034887 < μ.real {ω | event (G ω) (H ω)} ∧
    μ.real {ω | event (G ω) (H ω)} < 0.00034941 :=
  BoxDraw.gaussian hG hH hI BoxCheck.bounds

#print axioms alternate
end Divergence.BoxExample
