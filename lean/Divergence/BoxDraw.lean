import Divergence.BoxProbability
import Divergence.ChanceGaussian

/-! Proposition 13. We choose the denominator in the run 16 chart in
case of a tie. Every tie has probability zero. The normalization is
written in components, so it does not require a choice of basis. -/
open Real MeasureTheory ProbabilityTheory
noncomputable section
namespace Divergence.BoxDraw
open BoxProbability ChanceGaussianMass

def len (g : ℝ × ℝ) := √(g.1^2 + g.2^2)
def arrow (g : ℝ × ℝ) (h : (ℝ × ℝ) × ℝ) := (g.2 / len g) * h.1.1
def draw (g : ℝ × ℝ) (h : (ℝ × ℝ) × ℝ) : BoolQEuclidean.E :=
  WithLp.toLp 2 ![g.1/g.2,arrow g h/h.2,-h.1.2/h.2]

def event (g : ℝ × ℝ) (h : (ℝ × ℝ) × ℝ) :=
  g.2 ≠ 0 ∧ h.2 ≠ 0 ∧ |g.1| ≤ |g.2| ∧
  |arrow g h| ≤ |h.2| ∧ |h.1.2| ≤ |h.2| ∧ NumExact.inside (draw g h)

theorem model (g : ℝ × ℝ) (h : (ℝ × ℝ) × ℝ) (hg : g.2 ≠ 0) :
    draw g h = start (g.1/g.2) ((if 0 ≤ g.2 then h.1.1 else -h.1.1)/h.2) (-h.1.2/h.2) := by
  have hr := BoxBand.rad_pos (g.1/g.2)
  have eq : len g = |g.2| * BoxGrid.radius (g.1/g.2) := by
    unfold len BoxGrid.radius
    rw [← Real.sqrt_sq_eq_abs g.2, ← sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
    ring
  have he : arrow g h / h.2 =
      ((if 0 ≤ g.2 then h.1.1 else -h.1.1)/h.2)/BoxGrid.radius (g.1/g.2) := by
    unfold arrow
    rw [eq]
    split_ifs with hp
    · rw [abs_of_nonneg hp]
      field_simp
    · rw [abs_of_neg (lt_of_not_ge hp)]
      field_simp
  unfold draw start
  rw [he]

theorem selected_iff (g : ℝ × ℝ) (h : (ℝ × ℝ) × ℝ) :
    event g h ↔ BoxBand.hit (g.1/g.2)
      ((if 0 ≤ g.2 then h.1.1 else -h.1.1)/h.2) (-h.1.2/h.2) := by
  by_cases hg : g.2 = 0
  · simp [event,hg,BoxBand.hit,BoolQ.box,BoolQ.tail]
    norm_num
  by_cases hh : h.2 = 0
  · simp [event,hh,BoxBand.hit,BoolQ.box,BoolQ.tail]
    norm_num
    intros
    linarith
  have ha := congrArg (fun x : BoolQEuclidean.E => x 1) (model g h hg)
  change arrow g h / h.2 =
    ((if 0 ≤ g.2 then h.1.1 else -h.1.1)/h.2)/BoxGrid.radius (g.1/g.2) at ha
  unfold event BoxBand.hit
  rw [← ha,abs_div,abs_div,abs_div,abs_neg,div_le_one (abs_pos.mpr hg),
    div_le_one (abs_pos.mpr hh),div_le_one (abs_pos.mpr hh)]
  simp only [hg,hh,ne_eq,not_false_eq_true,true_and]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G : Ω → ℝ × ℝ} {H : Ω → (ℝ × ℝ) × ℝ}

theorem gaussian (hG : MeasurePreserving G μ (γ.prod γ))
    (hH : MeasurePreserving H μ ((γ.prod γ).prod γ)) (hI : IndepFun G H μ)
    (ok : BoxGrid.passed = true) :
    0.00034887 < μ.real {ω | event (G ω) (H ω)} ∧
    μ.real {ω | event (G ω) (H ω)} < 0.00034941 := by
  simp_rw [selected_iff]
  exact enclosure (ChanceGaussian.ratios hG hH hI) ok

theorem divergence (hG : MeasurePreserving G μ (γ.prod γ))
    (hH : MeasurePreserving H μ ((γ.prod γ).prod γ)) (hI : IndepFun G H μ)
    (ok : BoxGrid.passed = true)
    {q : BoolQGradient.Profile} {c : BoolQAngular.Arc} {C : ℝ} (hf : NumExact.Euclidean q c C) :
    0.00034887 < μ.real {ω | event (G ω) (H ω)} ∧
    μ.real {ω | event (G ω) (H ω)} < 0.00034941 ∧
    μ.real {ω | event (G ω) (H ω)} ≤ μ.real {ω |
      diverges q C (draw (G ω) (H ω))} := by
  obtain ⟨lo,hi⟩ := gaussian hG hH hI ok
  refine ⟨lo,hi,measureReal_mono ?_⟩
  intro ω hw
  obtain ⟨θ,hθ,dθ,_,_,_,hd,_⟩ := hf _ hw.2.2.2.2.2
  exact ⟨θ,hθ,dθ,hd⟩

end Divergence.BoxDraw
