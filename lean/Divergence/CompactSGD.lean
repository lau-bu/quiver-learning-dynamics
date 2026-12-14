import Divergence.Training
import Divergence.Retraction

/-! A single statement of Theorem 2. The index space A is the closed
unit tangent disk bundle. A point a represents a direction at base a,
with coordinates v a in a measurable orthonormal frame. The compact
space A keeps its bundle topology. No global continuous frame is needed.
The derivative at zero is the identity property of the retraction
paired with the differential of F. -/

noncomputable section
namespace Divergence.CompactSGD
open Filter Topology Finset MeasureTheory
open scoped RealInnerProductSpace ProbabilityTheory

variable {M A E : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace A] [CompactSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Theorem 2 with the smooth inputs written along tangent rays. The
constant is chosen before the probability law, iterates, sample bound
and step sizes. For each realized step, a represents −G/B. -/
theorem theorem_two (base : A → M) (v : A → E) (R : A → ℝ → M)
    (F : M → ℝ) (p : M → E) (r : ℝ)
    (hF : Continuous F) (hp : StronglyMeasurable p) (hg : Continuous fun y => ‖p y‖)
    (hr : Retraction.Regular base R F r)
    (hd : ∀ a, deriv (fun s => F (R a s)) 0 = ⟪p (base a), v a⟫) :
    ∃ L ≥ (0 : ℝ), ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ) (x : ℕ → Ω → M) (G : ℕ → Ω → E) (η : ℕ → ℝ) (B : ℝ),
      (∀ n, Measurable[ℱ n] (x n)) → (∀ n, StronglyMeasurable[ℱ (n+1)] (G n)) →
      (∀ n, μ[G n | ℱ n] =ᵐ[μ] fun ω => p (x n ω)) →
      0 < B → (∀ n, ∀ᵐ ω ∂μ, ‖G n ω‖ ≤ B) →
      (∀ n, 0 < η n * B ∧ η n * B ≤ r) →
      Tendsto (fun n => ∑ k ∈ range n, η k) atTop atTop →
      Summable (fun n => η n ^ 2) →
      (∀ n, ∀ᵐ ω ∂μ, ∃ a, base a = x n ω ∧ B • v a = -G n ω ∧
        x (n+1) ω = R a (η n * B)) →
      Training.Limits μ x F p ∧ Training.Estimate μ x F p η L B := by
  obtain ⟨L,hL,C,hC,est⟩ := Retraction.uniform hr
  refine ⟨L,hL,?_⟩
  intro μ _ ℱ x G η B hx hG hu hB hb hη hdiv hs step
  have pos (n) : 0 < η n := pos_of_mul_pos_left (hη n).1 hB.le
  refine Training.from_steps (ℱ := ℱ) F p hF hp hg x G η L (C * B) B hx hG hu hB hb
    pos hdiv hs hL (mul_nonneg hC hB.le) ?_ ?_
  · intro n
    filter_upwards [step n] with ω hw
    obtain ⟨a,ha,hv,hn⟩ := hw
    have h := (est a _ ⟨(hη n).1.le,(hη n).2⟩).1
    rw [hd a, ha] at h
    have id : B * ⟪p (x n ω), v a⟫ = -⟪p (x n ω), G n ω⟫ := by
      rw [← real_inner_smul_right, hv, inner_neg_right]
    rw [hn]
    linarith only [h, congrArg (fun z : ℝ => η n * z) id]
  · intro n
    filter_upwards [step n] with ω hw
    obtain ⟨a,ha,_,hn⟩ := hw
    rw [hn, ← ha]
    exact (est a _ ⟨(hη n).1.le,(hη n).2⟩).2.trans_eq (by ring)

end Divergence.CompactSGD
