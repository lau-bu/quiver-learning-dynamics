import Divergence.BoolQBoth
import Divergence.PeriodicFlow

/-! The normalized coordinates of the Euclidean reconstruction model
lie in a compact box. Its continuous loss therefore gives a lower
bound on the entire fixed chart. -/
open Real Set
noncomputable section
namespace Divergence.BoolQBounded
open BoolQGradient BoolQAngular BoolQCompact
open BoolQEuclidean (E)

/-- Bounds for three coordinates on the unit sphere. -/
theorem bounds {a b d : ℝ} (h : a^2+b^2+d^2 = 1) :
    (-1:ℝ) ≤ a ∧ -1 ≤ b ∧ -1 ≤ d ∧ a ≤ 1 ∧ b ≤ 1 ∧ d ≤ 1 := by
  have ha : a^2 ≤ 1 := by nlinarith [sq_nonneg b,sq_nonneg d]
  have hb : b^2 ≤ 1 := by nlinarith [sq_nonneg a,sq_nonneg d]
  have hd : d^2 ≤ 1 := by nlinarith [sq_nonneg a,sq_nonneg b]
  have step (x : ℝ) (hx : x^2 ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith
  exact ⟨(step a ha).1,(step b hb).1,(step d hd).1,(step a ha).2,(step b hb).2,(step d hd).2⟩

variable (q : Profile) (c : Arc) (same : Compatible c q) (C : ℝ)

/-- The fixed chart denominator is strictly positive everywhere. -/
theorem smooth (hM : ContDiff ℝ 2 q.M) :
    ContDiff ℝ 2 (BoolQEuclidean.loss q C) := by
  have co (i : Fin 3) : ContDiff ℝ 2 (fun x : E => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have n : ContDiff ℝ 2 (fun x : E => num q (x 0) (x 1) (x 2)) := by
    unfold num
    fun_prop
  have d : ContDiff ℝ 2 (fun x : E => BoolQField.den (x 0) (x 1) (x 2)) := by
    unfold BoolQField.den
    fun_prop
  exact (contDiff_const.sub (n.div d (fun x => by unfold BoolQField.den; positivity))).div_const 4

include same in
/-- Normalization and the agreement of the two losses transfer
a compact lower bound to the noncompact chart. -/
theorem lower (cm : Continuous c.m) :
    BddBelow (range (BoolQEuclidean.loss q C)) := by
  let K : Set BoolQBoth.Model := Icc (-(π/2),-1,-1,-1) (π/2,1,1,1)
  let F : BoolQBoth.Model → ℝ := fun v => loss c C v.1 v.2.1 v.2.2.1 v.2.2.2
  have hF : Continuous F := by unfold F loss k g; fun_prop
  apply ((show IsCompact K from isCompact_Icc).image hF).bddBelow.mono
  rintro _ ⟨x,rfl⟩
  let p := pivot (x 0) (x 1) (x 2)
  obtain ⟨a,b,d,e,f,g'⟩ := bounds (normalized (x 0) (x 1) (x 2)).2.2
  refine ⟨(arctan (x 0),p*x 1*√(1+x 0^2),p*x 2,p),?_,agrees c q same C _ _ _⟩
  exact ⟨⟨(neg_pi_div_two_lt_arctan _).le,a,b,d⟩,⟨(arctan_lt_pi_div_two _).le,e,f,g'⟩⟩

include same in
/-- The Euclidean gradient flow exists uniquely for all forward time. -/
theorem exists_flow (hM : ContDiff ℝ 2 q.M) (cm : Continuous c.m) (x : E) :
    ∃ θ : ℝ → E, θ 0 = x ∧
      (∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (BoolQEuclidean.loss q C) (θ t)) t) ∧
      ∀ (α : ℝ → E) (T : ℝ), α 0 = x →
        (∀ r ∈ Icc 0 T, HasDerivAt α (-gradient (BoolQEuclidean.loss q C) (α r)) r) →
        EqOn θ α (Icc 0 T) :=
  PeriodicFlow.gradient_global (smooth q C hM) (lower q c same C cm) x

end Divergence.BoolQBounded
