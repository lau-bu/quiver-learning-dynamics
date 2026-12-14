import Divergence.LanguageAngles
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The finite next-byte objective. A projected hidden row and a
readout column give two fixed coordinates in each paired plane.
Index none designates the factor being tested. -/
open Real
noncomputable section
namespace Divergence.LanguageObjective
open LanguageAngles FaceSmoothSpeed

variable {ι I B : Type*}
local notation "X" => ℝ × (ι → ℝ)

/-- I indexes observations and B indexes byte classes. H and O are the
coordinates in each plane. In Appendix C all stored coefficients are
interpreted as exact real numbers, including the offset A for each
observation and class. -/
structure Data (ι I B : Type*) where
  H : I → Option ι → ℝ × ℝ
  O : Option ι → B → ℝ × ℝ
  A : I → B → ℝ
  target : I → B

def angle (j : Option ι) (x : X) := Option.elim j x.1 x.2

def line (u : ℝ × ℝ) (θ : ℝ) := u.1*cos θ + u.2*sin θ

def term (u v : ℝ × ℝ) (θ : ℝ) := line u θ * line v θ

theorem half_turn (u v : ℝ × ℝ) : Function.Periodic (term u v) π := by
  intro t
  simp only [term,line,sin_add_pi,cos_add_pi]
  ring

/-- Projection on the line perpendicular to the chart center. -/
def perpendicular (u : ℝ × ℝ) (p : ℝ) := -u.1 * sin p + u.2 * cos p

/-- Either chart endpoint gives the same product. This permits evaluation
at the stored center p without rounding p ± π/2. -/
theorem term_face (u v : ℝ × ℝ) (p : ℝ) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    term u v (p + σ * (π/2)) = perpendicular u p * perpendicular v p := by
  rcases hs with rfl | rfl <;>
    simp only [term, line, perpendicular, one_mul, neg_mul, ← sub_eq_add_neg,
      sin_add_pi_div_two, cos_add_pi_div_two, sin_sub_pi_div_two, cos_sub_pi_div_two] <;> ring

variable [Fintype ι] (D : Data ι I B)

/-- The k-th score for observation i in the certified objective. -/
def score (i : I) (k : B) (x : X) := D.A i k +
    ∑ j : Option ι, term (D.H i j) (D.O j k) (angle j x)

/-- The ideal readout with a common bias is the row-independent case. -/
theorem score_of_bias (b : B → ℝ) (h : ∀ i k, D.A i k = b k) (i : I) (k : B) (x : X) :
    score D i k x = b k + ∑ j : Option ι, term (D.H i j) (D.O j k) (angle j x) := by
  rw [score, h]

/-- Face scores used by the interval calculation, with the other angles
y left free. -/
theorem score_face (i : I) (k : B) (p : ℝ) (y : ι → ℝ) {σ : ℝ}
    (hs : σ = 1 ∨ σ = -1) :
    score D i k (p + σ * (π/2), y) =
      D.A i k + (perpendicular (D.H i none) p * perpendicular (D.O none k) p +
        ∑ j : ι, term (D.H i (some j)) (D.O (some j) k) (y j)) := by
  rw [score, Fintype.sum_option]
  exact congrArg (fun a => D.A i k + (a +
    ∑ j : ι, term (D.H i (some j)) (D.O (some j) k) (y j)))
    (term_face _ _ p hs)

/-- The mean negative log probability of the observed byte. -/
def objective [Fintype I] [Fintype B] (x : X) :=
  (∑ i : I, (log (∑ k : B, exp (score D i k x)) - score D i (D.target i) x)) /
    (Fintype.card I : ℝ)

theorem score_smooth (i : I) (k : B) : ContDiff ℝ 2 (score D i k) := by
  apply ContDiff.add contDiff_const
  refine ContDiff.sum (f := fun j x => term (D.H i j) (D.O j k) (angle j x)) ?_
  intro j _
  have ha : ContDiff ℝ 2 (angle j) := by
    cases j with
    | none => exact contDiff_fst
    | some j => exact (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  unfold term line
  fun_prop

theorem smooth [Fintype I] [Fintype B] [Nonempty B] :
    ContDiff ℝ 2 (objective D) := by
  apply ContDiff.div_const
  refine ContDiff.sum (f := fun i x =>
    log (∑ k : B, exp (score D i k x)) - score D i (D.target i) x) ?_
  intro i _
  have e : ContDiff ℝ 2 (fun x => ∑ k : B, exp (score D i k x)) :=
    ContDiff.sum (f := fun k x => exp (score D i k x)) fun k _ => (score_smooth D i k).exp
  exact (e.log (fun x => (Finset.sum_pos (fun k _ => exp_pos (score D i k x))
    Finset.univ_nonempty).ne')).sub (score_smooth D i (D.target i))

theorem periodic [Fintype I] [Fintype B] : Periodic (objective D) := by
  intro n x
  have same (i : I) (k : B) : score D i k (split (x+shift n)) = score D i k (split x) := by
    unfold score
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have e : angle j (split (x + shift n)) = angle j (split x) + n j • π := by
      cases j <;> rfl
    rw [e]
    exact (half_turn _ _).zsmul (n j) _
  simp only [objective,same]

end Divergence.LanguageObjective
