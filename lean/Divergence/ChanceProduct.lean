import Divergence.ChanceCoupled
import Mathlib.MeasureTheory.Constructions.Pi

/-! Arbitrary nonempty minibatches and independent Gaussian coordinates. -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Divergence.ChanceProduct
open ChanceCoupled ChanceNormal

variable {J I : Type*} [Fintype J]
local notation "E" => EuclideanSpace ℝ J

/-- A minibatch update uses the arithmetic mean of its sample gradients. -/
def meanGrad (F : I → E → ℝ) {n : ℕ} (s : Fin n → I) (x : E) (j : J) :=
  (∑ i, gradient (F (s i) ∘ angles) x j)/(n:ℝ)

/-- Slope component of the SGD update in the original Euclidean chart. -/
theorem minibatch {F : I → E → ℝ} {j : J} {c d : ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (F i)) (hc : 0 < c) (hp : ∀ i, strip (F i) j c d)
    (n : ℕ → ℕ) (samples : ∀ k, Fin (n k) → I) (hn : ∀ k, 0 < n k)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    (hs : Tendsto (fun N => ∑ k ∈ Finset.range N, η k) atTop atTop)
    {z : ℕ → E} (hz : z 0 j ≤ -d)
    (hu : ∀ k, z (k+1) j = z k j - η k * meanGrad F (samples k) (z k) j) :
    Tendsto (fun k => z k j) atTop atBot := by
  let D := fun x : ℝ => c/(1+x^2)
  let g := fun (k : ℕ) (x : ℝ) => max (D x) (meanGrad F (samples k) (z k) j)
  have hd : Continuous D := by unfold D; fun_prop (disch := intro x; positivity)
  have hb (k : ℕ) (h : z k j ≤ -d) : D (z k j) ≤ meanGrad F (samples k) (z k) j := by
    unfold meanGrad
    rw [le_div_iff₀ (by exact_mod_cast hn k)]
    calc
      D (z k j) * (n k:ℝ) = ∑ _i : Fin (n k), D (z k j) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => bound (hf _) (hp _) h
  have hi (k : ℕ) : z k j ≤ -d := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      rw [hu]
      exact (sub_le_self _ (mul_nonneg (hη k).le
        ((show 0 ≤ D (z k j) by unfold D; positivity).trans (hb k ih)))).trans ih
  refine Line.descent_to_bot _ η g D hd (fun x _ => by unfold D; positivity)
    (fun _ _ => le_max_left _ _) hη hs ?_
  intro k
  change z (k+1) j = z k j - η k * max (D (z k j)) _
  rw [max_eq_right (hb k (hi k)),hu]

/-- Divergence of a coordinate implies divergence of the Euclidean norm,
for continuous or discrete time. -/
theorem norm_diverges {T : Type*} {l : Filter T} {j : J} {z : T → E}
    (h : Tendsto (fun t => z t j) l atBot) : Tendsto (fun t => ‖z t‖) l atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [h.eventually (eventually_le_atBot (-b))] with t ht
  have hn := PiLp.norm_apply_le (z t) j
  rw [Real.norm_eq_abs] at hn
  linarith [neg_le_abs (z t j)]

/-- The union of all certified strips has this exact mass, independently
of dependence between the later updates. -/
theorem union_probability (s d : J → ℝ) (hs : ∀ j, 0 < s j) :
    (Measure.pi (fun j => normal (s j))).real {x : J → ℝ | ∃ j, x j ≤ -d j} =
      1-∏ j, Φ (d j / s j) := by
  let A := Set.univ.pi (fun j => Ioi (-d j))
  have ha : MeasurableSet A := MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  have eq : {x : J → ℝ | ∃ j, x j ≤ -d j} = Aᶜ := by
    ext x
    simp [A,Set.mem_pi]
  rw [eq,measureReal_compl ha,probReal_univ,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ => upper_tail (hs j) (d j)

/-- Apply to either flow or a fixed sequence of SGD updates. -/
theorem probability {T : Type*} {l : Filter T} (s d : J → ℝ) (hs : ∀ j, 0 < s j)
    (z : (J → ℝ) → T → E)
    (h : ∀ (x : J → ℝ) (j : J), x j ≤ -d j → Tendsto (fun t => z x t j) l atBot) :
    1-∏ j, Φ (d j / s j) ≤ (Measure.pi (fun j => normal (s j))).real
      {x | Tendsto (fun t => ‖z x t‖) l atTop} := by
  rw [← union_probability s d hs]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro x ⟨j,hj⟩
  exact norm_diverges (z := z x) (j := j) (h x j hj)

/-- Numerical uniform lower bound for the independent term of the eight-line
example, with allowance for the two neighboring interactions. -/
theorem eight_lines (w h interaction : ℝ) (hw : 0.52 ≤ w) (hh : 2 ≤ h)
    (hi : |interaction| ≤ 1/10) :
    0.05 < 2*(w+h)*(h*w-1)/(1+w^2)+interaction := by
  have h1 : 2*(w+2)*(2*w-1) ≤ 2*(w+h)*(h*w-1) :=
    mul_le_mul (by linarith) (by nlinarith) (by linarith) (by linarith)
  have h2 : 3/20 < 2*(w+h)*(h*w-1)/(1+w^2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ w-0.52 by linarith) (show 0 ≤ w+0.52 by linarith)]
  linarith [(abs_le.mp hi).1]

end Divergence.ChanceProduct
