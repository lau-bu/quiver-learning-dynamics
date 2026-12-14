import Divergence.EnlargedSector

/-! Invariance of the actual product law under the orientation change.
This transfers probability estimates back to the original parameters. -/
open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace Divergence.EnlargedSymmetry
open EnlargedMeasure ChanceNormal EnlargedStarts
variable {J κ : Type} [Fintype J] [Fintype κ]
local notation "U" => EuclideanSpace ℝ κ
local notation "E" => EuclideanSpace ℝ (κ ⊕ (J ⊕ J))

theorem symmetry {ε : ℝ} (he : ε ^ 2 = 1) (s : ℝ) :
    (normal s).map (ε * ·) = normal s := by
  have hp : NNReal.mk (ε^2) (sq_nonneg _) = 1 := by ext; exact he
  unfold normal
  rw [gaussianReal_map_const_mul,hp,mul_zero,one_mul]

theorem orient {ε : ℝ} (he : ε ^ 2 = 1) (s t : ℝ)
    {μ : Measure U} [IsProbabilityMeasure μ] {V : Set E} (hv : IsOpen V) :
    prob (Transfer.changeSign ε ⁻¹' V) μ s t = prob V μ s t := by
  let f := Prod.map (fun x : ℝ => ε*x) (fun x : ℝ => ε*x)
  let g := fun z : J → ℝ × ℝ => fun j => f (z j)
  let h := Prod.map g (@id U)
  let ν := Measure.pi (fun _ : J => law s t)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := measurable_pi_lambda _ (fun j => hf.comp (measurable_pi_apply j))
  have hh : Measurable h := hg.prodMap measurable_id
  have hsym : (law s t).map f = law s t := by
    unfold f law
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),symmetry he,symmetry he]
  have hpi : ν.map g = ν := by
    unfold ν g
    rw [Measure.pi_map_pi (f := fun _ => f) (fun _ => hf.aemeasurable)]
    simp only [hsym]
  have hinv : (ν.prod μ).map h = ν.prod μ := by
    unfold h
    rw [← Measure.map_prod_map _ _ hg measurable_id,hpi,Measure.map_id]
  have eq : event (Transfer.changeSign ε ⁻¹' V) = h ⁻¹' event V := by
    ext p
    let z := fun j => (p.1 j).2
    let w := fun j => (p.1 j).1
    have hp : Transfer.changeSign ε (point p.2 w z) =
        point p.2 (fun j => ε*w j) (fun j => ε*z j) := by
      ext i
      rcases i with i|i|i
      · change 1 * p.2 i = p.2 i
        exact one_mul _
      · rfl
      · rfl
    change Transfer.changeSign ε (point p.2 w z) ∈ V ↔
      point p.2 (fun j => ε*w j) (fun j => ε*z j) ∈ V
    rw [hp]
  unfold prob
  rw [eq,measureReal_def,measureReal_def,← Measure.map_apply hh (measurable hv)]
  exact congrArg (fun ν' : Measure ((J → ℝ × ℝ) × U) => (ν' (event V)).toReal) hinv

def allLarge (J : Type) [Fintype J] (κ : Type) [Fintype κ] (ε : ℝ) :
    Set (EuclideanSpace ℝ (κ ⊕ (J ⊕ J))) :=
  {p | ∀ j, 1 < ε * Coordinates.w j p}

theorem compare {ε s C : ℝ} (J : Type) [Fintype J] (μ : Measure U)
    [IsProbabilityMeasure μ] (he : ε^2 = 1) (hs : 0 < s) (hC : 0 < C)
    (hsC : (Fintype.card J : ℝ)*s^2 ≤ C) :
    prob (allLarge J κ ε) μ s s = Φ (-1/s) ^ Fintype.card J ∧
    Φ (-1/s) ^ Fintype.card J ≤ exp (-((Fintype.card J : ℝ)^2)/(2*C)) := by
  let V : Set (EuclideanSpace ℝ (κ ⊕ (J ⊕ J))) := {x | ∀ j, 1 < Coordinates.w j x}
  have hv : IsOpen V := by
    unfold V
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Coordinates.w_continuous j)
  have h := comparison (t := s) J hs hC hsC
  refine ⟨?_,h.2⟩
  change prob (Transfer.changeSign ε ⁻¹' V) μ s s = _
  rw [orient he _ _ hv,← h.1]
  unfold prob
  rw [show event V = {z : J → ℝ × ℝ | ∀ j, 1 < (z j).1} ×ˢ (Set.univ : Set U) by
    ext p; exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩,
    measureReal_def,Measure.prod_prod,measure_univ,mul_one]
  rfl

end Divergence.EnlargedSymmetry
