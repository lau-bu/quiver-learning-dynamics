import Divergence.MatrixChanceFull
open Real Set Filter MeasureTheory ProbabilityTheory
open Divergence.PairedChart Divergence.PairedBound Divergence.MatrixChanceAngles
open Divergence.MatrixChanceDiagonal Divergence.MatrixChanceFull
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
namespace Divergence.MatrixChanceAxes
variable {r : ℕ}
set_option maxHeartbeats 1000000

/-- A row with the two indicated coefficients in the j-th principal plane. -/
def row (p q : Fin r → ℝ) : Matrix (Fin r) (Fin (2*r)) ℝ :=
  Matrix.of fun j i => (if i = first j then p j else 0) + (if i = second j then q j else 0)

theorem row_first (p q : Fin r → ℝ) (j k : Fin r) :
    row p q k (first j) = if k = j then p k else 0 := by
  have ne : first j ≠ second k := by
    intro e
    have h : 2*j.val = 2*k.val + 1 := congrArg Fin.val e
    omega
  have eq : first j = first k ↔ k = j := by
    constructor
    · intro e
      have h : 2*j.val = 2*k.val := congrArg Fin.val e
      omega
    · rintro rfl; rfl
  simp [row,ne,eq]

theorem row_second (p q : Fin r → ℝ) (j k : Fin r) :
    row p q k (second j) = if k = j then q k else 0 := by
  have ne : second j ≠ first k := by
    intro e
    have h : 2*j.val+1 = 2*k.val := congrArg Fin.val e
    omega
  have eq : second j = second k ↔ k = j := by
    constructor
    · intro e
      have h : 2*j.val+1 = 2*k.val+1 := congrArg Fin.val e
      omega
    · rintro rfl; rfl
  simp [row,ne,eq]

theorem product (p q f g : Fin r → ℝ) (j k : Fin r) :
    (row p q * (row f g)ᵀ) j k =
      if j = k then p j * f j + q j * g j else 0 := by
  rw [Matrix.mul_apply]
  change (∑ i, ((if i = first j then p j else 0) + (if i = second j then q j else 0))
    * row f g k i) = _
  simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ, if_true, row_first, row_second]
  by_cases e : j=k
  · subst k; simp
  · simp [e,Ne.symm e]

theorem split (i : Fin (2*r)) : ∃ j, i = first j ∨ i = second j := by
  refine ⟨⟨i.val/2,by omega⟩,?_⟩
  by_cases h : i.val = 2 * (i.val/2)
  · exact Or.inl (Fin.ext h)
  · right
    apply Fin.ext
    change i.val = 2 * (i.val/2) + 1
    omega

theorem columns (p q : Fin r → ℝ) (norm : ∀ i, p i ^ 2 + q i ^ 2 = 1) :
    (row p q)ᵀ * row p q + (row (-q) p)ᵀ * row (-q) p = 1 := by
  ext i l
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  obtain ⟨j,rfl|rfl⟩ := split i <;> obtain ⟨k,rfl|rfl⟩ := split l <;>
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] <;>
    try
      intro b _ ne
      simp [row_first,row_second,ne]
  all_goals
    by_cases e : j=k
    · subst k
      have ne : first j ≠ second j := by simp [first,second]
      simp [row_first,row_second,ne,ne.symm,←pow_two,norm]
      all_goals nlinarith [norm j]
    · have n1 : first j ≠ first k := by
        intro h
        have h' : 2*j.val = 2*k.val := congrArg Fin.val h
        omega
      have n2 : first j ≠ second k := by
        intro h
        have h' : 2*j.val = 2*k.val+1 := congrArg Fin.val h
        omega
      have n3 : second j ≠ first k := by
        intro h
        have h' : 2*j.val+1 = 2*k.val := congrArg Fin.val h
        omega
      have n4 : second j ≠ second k := by
        intro h
        have h' : 2*j.val+1 = 2*k.val+1 := congrArg Fin.val h
        omega
      simp [row_first,row_second,e,n1,n2,n3,n4]

/-- The actual orthogonal graph chart, constructed from the sampled angles. -/
def chartFor (τ : ℝ) (u : Fin r → ℝ) : Axes (Fin (2*r)) (Fin r) :=
  let p := fun j => cos (angle τ (u j))
  let q := fun j => sin (angle τ (u j))
  { P := row p q
    N := row (-q) p
    pp := by
      ext i j
      rw [product,Matrix.one_apply]
      simp only [←pow_two,p,q,cos_sq_add_sin_sq]
    pn := by
      ext i j
      rw [product]
      simp [mul_comm]
    nn := by
      ext i j
      rw [product,Matrix.one_apply]
      simp only [←pow_two,p,q,Pi.neg_apply, neg_sq,sin_sq_add_cos_sq]
    full := columns p q fun _ => cos_sq_add_sin_sq _ }

theorem rotated (τ : ℝ) (u : Fin r → ℝ) : Rotated (chartFor τ u) τ u := by
  constructor
  · intro i j hi
    obtain ⟨k,rfl|rfl⟩ := split i
    · have eq : j ≠ k := by
        intro e
        subst j
        exact hi (by simp [first])
      simp [chartFor,row_first,eq]
    · have eq : j ≠ k := by
        intro e
        subst j
        apply hi
        change (2*k.val+1)/2=k.val
        omega
      simp [chartFor,row_second,eq]
  · intro j
    simp [chartFor,row_first,row_second]

/-- Larger-component pivot and the exact Frobenius divergence
probability for the sampled graph matrices in Proposition 16. -/
theorem experiment {Ω : Type*} [MeasurableSpace Ω]
    (ev : Fin (2*r) → ℝ) (he : StrictAnti ev) (hp : ∀ i, 0 ≤ ev i) (hr : 2 ≤ r)
    (τ : ℝ) (ht : 0 ≤ τ) (ht' : τ < π/4)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Fin r → Ω → ℝ)
    (m : ∀ i, Measurable (U i))
    (h : ∀ i, MatrixChanceLaw.Uniform μ (U i)) (ind : iIndepFun U μ) :
    let A := fun ξ => chartFor τ (fun i => U i ξ)
    (∀ j, μ.real {ξ | SlopeOutcome (A ξ) ev (2*r) (fun i => U i ξ) j} =
      MatrixChanceLaw.rate τ) ∧
    μ.real {ξ | Outcome (A ξ) ev (2*r) (fun i => U i ξ)} =
      1 - (1 - MatrixChanceLaw.rate τ)^r := by
  intro A
  have hd : 0 < (2*r : ℝ) := by
    have : 0 < r := by omega
    positivity
  exact ⟨fun j => slope_probability ev _ he hp hd ht ht' μ U j (m j) (h j) A
    (fun _ => rotated τ _),probability ev _ he hp hd ht ht' μ U m h ind A
    (fun _ => rotated τ _)⟩

theorem numeric :
    (1 - (1 - MatrixChanceLaw.rate 0)^64 = 1 - ((2:ℝ)^64)⁻¹) ∧
    (1 - (1 - MatrixChanceLaw.rate (π/8))^64 = 1 - ((7:ℝ)/8)^64) ∧
    0.9998055 < 1 - ((7:ℝ)/8)^64 ∧ 1 - ((7:ℝ)/8)^64 < 0.9998065 := by
  have h : MatrixChanceLaw.rate (π/8) = 1/8 := by
    rw [MatrixChanceLaw.rate,if_neg (show π/8 ≠ 0 by positivity)]
    field_simp
    ring
  rw [h]
  norm_num [MatrixChanceLaw.rate]

end Divergence.MatrixChanceAxes
