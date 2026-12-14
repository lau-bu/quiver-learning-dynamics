import Divergence.ProjectionDraw

/-! The independent entries encode the whole quadratic form.
A mixed coordinate and each off-diagonal entry of a symmetric
block contribute twice, and a diagonal entry contributes once. -/
open Set Filter Topology Matrix
noncomputable section
namespace Divergence.ProjectionFormula
open Divergence.ProjectionFamily Divergence.ProjectionFace Divergence.ProjectionDraw

variable {J : Type} [Fintype J] [LinearOrder J]

theorem upper (f : J × J → ℝ) (hs : ∀ i j, f (i,j) = f (j,i)) :
    (∑ p : {p : J × J // p.1 ≤ p.2},
      (if p.val.1 = p.val.2 then (1:ℝ) else 2) * f p.val) = ∑ i, ∑ j, f (i,j) := by
  let g := fun p : J × J => if p.1 ≤ p.2 then
    (if p.1 = p.2 then (1:ℝ) else 2) * f p else 0
  have h : ∀ p : J × J, g p + g ((Equiv.prodComm J J) p) = 2 * f p := by
    rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h|h|h
    · simp [g,h.le,h.not_ge,h.ne]
    · subst j; simp [g,two_mul]
    · simp [g,h.le,h.not_ge,h.ne,hs j i]
  have hsum : (∑ p, g p) = ∑ p, f p := by
    have ht := Finset.sum_congr (rfl : (Finset.univ : Finset (J × J)) = _) (fun p _ => h p)
    rw [Finset.sum_add_distrib,(Equiv.prodComm J J).sum_comp g,← Finset.mul_sum] at ht
    linarith
  have hu := Fintype.sum_subtype_add_sum_subtype (fun p : J × J => p.1 ≤ p.2) g
  rw [hsum,Fintype.sum_prod_type] at hu
  have hz : (∑ p : {p : J × J // ¬ p.1 ≤ p.2}, g p.val) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    exact if_neg p.property
  rw [hz,add_zero] at hu
  refine Eq.trans ?_ hu
  apply Finset.sum_congr rfl
  intro p _
  exact (if_pos p.property).symm

variable {I : Type} [Fintype I]

def encode (C : I → J → ℝ) (G : J → J → ℝ) : Slot I J → ℝ
  | .inl p => C p.1 p.2
  | .inr p => G p.val.1 p.val.2

theorem quadratic (v : I ⊕ J → ℝ) (C : I → J → ℝ) (G : J → J → ℝ)
    (hs : ∀ i j, G i j = G j i) :
    linear v (encode C G) =
      (∑ i, ∑ j, 2 * v (.inl i) * v (.inr j) * C i j) +
      (∑ i, ∑ j, v (.inr i) * v (.inr j) * G i j) := by
  rw [linear,evaluate,Fintype.sum_sum_type,Fintype.sum_prod_type]
  let f : J × J → ℝ := fun p => v (.inr p.1) * v (.inr p.2) * G p.1 p.2
  have hsym : ∀ i j, f (i,j) = f (j,i) := by
    intro i j
    dsimp [f]
    rw [hs i j,mul_comm (v (.inr i))]
  apply congrArg₂ (· + ·)
  · rfl
  · refine Eq.trans ?_ (upper f hsym)
    apply Finset.sum_congr rfl
    intro k _
    simp only [count,encode,ProjectionFace.row,ProjectionFace.col,f]
    ring

variable {V D : Type} [Fintype V] [DecidableEq I] [TopologicalSpace D]

def W (S : Matrix V V ℝ) (A : Frame V I J) (i j : Columns I J) : ℝ :=
  (Aᵀ * S * A) i j / (safe (variance S A)).val

theorem reduction (S : Matrix V V ℝ) (hs : Sᵀ = S) (A : Frame V I J)
    (B : Family (Base V I) D I J) (s : D) :
    gain B (features S A) s = B.b (ProjectionLift.left A,safe (variance S A)) s +
      ((∑ i, ∑ j, 2 * B.v s (.inl i) * B.v s (.inr j) * W S A (.inl i) (.inr (some j))) +
       (∑ i, ∑ j, B.v s (.inr i) * B.v s (.inr j) * W S A (.inr (some i)) (.inr (some j)))) := by
  let C := fun i j => W S A (.inl i) (.inr (some j))
  let G := fun i j => W S A (.inr (some i)) (.inr (some j))
  have he : (features S A).2.1 = encode C G := by
    ext k
    cases k <;> rfl
  have hsym : (Aᵀ * S * A)ᵀ = Aᵀ * S * A := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,hs,Matrix.transpose_transpose,Matrix.mul_assoc]
  have hg : ∀ i j, G i j = G j i := by
    intro i j
    exact congrArg (fun M : Matrix (Columns I J) (Columns I J) ℝ =>
      M (.inr (some j)) (.inr (some i)) / (safe (variance S A)).val) hsym
  unfold gain ProjectionEnvelope.score
  rw [he,quadratic _ _ _ hg]
  rfl

end Divergence.ProjectionFormula
