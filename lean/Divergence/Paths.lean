import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators

/-! Section 5.1. The framed paths and last-arrow indexing are adapted from
Jeffreys and Lau, *Kähler Geometry of Quiver Varieties and Machine Learning*,
Theorem 3.7, and the accompanying Lean files SmoothPathGram.lean and
ExactAcyclicGram.lean. We use the actual path matrix over either ℝ or ℂ,
relate it directly to the incoming rows, and impose no moment-map equation. -/

open Matrix
open scoped Matrix ComplexOrder
noncomputable section
namespace Divergence.Paths

/-- At vertex v the internal dimension is d v, the framing dimension is f v,
and there are k v incoming arrows. Their sources precede v in the order. -/
structure Shape (V : Type) where
  d : V → ℕ
  f : V → ℕ
  k : V → ℕ
  tail : ∀ v, Fin (k v) → V
  r : V → V → Prop
  wf : WellFounded r
  earlier : ∀ v a, r (tail v a) v

variable {V : Type} (Q : Shape V) (𝕜 : Type)

/-- An external column or a column from the source space of an incoming arrow. -/
abbrev Column (v : V) := Fin (Q.f v) ⊕ (Σ a : Fin (Q.k v), Fin (Q.d (Q.tail v a)))

/-- Width of the concatenation of framing and incoming arrows. -/
abbrev width (v : V) := Fintype.card (Column Q v)

theorem width_eq (v : V) :
    width Q v = Q.f v + ∑ a : Fin (Q.k v), Q.d (Q.tail v a) := by
  simp [width, Column, Fintype.card_sigma]

/-- Each matrix is indexed by the columns of a single vertex. -/
abbrev Rep := (v : V) → Matrix (Fin (Q.d v)) (Fin (width Q v)) 𝕜

/-- One index per external column and directed path to the given vertex.
Two paths remain distinct even when their numerical columns coincide. -/
inductive Path : V → Type where
  | root (v : V) (j : Fin (Q.f v)) : Path v
  | step (v : V) (a : Fin (Q.k v)) (p : Path (Q.tail v a)) : Path v

def lastArrow (v : V) :
    Path Q v ≃ (Fin (Q.f v) ⊕ (Σ a : Fin (Q.k v), Path Q (Q.tail v a))) where
  toFun
    | .root _ j => Sum.inl j
    | .step _ a p => Sum.inr ⟨a,p⟩
  invFun
    | .inl j => .root v j
    | .inr z => .step v z.1 z.2
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with j | ⟨a,p⟩ <;> rfl

/-- Finiteness uses acyclicity and finite incoming degree. -/
@[instance_reducible]
def pathFinite : ∀ v, Fintype (Path Q v) :=
  Q.wf.fix fun v prev =>
    letI : ∀ a : Fin (Q.k v), Fintype (Path Q (Q.tail v a)) :=
      fun a => prev _ (Q.earlier v a)
    Fintype.ofEquiv _ (lastArrow Q v).symm

attribute [instance] pathFinite

variable {Q 𝕜} (B : Rep Q 𝕜)

/-- Extract the framing block using the fixed enumeration of input columns. -/
def frame (v : V) : Matrix (Fin (Q.d v)) (Fin (Q.f v)) 𝕜 :=
  Matrix.of fun i j => B v i (Fintype.equivFin (Column Q v) (.inl j))

def arrow (v : V) (a : Fin (Q.k v)) :
    Matrix (Fin (Q.d v)) (Fin (Q.d (Q.tail v a))) 𝕜 :=
  Matrix.of fun i j => B v i (Fintype.equivFin (Column Q v) (.inr ⟨a,j⟩))

/-- Concatenate prescribed blocks in the same enumeration. -/
def assemble (e : ∀ v, Matrix (Fin (Q.d v)) (Fin (Q.f v)) 𝕜)
    (A : ∀ v a, Matrix (Fin (Q.d v)) (Fin (Q.d (Q.tail v a))) 𝕜) : Rep Q 𝕜 :=
  fun v => Matrix.of fun i j =>
    match (Fintype.equivFin (Column Q v)).symm j with
    | .inl k => e v i k
    | .inr z => A v z.1 i z.2

theorem frame_assemble (e : ∀ v, Matrix (Fin (Q.d v)) (Fin (Q.f v)) 𝕜)
    (A : ∀ v a, Matrix (Fin (Q.d v)) (Fin (Q.d (Q.tail v a))) 𝕜) :
    frame (assemble (Q := Q) e A) = e := by
  funext v
  ext i j
  simp [frame, assemble]

theorem arrow_assemble (e : ∀ v, Matrix (Fin (Q.d v)) (Fin (Q.f v)) 𝕜)
    (A : ∀ v a, Matrix (Fin (Q.d v)) (Fin (Q.d (Q.tail v a))) 𝕜) :
    arrow (assemble (Q := Q) e A) = A := by
  funext v a
  ext i j
  simp [arrow, assemble]

theorem blocks_ext {B C : Rep Q 𝕜} (he : frame B = frame C) (ha : arrow B = arrow C) :
    B = C := by
  funext v
  ext i j
  obtain ⟨k, rfl⟩ := (Fintype.equivFin (Column Q v)).surjective j
  rcases k with j | ⟨a,j⟩
  · exact congrArg (fun e => e v i j) he
  · exact congrArg (fun A => A v a i j) ha

variable [RCLike 𝕜]

/-- Evaluate a framing column along its path. -/
def eval : {v : V} → Path Q v → Fin (Q.d v) → 𝕜
  | _, .root v j => fun i => frame B v i j
  | _, .step v a p => arrow B v a *ᵥ eval p

def paths (v : V) : Matrix (Fin (Q.d v)) (Path Q v) 𝕜 :=
  Matrix.of fun i p => eval B p i

def gram (v : V) := paths B v * (paths B v)ᴴ

def Generated := ∀ v, Function.Surjective (paths B v).mulVec

def Normalized := ∀ v, B v * (B v)ᴴ = 1

/-- Surjectivity of the concatenated paths is equivalent to positive
definiteness of their Gram matrix, with no choice of basis minor. -/
theorem generated_iff : Generated B ↔ ∀ v, (gram B v).PosDef := by
  constructor
  · intro h v
    obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp (h v)
    apply Matrix.PosDef.mul_conjTranspose_self
    intro x y he
    have he' := congrArg (fun z => z ᵥ* C) he
    simpa only [Matrix.vecMul_vecMul, hC, Matrix.vecMul_one] using he'
  · intro h v
    obtain ⟨D,hD⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
      (Matrix.mulVec_surjective_iff_isUnit.mpr (h v).isUnit)
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨(paths B v)ᴴ * D, by rw [← Matrix.mul_assoc]; exact hD⟩

private def atom {v : V} (p : Path Q v) : Matrix (Fin (Q.d v)) Unit 𝕜 :=
  Matrix.of fun i _ => eval B p i

private def term {v : V} (p : Path Q v) := atom B p * (atom B p)ᴴ

private theorem eval_term {v : V} (p : Path Q v) (i j : Fin (Q.d v)) :
    term B p i j = eval B p i * star (eval B p j) := by
  simp [term,atom,Matrix.mul_apply,Matrix.conjTranspose_apply]

private theorem step_term {v : V} (a : Fin (Q.k v)) (p : Path Q (Q.tail v a)) :
    term B (.step v a p) = arrow B v a * term B p * (arrow B v a)ᴴ := by
  have h : atom B (.step v a p) = arrow B v a * atom B p := by
    ext i j
    rfl
  simp only [term,h,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem sum_terms (v : V) : (∑ p : Path Q v, term B p) = gram B v := by
  ext i j
  simp only [gram,paths,Matrix.sum_apply,eval_term,Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]

/-- The path recursion in Proposition 3, derived by splitting actual paths
according to their last arrow. -/
theorem gram_recursion (v : V) :
    gram B v = frame B v * (frame B v)ᴴ +
      ∑ a, arrow B v a * gram B (Q.tail v a) * (arrow B v a)ᴴ := by
  have he := ((lastArrow Q v).symm.sum_comp (fun p => term B p)).symm
  rw [← sum_terms B v, he, Fintype.sum_sum_type, Fintype.sum_sigma]
  change (∑ j, term B (.root v j)) + (∑ a, ∑ p, term B (.step v a p)) = _
  congr 1
  · ext i j
    simp only [Matrix.sum_apply,eval_term,eval,Matrix.mul_apply,Matrix.conjTranspose_apply]
  · apply Finset.sum_congr rfl
    intro a _
    simp only [step_term, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_terms]

/-- The one-step Gram matrix omits the Gram factors of earlier vertices. -/
theorem row_gram (v : V) :
    B v * (B v)ᴴ = frame B v * (frame B v)ᴴ +
      ∑ a, arrow B v a * (arrow B v a)ᴴ := by
  ext i j
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [← (Fintype.equivFin (Column Q v)).sum_comp
    (fun k => B v i k * star (B v j k))]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

/-- Simultaneous row normalization is precisely path normalization. -/
theorem normalized_iff : Normalized B ↔ ∀ v, gram B v = 1 := by
  constructor
  · intro h v
    induction v using Q.wf.induction with
    | h v ih =>
      rw [gram_recursion, ← h v, row_gram]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [ih _ (Q.earlier v a), Matrix.mul_one]
  · intro h v
    rw [row_gram, ← h v, gram_recursion B v]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [h, Matrix.mul_one]

theorem normalized_generated (h : Normalized B) : Generated B := by
  apply (generated_iff B).mpr
  intro v
  rw [(normalized_iff B).mp h v]
  exact Matrix.PosDef.one

end Divergence.Paths
