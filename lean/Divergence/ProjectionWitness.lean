import Divergence.ProjectionTree
import Mathlib.Data.ZMod.Basic

/-! The rank witness from an off-diagonal covariance block.
After clearing common denominators the real and modular blocks are
scalar multiples of the same integer matrix. A nonzero modular
determinant therefore gives the required real rank for every subset
of the first block of coordinate vectors. -/
open Matrix
noncomputable section
namespace Divergence.ProjectionWitness

variable {L R : Type} [Fintype L] [DecidableEq L]

/-- Coordinate columns picked from the first of two equally sized blocks. -/
def axes (e : R → L) : Matrix (L ⊕ L) R ℝ :=
  Matrix.of fun i j => (1 : Matrix (L ⊕ L) (L ⊕ L) ℝ) i (.inl (e j))

def block (S : Matrix (L ⊕ L) (L ⊕ L) ℝ) : Matrix L L ℝ :=
  Matrix.of fun i j => S (.inr i) (.inl j)

theorem column (S : Matrix (L ⊕ L) (L ⊕ L) ℝ) (e : R → L) (i : L ⊕ L) (j : R) :
    (S * axes e) i j = S i (.inl (e j)) := by
  change (S * (1 : Matrix (L ⊕ L) (L ⊕ L) ℝ)) i (.inl (e j)) = _
  rw [Matrix.mul_one]

theorem determinant (S : Matrix (L ⊕ L) (L ⊕ L) ℝ) :
    (Projection.joint S (axes id)).det = (block S).det := by
  let A := Matrix.of fun i j => S (.inl i) (.inl j)
  have he : Projection.joint S (axes id) = Matrix.fromBlocks 1 A 0 (block S) := by
    ext i j
    cases i <;> cases j <;>
      simp only [Projection.joint,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,column] <;>
      simp [A,block,axes,Matrix.one_apply]
  rw [he,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]

omit [Fintype L] [DecidableEq L] in
theorem embed (e : R → L) (h : Function.Injective e) : Function.Injective (Sum.map e e) := by
  rintro (i|i) (j|j) he <;> simp [h.eq_iff] at he ⊢ <;> exact he

theorem rank [Fintype R] (S : Matrix (L ⊕ L) (L ⊕ L) ℝ) (hs : (block S).det ≠ 0)
    (e : R → L) (he : Function.Injective e) :
    (Projection.joint S (axes e)).rank = 2 * Fintype.card R := by
  have hu : IsUnit (Projection.joint S (axes id)).det := by
    rw [determinant]
    exact isUnit_iff_ne_zero.mpr hs
  have hi := Matrix.mulVec_injective_iff.mp
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu))
  have eq : (Projection.joint S (axes e)).col =
      (Projection.joint S (axes id)).col ∘ (Sum.map e e) := by
    ext i j
    cases i <;> rfl
  have hl : LinearIndependent ℝ (Projection.joint S (axes e)).col := by
    rw [eq]
    exact hi.comp _ (embed e he)
  have h := linearIndependent_iff_card_eq_finrank_span.mp hl
  rw [Matrix.rank_eq_finrank_span_cols]
  simpa only [Set.finrank,Fintype.card_sum,← two_mul] using h.symm

/-- A modular check may use any nonzero scale allowed by reduction of
the entries. Nonvanishing suffices, so primality is not required. -/
theorem modular {p : ℕ} (Z : Matrix L L ℤ) {d : ZMod p}
    (h : (d • (Int.castRingHom (ZMod p)).mapMatrix Z).det ≠ 0)
    {c : ℝ} (hc : c ≠ 0) :
    (c • (Int.castRingHom ℝ).mapMatrix Z).det ≠ 0 := by
  rw [Matrix.det_smul,← RingHom.map_det] at h ⊢
  have hz : Z.det ≠ 0 := by
    intro he
    rw [he,map_zero,mul_zero] at h
    exact h rfl
  exact mul_ne_zero (pow_ne_zero _ hc) (Int.cast_ne_zero.mpr hz)

/-- This is the rank premise of ProjectionTree.gaussian with the
explicit coordinate witness E = axes e. The supplied determinant
and the equality of the data block to its scaled numerator matrix
are the only numerical inputs. -/
theorem certified [Fintype R] {p : ℕ} (S : Matrix (L ⊕ L) (L ⊕ L) ℝ)
    (Z : Matrix L L ℤ) {d : ZMod p} (h : (d • (Int.castRingHom (ZMod p)).mapMatrix Z).det ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (hb : block S = c • (Int.castRingHom ℝ).mapMatrix Z)
    (e : R → L) (he : Function.Injective e) :
    (Projection.joint S (axes e)).rank = 2 * Fintype.card R :=
  rank S (by rw [hb]; exact modular Z h hc) e he

end Divergence.ProjectionWitness
