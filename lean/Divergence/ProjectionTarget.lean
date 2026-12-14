import Divergence.ProjectionDraw

/-! Prescribing the scalar variance, independent face entries and
unused column by first-order changes of the raw covariance. -/
open Matrix
noncomputable section
namespace Divergence.ProjectionTarget
open Divergence.ProjectionDraw Divergence.ProjectionFace

abbrev Variables (I J : Type) [LinearOrder J] := (Slot I J → ℝ) × (I ⊕ J → ℝ)

variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]

def extract (W : Matrix (Columns I J) (Columns I J) ℝ) : Variables I J :=
  (fun p => W (index (ProjectionFace.row p)) (.inr (some (ProjectionFace.col p))),
    fun i => W (index i) (.inr none))

def mean (W : Matrix (Columns I J) (Columns I J) ℝ) : ℝ :=
  W.trace / Fintype.card (Columns I J)

def diagonal (v : Variables I J) (i : J) : ℝ := v.1 (.inr ⟨(i,i),le_rfl⟩)

/-- W = Hᵀ + H. The left columns of H vanish. The missing diagonal
is determined by the desired variation in the mean. -/
def half (s : ℝ) (v : Variables I J) : Matrix (Columns I J) (Columns I J) ℝ :=
  Matrix.of fun r c =>
    match c with
    | .inl _ => 0
    | .inr none =>
      match r with
      | .inl i => v.2 (.inl i)
      | .inr (some i) => v.2 (.inr i)
      | .inr none => (s * Fintype.card (Columns I J) - ∑ i, diagonal v i) / 2
    | .inr (some j) =>
      match r with
      | .inl i => v.1 (.inl (i,j))
      | .inr none => 0
      | .inr (some i) =>
        if h : i ≤ j then v.1 (.inr ⟨(i,j),h⟩) / (if i = j then 2 else 1) else 0

theorem recover (s : ℝ) (v : Variables I J) :
    extract ((half s v)ᵀ + half s v) = v := by
  apply Prod.ext
  · funext k
    rcases k with ⟨i,j⟩|⟨⟨i,j⟩,h⟩
    · simp [extract,half,ProjectionFace.row,ProjectionFace.col,index]
    change i ≤ j at h
    rcases h.eq_or_lt with rfl|h
    · simp [extract,half,ProjectionFace.row,ProjectionFace.col,index]
    · simp [extract,half,ProjectionFace.row,ProjectionFace.col,index,h.le,h.not_ge,h.ne]
  · funext i
    cases i <;> simp [extract,half,index]

theorem mean_eq (s : ℝ) (v : Variables I J) :
    mean ((half s v)ᵀ + half s v) = s := by
  have h : (Fintype.card (Columns I J) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply (div_eq_iff h).mpr
  have hd : ∀ i : J, ((half s v)ᵀ + half s v) (.inr (some i)) (.inr (some i)) =
      diagonal v i := by
    intro i
    simp [diagonal,half]
  change (∑ i, ((half s v)ᵀ + half s v) i i) = _
  rw [Fintype.sum_sum_type,Fintype.sum_option]
  simp_rw [hd]
  simp [half]

end Divergence.ProjectionTarget
