import Divergence.ProjectionQR
import Divergence.ProjectionDraw
import Mathlib.Data.Sum.Order
import Mathlib.Data.Sum.Interval

/-! The nonroot columns are processed first. Both internal orders
are arbitrary, including the position of the chosen root pivot. -/
open Set Matrix InnerProductSpace
noncomputable section
namespace Divergence.ProjectionOrder
open Divergence.ProjectionQR Divergence.ProjectionDraw

class Blocks (I J : Type) where
  [order : LinearOrder (Columns I J)]
  before : ∀ i j, (Sum.inl i : Columns I J) < Sum.inr j

variable {I J V : Type}

@[instance_reducible] def ordered [Fintype I] [Fintype J]
    (l : I ≃ Fin (Fintype.card I))
    (r : Option J ≃ Fin (Fintype.card (Option J))) : Blocks I J :=
  let e := (Equiv.sumCongr l r).trans toLex
  { order := LinearOrder.lift' _ e.injective
    before := fun i j => Sum.Lex.inl_lt_inr (l i) (r j) }

scoped instance order [b : Blocks I J] : LinearOrder (Columns I J) := b.order
scoped instance intervals [Fintype I] [Fintype J] [Blocks I J] :
    LocallyFiniteOrderBot (Columns I J) :=
  LocallyFiniteOrderBot.ofIic _ (fun a => Finset.univ.filter (· ≤ a)) (by simp)

variable [Fintype I] [Fintype J] [Blocks I J] [Fintype V]

omit [Fintype I] [Fintype J] in
theorem before (i : I) (j : Option J) : (Sum.inl i : Columns I J) < Sum.inr j :=
  Blocks.before i j

def first (x : Entries V I J) : V × I → ℝ := fun p => x (p.1,.inl p.2)

def extend (J : Type) (y : V × I → ℝ) : Entries V I J :=
  fun p => Sum.elim (fun i => y (p.1,i)) (fun _ => 0) p.2

theorem recover (x : Entries V I J) :
    ProjectionLift.left (frame (extend J (first x))) = ProjectionLift.left (frame x) := by
  ext v i
  have h : ∀ j ≤ (Sum.inl i : Columns I J),
      columns (extend J (first x)) j = columns x j := by
    rintro (k|k) hk
    · rfl
    · exact ((before i k).not_ge hk).elim
  simp only [ProjectionLift.left,frame,Matrix.of_apply,gramSchmidtNormed,
    ProjectionSchmidt.preceding _ h]

end Divergence.ProjectionOrder
