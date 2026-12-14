import Divergence.Orbits
import Divergence.Stiefel
import Mathlib.Data.Matrix.Block

/-! Section 7. A simultaneous lifted update on an acyclic framed quiver.
At each vertex a change of basis acts from the left on the rows and from
the right on the incoming columns. The right action keeps the external
inputs fixed and changes the source coordinates of every incoming arrow.
-/

open Matrix Divergence.Paths Divergence.Orbits Divergence.Stiefel
open scoped Matrix
noncomputable section
namespace Divergence.Update

variable {V : Type} {Q : Shape V} {𝕜 : Type} [RCLike 𝕜]

private def incoming (g : Gauge Q 𝕜) (v : V) (a : Fin (Q.k v)) :=
  ((g (Q.tail v a))⁻¹).val

private def blocks (g : Gauge Q 𝕜) (v : V) : Matrix (Column Q v) (Column Q v) 𝕜 :=
  fromBlocks 1 0 0 (blockDiagonal' (incoming g v))

/-- Column change in the fixed order of the matrices in Paths.Rep.
Its blocks are an identity on the framing and the inverse changes
of basis at the tails of the incoming arrows. -/
def columnChange (g : Gauge Q 𝕜) (v : V) :
    Matrix (Fin (width Q v)) (Fin (width Q v)) 𝕜 :=
  let e := (Fintype.equivFin (Column Q v)).symm
  (blocks g v).submatrix e e

private theorem inverse_orthogonal {g : Gauge Q 𝕜} (hg : IsOrthogonal g) (u : V) :
    ((g u)⁻¹).val * (((g u)⁻¹).val)ᴴ = 1 := by
  have h : ((g u)⁻¹).val = (g u).valᴴ :=
    Matrix.right_inv_eq_right_inv (Units.mul_inv (g u)) (hg u)
  rw [h, conjTranspose_conjTranspose, mul_eq_one_comm.mp (hg u)]

/-- Orthogonal changes at all vertices induce orthogonal column changes.
Over the complex numbers the same identity expresses unitarity. -/
theorem column_orthogonal {g : Gauge Q 𝕜} (hg : IsOrthogonal g) (v : V) :
    columnChange g v * (columnChange g v)ᴴ = 1 := by
  have ha : blockDiagonal' (incoming g v) * (blockDiagonal' (incoming g v))ᴴ = 1 := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    have he : (fun a => incoming g v a * (incoming g v a)ᴴ) = 1 :=
      funext fun a => inverse_orthogonal hg (Q.tail v a)
    rw [he, blockDiagonal'_one]
  have hb : blocks g v * (blocks g v)ᴴ = 1 := by
    rw [blocks, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [-blockDiagonal'_conjTranspose, ha, fromBlocks_one]
  dsimp only [columnChange]
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hb, submatrix_one_equiv]

private theorem column_frame (B : Rep Q 𝕜) (g : Gauge Q 𝕜) :
    frame (fun v => B v * columnChange g v) = frame B := by
  funext v
  ext i j
  simp only [frame, of_apply, Matrix.mul_apply]
  rw [← (Fintype.equivFin (Column Q v)).sum_comp
    (fun k => B v i k * columnChange g v k (Fintype.equivFin (Column Q v) (.inl j)))]
  rw [Fintype.sum_sum_type]
  simp [columnChange, blocks, Matrix.one_apply]

private theorem column_arrow (B : Rep Q 𝕜) (g : Gauge Q 𝕜) (v : V) (a : Fin (Q.k v)) :
    arrow (fun w => B w * columnChange g w) v a = arrow B v a * incoming g v a := by
  ext i j
  simp only [arrow, of_apply, Matrix.mul_apply]
  rw [← (Fintype.equivFin (Column Q v)).sum_comp
    (fun k => B v i k * columnChange g v k (Fintype.equivFin (Column Q v) (.inr ⟨a,j⟩)))]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [columnChange, blocks, submatrix_apply, Equiv.symm_apply_apply,
    fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    fromBlocks_apply₂₂]
  rw [Fintype.sum_eq_single a]
  · simp only [blockDiagonal'_apply_eq]
  · intro b hba
    simp [blockDiagonal'_apply_ne _ _ _ hba]

/-- The actual gauge change on all framing and arrow blocks agrees
with two-sided matrix multiplication at each vertex. -/
theorem change_matrix (B : Rep Q 𝕜) (g : Gauge Q 𝕜) (v : V) :
    change B g v = (g v).val * B v * columnChange g v := by
  let C : Rep Q 𝕜 := fun w => (g w).val * B w
  have he : change B g = fun w => C w * columnChange g w := by
    apply blocks_ext
    · rw [Orbits.change, frame_assemble, column_frame]
      rfl
    · rw [Orbits.change, arrow_assemble]
      funext w a
      rw [column_arrow]
      rfl
  exact congrFun he v

/-- The full lifted step uses the ambient sampled derivative D and the
same real step size at all vertices. -/
def step (B D : Rep Q 𝕜) (η : ℝ) : Rep Q 𝕜 :=
  fun v => polar (B v - η • tangent (B v) (D v))

/-- The lifted step preserves normalized frames for any finite step size. -/
theorem step_normalized {B : Rep Q 𝕜} (hb : Normalized B) (D : Rep Q 𝕜) (η : ℝ) :
    Normalized (step B D η) :=
  fun v => polar_step (B v) (D v) η (hb v)

/-- The updated tuple represents a generated framed quiver. -/
theorem step_generated {B : Rep Q 𝕜} (hb : Normalized B) (D : Rep Q 𝕜) (η : ℝ) :
    Generated (step B D η) :=
  normalized_generated _ (step_normalized hb D η)

/-- Changing bases on both the frame and the ambient derivative gives
precisely the same change of bases on the next tuple. -/
theorem step_change (B D : Rep Q 𝕜) (η : ℝ) {g : Gauge Q 𝕜} (hg : IsOrthogonal g) :
    step (change B g) (change D g) η = change (step B D η) g := by
  funext v
  rw [change_matrix (step B D η)]
  simp only [step, change_matrix B g, change_matrix D g]
  exact update_change (hg v) (column_orthogonal hg v) (B v) (D v) η

/-- A sampled derivative field is equivariant if its value changes by
the same basis transformation as the normalized tuple. -/
def Equivariant (D : Rep Q 𝕜 → Rep Q 𝕜) : Prop :=
  ∀ (B : Rep Q 𝕜), Normalized B → ∀ g : Gauge Q 𝕜, IsOrthogonal g →
    D (change B g) = change (D B) g

/-- For any equivariant sampled derivative field, a single lifted step
defines a map of normalized orbit classes. -/
def quotientStep (D : Rep Q 𝕜 → Rep Q 𝕜) (hD : Equivariant D) (η : ℝ) :
    Frames Q 𝕜 → Frames Q 𝕜 :=
  Quotient.lift
    (fun B => Quotient.mk (orbit (fun B : Rep Q 𝕜 => Normalized B))
      ⟨step B.val (D B.val) η, step_normalized B.property (D B.val) η⟩)
    (by
      rintro B C ⟨g, hg⟩
      have ho := (change_normalized_iff B.property g).mp (hg.symm ▸ C.property)
      apply Quotient.sound
      refine ⟨g, ?_⟩
      change change (step B.val (D B.val) η) g = step C.val (D C.val) η
      rw [← hg, hD B.val B.property g ho, step_change _ _ _ ho])

/-- The quotient step can be evaluated using any representative. -/
theorem quotient_step_mk (D : Rep Q 𝕜 → Rep Q 𝕜) (hD : Equivariant D) (η : ℝ)
    (B : {B : Rep Q 𝕜 // Normalized B}) :
    quotientStep D hD η (Quotient.mk (orbit (fun B : Rep Q 𝕜 => Normalized B)) B) =
      Quotient.mk (orbit (fun B : Rep Q 𝕜 => Normalized B))
        ⟨step B.val (D B.val) η, step_normalized B.property (D B.val) η⟩ :=
  rfl

end Divergence.Update
