import Divergence.ProjectionFamily
import Divergence.ProjectionLift
import Divergence.ProjectionScale

/-! Covariance coordinates of an orthonormal projection [P,Q].
The omitted column is indexed by none. A permutation placing each
successive pivot there is absorbed in the invertible right factor. -/
open Set Filter Topology MeasureTheory Matrix
open scoped Matrix
noncomputable section
namespace Divergence.ProjectionDraw
open Divergence.ProjectionFamily Divergence.ProjectionFace Divergence.ProjectionLift

abbrev Columns (I J : Type) := I ⊕ Option J
abbrev Base (V I : Type) := Matrix V I ℝ × {s : ℝ // 0 < s}
abbrev Frame (V I J : Type) := Matrix V (Columns I J) ℝ
abbrev Entries (V I J : Type) := V × Columns I J → ℝ

variable {V N I J : Type} [Fintype V] [Fintype N] [Fintype I]
  [Fintype J] [LinearOrder J] [DecidableEq I]

def index : I ⊕ J → Columns I J
  | .inl i => .inl i
  | .inr j => .inr (some j)

def variance (S : Matrix V V ℝ) (A : Frame V I J) :=
  (Aᵀ * S * A).trace / Fintype.card (Columns I J)

/-- The default value makes the function total at exceptional draws.
Full joint rank forces strictly positive variance. -/
def safe (s : ℝ) : {r : ℝ // 0 < r} := if h : 0 < s then ⟨s,h⟩ else ⟨1,one_pos⟩

def features (S : Matrix V V ℝ) (A : Frame V I J) : Sample (Base V I) I J :=
  let W := Aᵀ * S * A
  let s := safe (variance S A)
  ((left A,s),
    fun k => W (index (row k)) (.inr (some (col k))) / s.val,
    fun i => W (index i) (.inr none) / s.val)

def last (S : Matrix V V ℝ) (A : Frame V I J) :=
  (Aᵀ * S * A) (.inr none) (.inr none) / (safe (variance S A)).val

/-- Positive variance and the tangent equations for a surjective
differential onto the first frame and both covariance blocks. -/
def Regular (S : Matrix V V ℝ) (A : Frame V I J) : Prop :=
  0 < variance S A ∧ ∀ (U : Matrix V I ℝ) (B : Matrix I (Option J) ℝ)
    (G : Matrix (Option J) (Option J) ℝ), Gᵀ = G →
    ∃ D : Matrix V (Option J) ℝ,
      Uᵀ * right A + (left A)ᵀ * D = 0 ∧ Dᵀ * right A + (right A)ᵀ * D = 0 ∧
      Uᵀ * S * right A + (left A)ᵀ * S * D = B ∧
      Dᵀ * S * right A + (right A)ᵀ * S * D = G

def covariance (T : Matrix N V ℝ) (a : ℝ) := a • (Tᵀ * T)

theorem regular {T : Matrix N V ℝ} {a : ℝ} (ha : 0 < a)
    {A : Frame V I J}
    (he : (Projection.joint (covariance T a) A).rank = 2 * Fintype.card (Columns I J)) :
    Regular (covariance T a) A := by
  have hs : (covariance T a)ᵀ = covariance T a := by
    simp [covariance,Matrix.transpose_mul]
  exact ⟨ProjectionScale.positive T ha A he,ProjectionLift.lift _ hs A he⟩

/-- The witness implies regularity for almost every draw from any
absolutely continuous matrix distribution. -/
theorem regular_ae {T : Matrix N V ℝ} {a : ℝ} (ha : 0 < a) (E : Frame V I J)
    (he : (Projection.joint (covariance T a) E).rank = 2 * Fintype.card (Columns I J))
    (μ : Measure (Entries V I J)) (hμ : μ ≪ volume)
    (Q : Entries V I J → Frame V I J)
    (hq : ∀ᵐ z ∂μ, ∃ R : Matrix (Columns I J) (Columns I J) ℝ,
      Projection.data z = Q z * R ∧ IsUnit R.det) :
    ∀ᵐ z ∂μ, Regular (covariance T a) (Q z) := by
  filter_upwards [Projection.qr_rank _ E he μ hμ,hq] with z hz hz'
  obtain ⟨R,hr,hi⟩ := hz'
  exact regular ha (hz _ R hr hi)

end Divergence.ProjectionDraw
