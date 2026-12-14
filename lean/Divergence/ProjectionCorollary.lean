import Divergence.ProjectionRoot

/-! Random projections of a fixed data matrix, for all framing pivots.
The external smooth measure result is isolated in QR.submersion:
a smooth map with surjective differential almost everywhere sends
a law with density to a law with density. Its hypotheses are the
tangent equations and positive variance proved in ProjectionDraw.
The geometric inputs to the collar are isolated in ProjectionLoss.Smooth. -/
open Set Filter Topology MeasureTheory Matrix
noncomputable section
namespace Divergence.ProjectionCorollary
open Divergence.ProjectionFamily Divergence.ProjectionDraw Divergence.ProjectionLoss

local instance {V I : Type} : MeasurableSpace (Base V I) := borel _
local instance {V I : Type} : BorelSpace (Base V I) := ⟨rfl⟩

variable {V N I J D M E : Type} [Fintype V] [Fintype N] [Fintype I]
  [Fintype J] [LinearOrder J] [DecidableEq I]

/-- Standard QR inputs. The right factor is allowed to absorb a
column permutation. The auxiliary reference measure is on the
first frame and positive variance. -/
structure QR (S : Matrix V V ℝ) (μ : Measure (Entries V I J))
    (Q : Entries V I J → Frame V I J) : Prop where
  factor : ∀ᵐ z ∂μ, ∃ R : Matrix (Columns I J) (Columns I J) ℝ,
    Projection.data z = Q z * R ∧ IsUnit R.det
  submersion : (∀ᵐ z ∂μ, Regular S (Q z)) →
    AEMeasurable (features S ∘ Q) μ ∧
    ∃ ν : Measure (Base V I), μ.map (features S ∘ Q) ≪ ν.prod (volume.prod volume)

variable [TopologicalSpace D] [CompactSpace D] [Nonempty D] [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]

/-- Any finite or countable collection of pivot choices may
share the same Gaussian draw. No independence across choices is used.
The witness matrix W has r columns, where r = |I| + |J| + 1. -/
theorem divergence {T : Matrix N V ℝ} {a : ℝ} (ha : 0 < a) (W : Frame V I J)
    (he : (Projection.joint (covariance T a) W).rank = 2 * Fintype.card (Columns I J))
    (μ : Measure (Entries V I J)) (hμ : μ ≪ volume)
    {P : Type} [Countable P] (Q : P → Entries V I J → Frame V I J)
    (hq : ∀ p, QR (covariance T a) μ (Q p))
    (B : P → Family (Base V I) D I J)
    (F : P → Entries V I J → M → ℝ) (η : P → D → M)
    (χ : P → E → M) (φ : P → Entries V I J → M → ℝ → M)
    (model : ∀ p, ∀ᵐ z ∂μ, Regular (covariance T a) (Q p z) →
      ∃ R : ProjectionRoot.Model (covariance T a) (Q p z) (B p) (F p z) (η p),
        Smooth (ProjectionRoot.reduce R) (χ p) (φ p z)) :
    ∀ᵐ z ∂μ, ∀ p, Conclusion (F p z) (η p) (χ p) (φ p z) := by
  apply ae_all_iff.mpr
  intro p
  have hr := regular_ae ha W he μ hμ (Q p) (hq p).factor
  obtain ⟨hm,ν,hd⟩ := (hq p).submersion hr
  have hg := ae_of_ae_map hm (generic (B p) ν _ hd)
  filter_upwards [hr,hg,model p] with z hz hgood hmodel
  obtain ⟨R,hs⟩ := hmodel hz
  exact ProjectionLoss.divergence (ProjectionRoot.reduce R) hgood hs

end Divergence.ProjectionCorollary
