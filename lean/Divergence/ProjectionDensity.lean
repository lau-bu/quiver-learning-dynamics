import Divergence.ProjectionBorel
import Divergence.ProjectionCorollary

/-! Density transfer for the actual QR map. After the Euclidean
submersion step, the last transformation only rescales the free
coordinates by a nonzero scalar depending on the base. -/
open Set Filter MeasureTheory Matrix
noncomputable section
namespace Divergence.ProjectionDensity
open Divergence.ProjectionQR Divergence.ProjectionDraw Divergence.ProjectionOrder
open Divergence.ProjectionTarget Divergence.ProjectionTangent Divergence.ProjectionMeasurements
open Divergence.ProjectionBorel Divergence.ProjectionFamily

local instance {V I : Type} : MeasurableSpace (Base V I) := borel _
local instance {V I : Type} : BorelSpace (Base V I) := ⟨rfl⟩

variable {I J V : Type} [Fintype V] [Fintype I] [Fintype J] [LinearOrder J]
  [Blocks I J] {S : Matrix V V ℝ} {μ : Measure (Entries V I J)}

theorem normalized :
    (volume.prod (volume.prod volume)).map (normalize (V := V) (I := I) (J := J)) ≪
      (volume.map (base J)).prod (volume.prod volume) := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.map_apply measurable_normalize hs,measure_eq_zero_iff_ae_notMem]
  have h := (Measure.ae_prod_iff_ae_ae hs.compl).mp (measure_eq_zero_iff_ae_notMem.mp h0)
  have h' := ae_of_ae_map measurable_base.aemeasurable h
  apply (Measure.ae_prod_iff_ae_ae (measurable_normalize hs).compl).mpr
  filter_upwards [h'] with b hb
  let ρ : Measure (Variables I J) := volume.prod volume
  have : ρ.IsAddHaarMeasure := by apply Measure.prod.instIsAddHaarMeasure
  have hn := (safe b.2).property.ne'
  exact (Measure.quasiMeasurePreserving_smul ρ (inv_ne_zero hn)).ae hb

theorem unnormalized (hs : Sᵀ = S) (hμ : μ ≪ volume)
    (hr : ∀ᵐ x ∂μ, (Projection.joint S (Projection.data x)).rank = 2 * Fintype.card (Columns I J)) :
    μ.map (record S) ≪ volume.prod (volume.prod volume) := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s h h0 => ?_
  rw [Measure.map_apply (measurable_record S) h,measure_eq_zero_iff_ae_notMem]
  have hρ : (volume.prod volume : Measure (Variables I J)).IsAddHaarMeasure := by
    apply Measure.prod.instIsAddHaarMeasure
  have hτ : (volume : Measure (Inputs V I)).IsAddHaarMeasure := by
    change (volume.prod volume : Measure ((V × I → ℝ) × ℝ)).IsAddHaarMeasure
    apply Measure.prod.instIsAddHaarMeasure
  have hω : (volume.prod (volume.prod volume) : Measure (Output V I J)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Inputs V I)) (volume.prod volume)
  have hgood := ProjectionSubmersion.pull (volume : Measure (Entries V I J)) _
    (measure_eq_zero_iff_ae_notMem.mp h0) (record S)
  filter_upwards [hr,hgood.filter_mono hμ.ae_le] with x hx hp
  let : DecidableEq V := Classical.typeDecidableEq V
  exact hp (ProjectionMeasurements.smooth S (of_rank S hx)) (surjective hs hx)

theorem transfer (hs : Sᵀ = S) (hμ : μ ≪ volume)
    (hr : ∀ᵐ x ∂μ, (Projection.joint S (Projection.data x)).rank = 2 * Fintype.card (Columns I J)) :
    Measurable (features S ∘ (frame (V := V) (L := Columns I J))) ∧
    μ.map (features S ∘ frame) ≪ (volume.map (base J)).prod (volume.prod volume) := by
  have he : features S ∘ (frame (V := V) (L := Columns I J)) = ProjectionBorel.normalize ∘ record S :=
    funext (fun x => (agree S x).symm)
  rw [he,← Measure.map_map measurable_normalize (measurable_record S)]
  exact ⟨measurable_normalize.comp (measurable_record S),
    ((unnormalized hs hμ hr).map measurable_normalize).trans normalized⟩

/-- The two QR hypotheses of the conditional corollary now follow
from a joint-rank witness and ordinary absolute continuity alone. -/
theorem verified [DecidableEq I] (hs : Sᵀ = S) (hμ : μ ≪ volume)
    (W : Frame V I J)
    (hw : (Projection.joint S W).rank = 2 * Fintype.card (Columns I J)) :
    ProjectionCorollary.QR S μ frame := by
  have hr := Projection.rank_ae S W hw μ hμ
  constructor
  · filter_upwards [hr] with x hx
    obtain ⟨R,he,hu⟩ := factor (of_rank S hx)
    refine ⟨R,he,?_⟩
    convert! hu using 2

  · intro _
    obtain ⟨hm,ha⟩ := transfer hs hμ hr
    exact ⟨hm.aemeasurable,_,ha⟩

end Divergence.ProjectionDensity
