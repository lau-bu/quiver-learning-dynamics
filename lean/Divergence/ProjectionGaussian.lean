import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! The matrix law with independent standard normal entries.
The finite product density is proved by adjoining one coordinate at
a time and then reindexing by the row and column labels. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Divergence.ProjectionGaussian

private theorem product (μ : Measure ℝ) [SigmaFinite μ] (hμ : μ ≪ volume) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
  induction n with
  | zero =>
    have ha := MeasurePreserving.symm _ (measurePreserving_pi_empty (fun _ : Fin 0 => μ))
    have hb := MeasurePreserving.symm _ (measurePreserving_pi_empty (fun _ : Fin 0 => (volume : Measure ℝ)))
    rw [← ha.map_eq,← hb.map_eq]
  | succ n h =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have ha := MeasurePreserving.symm e (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => μ) 0)
    have hb := MeasurePreserving.symm e (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0)
    rw [← ha.map_eq,← hb.map_eq]
    exact (hμ.prod h).map e.symm.measurable

theorem iid (L : Type) [Fintype L] (μ : Measure ℝ) [SigmaFinite μ] (hμ : μ ≪ volume) :
    Measure.pi (fun _ : L => μ) ≪ volume := by
  let e := (Fintype.equivFin L).symm
  have ha := measurePreserving_piCongrLeft (fun _ : L => μ) e
  have hb := measurePreserving_piCongrLeft (fun _ : L => (volume : Measure ℝ)) e
  change _ ≪ Measure.pi (fun _ : L => (volume : Measure ℝ))
  rw [← ha.map_eq,← hb.map_eq]
  exact (product μ hμ _).map ha.measurable

def draw (L : Type) [Fintype L] := Measure.pi (fun _ : L => gaussianReal 0 1)

theorem density (L : Type) [Fintype L] : draw L ≪ volume :=
  iid L _ (gaussianReal_absolutelyContinuous 0 one_ne_zero)

end Divergence.ProjectionGaussian
