import Divergence.ChanceNormal
import Mathlib.MeasureTheory.Constructions.Pi

/-! The finite-width lower bound at the end of Appendix E.1.
Index the coordinates of the trainable weights (u, a, v) by a finite
type J. The product measure allows a different variance in each coordinate. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Divergence.ChanceFinite
open ChanceNormal

/-- The Gaussian probability of an open interval, with both endpoints excluded. -/
theorem interval {s l h : ℝ} (hs : 0 < s) (hlh : l < h) :
    (normal s).real (Ioo l h) = Φ (h / s) - Φ (l / s) := by
  let _ : NullSingletonClass (normal s) :=
    nullSingletonClass_gaussianReal (by
      exact ne_of_gt (show 0 < NNReal.mk (s^2) (sq_nonneg _) from
        show (0 : ℝ) < s^2 from sq_pos_of_pos hs))
  have hc : (normal s).real (Iio l) = (normal s).real (Iic l) :=
    measureReal_congr Iio_ae_eq_Iic
  rw [← lower_tail hs, ← lower_tail hs, hc, ← Iic_union_Ioo_eq_Iio hlh,
    measureReal_union (show Disjoint (Iic l) (Ioo l h) from
      Set.disjoint_left.mpr (fun _ ha hb => hb.1.not_ge ha))
      measurableSet_Ioo]
  ring

variable {J : Type*} [Fintype J] {V : Set (J → ℝ)}

/-- Every open box inside V gives a strictly positive lower bound on the
probability of V under independent centered Gaussian coordinates. -/
theorem box_bound (s l h : J → ℝ) (hs : ∀ j, 0 < s j) (hlh : ∀ j, l j < h j)
    (inside : Set.univ.pi (fun j => Ioo (l j) (h j)) ⊆ V) :
    0 < (∏ j, (Φ (h j / s j) - Φ (l j / s j))) ∧
      (∏ j, (Φ (h j / s j) - Φ (l j / s j))) ≤
        (Measure.pi (fun j => normal (s j))).real V := by
  constructor
  · exact Finset.prod_pos fun j _ =>
      sub_pos.mpr (phi_lt (div_lt_div_of_pos_right (hlh j) (hs j)))
  · refine le_trans (le_of_eq ?_) (measureReal_mono inside (measure_ne_top _ _))
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ => (interval (hs j) (hlh j)).symm

/-- A nonempty open region, in particular the region Vₘ in Theorem 1(ii)
written in scalar coordinates, always admits such a box. -/
theorem open_region (s : J → ℝ) (hs : ∀ j, 0 < s j)
    (ho : IsOpen V) (hne : V.Nonempty) :
    ∃ l h : J → ℝ, (∀ j, l j < h j) ∧ Set.univ.pi (fun j => Ioo (l j) (h j)) ⊆ V ∧
      0 < (∏ j, (Φ (h j / s j) - Φ (l j / s j))) ∧
      (∏ j, (Φ (h j / s j) - Φ (l j / s j))) ≤
        (Measure.pi (fun j => normal (s j))).real V := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x hx
  let l := fun j => x j - r
  let h := fun j => x j + r
  have hlh : ∀ j, l j < h j := fun j => (sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr)
  have inside : Set.univ.pi (fun j => Ioo (l j) (h j)) ⊆ V := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    have hj : x j - r < y j ∧ y j < x j + r := hy j (mem_univ j)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨l, h, hlh, inside, box_bound s l h hs hlh inside⟩

end Divergence.ChanceFinite
