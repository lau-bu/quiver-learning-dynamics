import Divergence.FaceSmoothField

/-! Chain rule for a product of one-dimensional charts. The omitted
coordinate is indexed by none and the others by some i. The derivative
of a chart factor occurs twice in the angular velocity, once from
the gradient and once from the change back to angles. -/

open Real Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.FaceSmoothChart
open FaceSmoothField

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ × (ι → ℝ) → ℝ}
    {S dS : ℝ → ℝ} {A dA : ι → ℝ → ℝ}

local notation "Y" => ι → ℝ
local notation "X" => ℝ × (ι → ℝ)
local notation "E" => EuclideanSpace ℝ (Option ι)

/-- Pullback map from independent scalar coordinates to signed distance
and remaining angles. -/
def chart (S : ℝ → ℝ) (A : ι → ℝ → ℝ) (x : E) : X :=
  (S (x none),fun i => A i (x (some i)))

omit [DecidableEq ι] in
theorem smooth (hS : ContDiff ℝ 2 S) (hA : ∀ i, ContDiff ℝ 2 (A i)) :
    ContDiff ℝ 2 (chart S A) := by
  have h (i : Option ι) : ContDiff ℝ 2 (fun x : E => x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (hS.comp (h none)).prodMk (contDiff_pi.mpr fun i => (hA i).comp (h (some i)))

omit [DecidableEq ι] in
private theorem change_coordinates
    (ds : ∀ t, HasDerivAt S (dS t) t) (da : ∀ i t, HasDerivAt (A i) (dA i t) t)
    {θ : ℝ → E} {t : ℝ} {v : E} (ht : HasDerivAt θ v t) :
    HasDerivAt (fun t => chart S A (θ t))
      (dS (θ t none) * v none,fun i => dA i (θ t (some i)) * v (some i)) t := by
  have h (i : Option ι) : HasDerivAt (fun t => θ t i) (v i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t ht
  exact ((ds _).comp t (h none)).prodMk (hasDerivAt_pi.mpr
    (fun i => (da i _).comp t (h (some i))))

/-- Components of the actual Euclidean gradient of the pulled-back loss. -/
theorem components (hF : ContDiff ℝ 2 F) (hS : ContDiff ℝ 2 S) (hA : ∀ i, ContDiff ℝ 2 (A i))
    (ds : ∀ t, HasDerivAt S (dS t) t) (da : ∀ i t, HasDerivAt (A i) (dA i t) t)
    (x : E) :
    gradient (F ∘ chart S A) x none = dS (x none) * normal F (chart S A x) ∧
    ∀ j, gradient (F ∘ chart S A) x (some j) =
      dA j (x (some j)) * part F (chart S A x) j := by
  have hd (i : Option ι) :
      gradient (F ∘ chart S A) x i = fderiv ℝ F (chart S A x)
        (dS (x none) * EuclideanSpace.single i (1 : ℝ) none,
        fun j => dA j (x (some j)) * EuclideanSpace.single i (1 : ℝ) (some j)) := by
    let v : E := EuclideanSpace.single i 1
    let z := fun t : ℝ => x + t • v
    have hz : HasDerivAt z v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have d := ((hF.comp (smooth hS hA)).differentiable (by decide) _).hasGradientAt.hasFDerivAt
      |>.comp_hasDerivAt 0 hz
    have g := (hF.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0
      (change_coordinates ds da hz)
    have eq := d.unique g
    rw [show z 0 = x by simp [z],InnerProductSpace.toDual_apply_apply] at eq
    simpa only [v,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul] using eq
  constructor
  · rw [← smul_eq_mul,normal,← map_smul,hd]
    congr 1
    ext i <;> simp [EuclideanSpace.single]
  · intro j
    rw [← smul_eq_mul,part,← map_smul,hd]
    congr 1
    ext i
    · simp [EuclideanSpace.single]
    · by_cases h : i = j <;> simp [h,EuclideanSpace.single,PiLp.single_apply]

/-- The normal velocity in the chosen coordinate and the time derivative
of the face loss after conversion to angles. -/
theorem along (hF : ContDiff ℝ 2 F) (hS : ContDiff ℝ 2 S) (hA : ∀ i, ContDiff ℝ 2 (A i))
    (ds : ∀ t, HasDerivAt S (dS t) t) (da : ∀ i t, HasDerivAt (A i) (dA i t) t)
    (x : E) :
    Barrier.along (F ∘ chart S A) (fun u => u none) x
      (-(dS (x none) * normal F (chart S A x))) ∧
    Barrier.along (F ∘ chart S A) (fun u => slice F (chart S A u).2) x
      (-∑ i, dA i (x (some i)) ^ 2 * part F (0,(chart S A x).2) i * part F (chart S A x) i) := by
  obtain ⟨h,g⟩ := components hF hS hA ds da x
  constructor
  · intro θ t he ht
    rw [← h]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Option ι) none).hasFDerivAt.comp_hasDerivAt t ht
  · intro θ t he ht
    have d := ((smooth_slice hF).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (change_coordinates ds da ht).snd
    rw [he,differential hF] at d
    convert d using 1 <;> try rfl
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.neg_apply,g]
    ring

end Divergence.FaceSmoothChart
