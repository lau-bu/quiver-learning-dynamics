import Divergence.FaceSmoothChart

/-! The two actual gradient flows in signed coordinates. The sign of the
normal is chosen so z tends to positive infinity at the selected face.
The signed distance to the face then decreases along the angular flow. -/

open Real Filter Topology Set
noncomputable section
namespace Divergence.FaceSmoothSpeed
open FaceSmoothField FaceSmoothChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ × (ι → ℝ) → ℝ}

local notation "Y" => ι → ℝ
local notation "X" => ℝ × (ι → ℝ)
local notation "E" => EuclideanSpace ℝ (Option ι)

/-- Coordinates recording the signed angular distance and the other angles
for fixed Euclidean weights. -/
def angles (p : Y) : E → X := chart Face.angle (fun i t => p i + arctan t)

/-- Projection of angular coordinates onto the signed distance and other
angles, without applying a tangent or inverse tangent. -/
def split : E → X := chart id (fun _ => id)

omit [DecidableEq ι] in
theorem angles_smooth (p : Y) : ContDiff ℝ 2 (angles p) :=
  smooth (contDiff_const.sub contDiff_arctan) (fun _ => contDiff_const.add contDiff_arctan)

omit [DecidableEq ι] in
theorem split_smooth : ContDiff ℝ 2 (split (ι := ι)) :=
  smooth contDiff_id (fun _ => contDiff_id)

/-- Outward speed and tangential loss derivative for the fixed chart.
The fourth power of cosine is the square of the arctangent derivative. -/
theorem fixed_field (hF : ContDiff ℝ 2 F) (p : Y) (x : E) :
    Barrier.along (F ∘ angles p) (fun u => u none) x
      (normal F (angles p x) / (1 + x none ^ 2)) ∧
    Barrier.along (F ∘ angles p) (fun u => slice F (angles p u).2) x
      (fixed F p (angles p x)) := by
  have ds (t) : HasDerivAt Face.angle (-(1 / (1 + t ^ 2))) t :=
    (hasDerivAt_arctan t).const_sub (π/2)
  have da (i) (t) : HasDerivAt (fun u => p i + arctan u) (1 / (1 + t ^ 2)) t :=
    (hasDerivAt_arctan t).const_add (p i)
  obtain ⟨n,g⟩ := along (dS := fun t => -(1 / (1 + t ^ 2)))
    (dA := fun _ t => 1 / (1 + t ^ 2)) hF (contDiff_const.sub contDiff_arctan)
    (fun _ => contDiff_const.add contDiff_arctan) ds da x
  constructor
  · have e : normal F (angles p x) / (1 + x none ^ 2) =
        -(-(1 / (1 + x none ^ 2)) * normal F (angles p x)) := by ring
    rw [e]
    exact n
  · have eq (i) : cos ((angles p x).2 i - p i) ^ 4 = (1 / (1 + x (some i) ^ 2)) ^ 2 := by
      change cos (p i + arctan (x (some i)) - p i) ^ 4 = _
      rw [add_sub_cancel_left,show (4 : ℕ) = 2 * 2 from rfl,pow_mul,cos_sq_arctan]
    unfold fixed
    simp_rw [eq]
    exact g

/-- Normal and tangential speeds in the product angular metric. -/
theorem angular_field (hF : ContDiff ℝ 2 F) (x : E) :
    Barrier.along (F ∘ split) (fun u => u none) x (-normal F (split x)) ∧
    Barrier.along (F ∘ split) (fun u => slice F (split u).2) x (angular F (split x)) := by
  simpa only [split,angular,one_pow,one_mul] using
    along (dS := fun _ => 1) (dA := fun _ _ => 1) hF contDiff_id
      (fun _ => contDiff_id) hasDerivAt_id (fun _ => hasDerivAt_id) x

/-- An angular trajectory initialized at the same model crosses the face.
The trajectory can be any global angular solution. -/
theorem crosses (hF : ContDiff ℝ 2 F) {a p : Y}
    (k : Face.Strip (slice F) (normal F) (fixed F p) (angular F) a)
    {x : E} (hy : (angles p x).2 ∈ k.K)
    (hz : tan (π/2-k.width) ≤ x none)
    (β : ℝ → E) (hβ : split (β 0) = angles p x)
    (sol : ∀ t, 0 ≤ t → HasDerivAt β (-gradient (F ∘ split) (β t)) t) :
    ∃ t > 0, β t none < 0 := by
  have c (t) (ht : 0 ≤ t) : ContinuousAt (fun u => split (β u)) t :=
    split_smooth.continuous.continuousAt.comp (sol t ht).continuousAt
  refine Face.crossing k (fun t => (split (β t)).1) (fun t => (split (β t)).2)
    (fun t ht => (c t ht).fst) (fun t ht => (c t ht).snd) ?_ ?_ ?_
  · intro t ht _ _
    obtain ⟨u,v⟩ := angular_field hF (β t)
    exact ⟨u β t rfl (sol t ht),v β t rfl (sol t ht)⟩
  · rw [hβ]
    exact hy
  · rw [hβ]
    exact Face.width k hz

end Divergence.FaceSmoothSpeed
