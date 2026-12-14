import Divergence.LanguageAngles

/-! Fixed and angular velocities in the original, unsigned coordinates.
Only the scalar function measuring distance from the selected face
changes sign when the chosen end of the first chart is changed. -/

open Real Set Filter Topology
noncomputable section
namespace Divergence.LanguageChart
open FaceSmoothField FaceSmoothChart FaceSmoothSpeed FaceSmooth

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ℝ × (ι → ℝ) → ℝ}
    {p₁ c σ : ℝ}

local notation "Y" => ι → ℝ
local notation "X" => ℝ × (ι → ℝ)
local notation "E" => EuclideanSpace ℝ (Option ι)

/-- Angles represented by the finite fixed-chart weights. -/
def lift (p₁ : ℝ) (p : Y) (z : E) : E :=
  WithLp.toLp 2 (fun i => Option.elim i (p₁ + arctan (z none))
    (fun j => p j + arctan (z (some j))))

/-- The remaining angles at the point z. -/
def others (p : Y) (z : E) (i : ι) := p i + arctan (z (some i))

/-- The Euclidean loss in the paper's tangent coordinates. -/
def loss (G : X → ℝ) (p₁ : ℝ) (p : Y) (z : E) := G (split (lift p₁ p z))

omit [Fintype ι] [DecidableEq ι] in
theorem distance (hc : c = p₁ + σ*(π/2)) (hs : σ = 1 ∨ σ = -1) (u : ℝ) :
    σ * (c - (p₁ + arctan u)) = Face.angle (σ*u) := by
  rw [hc]
  rcases hs with h|h <;> simp [h,Face.angle,arctan_neg]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem recover (hs : σ = 1 ∨ σ = -1) (c v : ℝ) : c - σ * (σ*(c-v)) = v := by
  rcases hs with h|h <;> rw [h] <;> ring

omit [DecidableEq ι] in
theorem smooth_loss (h : ContDiff ℝ 2 G) (p₁ : ℝ) (p : Y) : ContDiff ℝ 2 (loss G p₁ p) :=
  h.comp (FaceSmoothChart.smooth (S := fun t => p₁ + arctan t)
    (A := fun i t => p i + arctan t)
    (contDiff_const.add contDiff_arctan) (fun _ => contDiff_const.add contDiff_arctan))

omit [DecidableEq ι] in
theorem continuous_others (p : Y) : Continuous (others p) :=
  (angles_smooth p).continuous.snd

/-- The normal Euclidean velocity has the factor 1/(1+z₁²).
The tangential face derivative has the cos⁴ weights in fixed. -/
theorem fixed_velocity (h : ContDiff ℝ 2 G) (p : Y)
    (hc : c = p₁ + σ*(π/2)) (hs : σ = 1 ∨ σ = -1) (z : E) :
    let F := oriented G c σ
    let point := (Face.angle (σ*z none),others p z)
    Barrier.along (loss G p₁ p) (fun u => σ*u none) z
      (normal F point / (1 + (σ*z none)^2)) ∧
    Barrier.along (loss G p₁ p) (fun u => slice F (others p u)) z (fixed F p point) := by
  intro F point
  let S := fun t => Face.angle (σ*t)
  let A := fun i t => p i + arctan t
  have e : loss G p₁ p = F ∘ chart S A := by
    funext x
    change G (p₁ + arctan (x none),others p x) =
      G (c - σ*Face.angle (σ*x none),others p x)
    rw [← distance hc hs,recover hs]
  have sS : ContDiff ℝ 2 S :=
    contDiff_const.sub (contDiff_arctan.comp (contDiff_const.mul contDiff_id))
  have ds (t) : HasDerivAt S (-(1/(1+(σ*t)^2)*σ)) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul σ).arctan.const_sub (π/2))
  have da (i t) : HasDerivAt (A i) (1/(1+t^2)) t :=
    (hasDerivAt_arctan t).const_add _
  obtain ⟨n,a⟩ := FaceSmoothChart.along (dS := fun t => -(1/(1+(σ*t)^2)*σ))
    (dA := fun _ t => 1/(1+t^2)) (FaceSmooth.smooth h c σ) sS
    (fun _ => contDiff_const.add contDiff_arctan) ds da z
  rw [e]
  constructor
  · intro θ t ht d
    have eq : normal F point / (1+(σ*z none)^2) =
        σ * (-(-(1/(1+(σ*z none)^2)*σ) * normal F point)) := by
      rcases hs with h|h <;> rw [h] <;> ring
    rw [eq]
    exact (n θ t ht d).const_mul σ
  · have eq (i) : cos (point.2 i - p i)^4 = (1/(1+z (some i)^2))^2 := by
      change cos (p i + arctan (z (some i)) - p i)^4 = _
      rw [add_sub_cancel_left,show (4:ℕ) = 2*2 from rfl,pow_mul,cos_sq_arctan]
    unfold fixed
    simp_rw [eq]
    exact a

/-- In the angular metric the signed distance has velocity minus the
outward speed and the tangential face derivative has unit weights. -/
theorem angular_velocity (h : ContDiff ℝ 2 G) (c : ℝ) (hs : σ = 1 ∨ σ = -1) (x : E) :
    let F := oriented G c σ
    let point := (σ*(c-x none),(split x).2)
    Barrier.along (G ∘ split) (fun u => σ*(c-u none)) x (-normal F point) ∧
    Barrier.along (G ∘ split) (fun u => slice F (split u).2) x (angular F point) := by
  intro F point
  let S := fun t => σ*(c-t)
  let A := fun _ : ι => id (α := ℝ)
  have e : G ∘ split = F ∘ chart S A := by
    funext u
    change G (u none,(split u).2) = G (c - σ*(σ*(c-u none)),(split u).2)
    rw [recover hs]
  have sS : ContDiff ℝ 2 S := contDiff_const.mul (contDiff_const.sub contDiff_id)
  have ds (t) : HasDerivAt S (-σ) t := by
    simpa using! (((hasDerivAt_id' t).const_sub c).const_mul σ)
  obtain ⟨n,a⟩ := FaceSmoothChart.along (dS := fun _ => -σ)
    (A := A) (dA := fun _ _ => 1) (FaceSmooth.smooth h c σ) sS
    (fun _ => contDiff_id) ds (fun _ => hasDerivAt_id) x
  rw [e]
  constructor
  · intro θ t ht d
    have eq : -normal F point = σ * (-(-(-σ * normal F point))) := by
      rcases hs with h|h <;> rw [h] <;> ring
    rw [eq]
    exact ((n θ t ht d).const_sub c).const_mul σ
  · simpa only [angular,one_pow,one_mul] using! a

end Divergence.LanguageChart
