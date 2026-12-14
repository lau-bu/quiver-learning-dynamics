import Divergence.FaceSmoothSpeed

/-! Minimum on a missing face. The result uses the signed Euclidean
coordinate Z = σz₁, and the signed angular distance s = σ(c - θ₁).
The two sign changes are Euclidean isometries. Angular flow existence
on the compact product of circles is standard. The result quantifies
over every forward solution in the angular coordinates. -/

open Real Filter Topology Set
noncomputable section
namespace Divergence.FaceSmooth
open FaceSmoothField FaceSmoothSpeed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ℝ × (ι → ℝ) → ℝ}

local notation "Y" => ι → ℝ
local notation "X" => ℝ × (ι → ℝ)
local notation "E" => EuclideanSpace ℝ (Option ι)

/-- The angular loss in coordinates centered on the selected face. -/
def oriented (G : X → ℝ) (c σ : ℝ) (x : X) := G (c - σ * x.1,x.2)

omit [DecidableEq ι] in
theorem smooth (hG : ContDiff ℝ 2 G) (c σ : ℝ) :
    ContDiff ℝ 2 (oriented G c σ) :=
  hG.comp ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)

omit [DecidableEq ι] in
theorem outward (hG : ContDiff ℝ 2 G) (c σ : ℝ) (a : Y) :
    normal (oriented G c σ) (0,a) = -σ * fderiv ℝ G (c,a) (1,0) := by
  have ds := ((hasDerivAt_id' (0 : ℝ)).const_mul σ).const_sub c
  have dd := ((smooth hG c σ).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const _ a))
  have dg := (hG.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0
    (ds.prodMk (hasDerivAt_const _ a))
  have eq := dd.unique dg
  simp only [mul_zero,sub_zero,mul_one] at eq
  rw [normal,eq,← smul_eq_mul,← map_smul]
  simp

omit [DecidableEq ι] [Fintype ι] in
/-- Compactness of the closed angular box provides a global lower bound
for the loss pulled back to the Euclidean chart. -/
theorem lower_bound (hG : Continuous G) (p : Y) :
    ∃ b, ∀ x : E, b ≤ (G ∘ angles p) x := by
  let a : X := (0,fun i => p i - π/2)
  let b : X := (π,fun i => p i + π/2)
  obtain ⟨m,hm⟩ := ((isCompact_Icc (a := a) (b := b)).image hG).bddBelow
  refine ⟨m,fun x => hm ⟨angles p x,?_,rfl⟩⟩
  have ha := arctan_mem_Ioo (x none)
  constructor
  · constructor
    · change (0 : ℝ) ≤ π/2 - arctan (x none)
      linarith [ha.2]
    · intro i
      change p i - π/2 ≤ p i + arctan (x (some i))
      linarith [(arctan_mem_Ioo (x (some i))).1]
  · constructor
    · change π/2 - arctan (x none) ≤ π
      linarith [ha.1]
    · intro i
      exact add_le_add_right (arctan_mem_Ioo (x (some i))).2.le (p i)

/-- A minimum on a missing face. For either sign σ take c = p₁ + σπ/2.
All Euclidean solutions from the strip coincide with a global solution
diverging in norm. Every global angular solution from the same model
reaches the opposite side in finite time. -/
theorem language (hG : ContDiff ℝ 2 G) (a p : Y) (c σ : ℝ)
    (hc : ∀ i, a i - p i ∈ Ioo (-(π/2)) (π/2))
    (hn : 0 < -σ * fderiv ℝ G (c,a) (1,0))
    (ha : fderiv ℝ (fun y => G (c,y)) a = 0)
    (hh : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (fun y => G (c,y))) a v v) :
    let F := oriented G c σ
    ∃ k : Face.Strip (slice F) (normal F) (fixed F p) (angular F) a,
      (∀ y ∈ k.K, ∀ i, y i - p i ∈ Ioo (-(π/2)) (π/2)) ∧
      ∀ x : E, (angles p x).2 ∈ k.K → tan (π/2-k.width) ≤ x none →
        (∃ θ : ℝ → E, θ 0 = x ∧
          (∀ t, 0 ≤ t → HasDerivAt θ (-gradient (F ∘ angles p) (θ t)) t) ∧
          (∀ t, 0 ≤ t → (angles p (θ t)).2 ∈ k.K ∧ tan (π/2-k.width) ≤ θ t none) ∧
          Tendsto (fun t => ‖θ t‖) atTop atTop ∧
          ∀ (β : ℝ → E) (T : ℝ), β 0 = x →
            (∀ t ∈ Icc 0 T, HasDerivAt β (-gradient (F ∘ angles p) (β t)) t) →
              EqOn θ β (Icc 0 T)) ∧
        (∀ β : ℝ → E, split (β 0) = angles p x →
          (∀ t, 0 ≤ t → HasDerivAt β (-gradient (F ∘ split) (β t)) t) →
          ∃ t > 0, β t none < 0) := by
  let F := oriented G c σ
  have hF := smooth hG c σ
  have e : slice F = (fun y => G (c,y)) := by
    funext y
    simp [slice,F,oriented]
  rw [← e] at ha hh
  rw [← outward hG] at hn
  obtain ⟨k,hk⟩ := strip hF a p hc hn ha hh
  refine ⟨k,hk,fun x hy hz => ⟨?_,crosses hF k hy hz⟩⟩
  exact Face.euclidean k (fun z : E => z none) (fun z => (angles p z).2) (F ∘ angles p)
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Option ι) none).continuous
    (angles_smooth p).continuous.snd (hF.comp (angles_smooth p)) (lower_bound hF.continuous p)
    (fun u _ _ => fixed_field hF p u) hy hz

end Divergence.FaceSmooth
