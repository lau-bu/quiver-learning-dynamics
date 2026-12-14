import Divergence.FaceSmoothHessian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Vector fields for the minimum on a missing face. F takes the signed
angular distance s from the face as its first argument. Thus the loss in
the notation of the paper has already been composed with (s,y) ↦ (c-σs,y).
The other argument y consists of the remaining angles. -/

open Filter Topology Set Real
noncomputable section
namespace Divergence.FaceSmoothField

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Y" => ι → ℝ
local notation "X" => ℝ × (ι → ℝ)

variable (F : ℝ × (ι → ℝ) → ℝ)

/-- Restriction of the angular loss to the omitted face. -/
def slice (y : Y) := F (0,y)

/-- Signed outward speed in the angular metric. -/
def normal (x : X) := fderiv ℝ F x (1,0)

/-- Tangential partial derivative. -/
def part (x : X) (i : ι) := fderiv ℝ F x (0,Pi.single i 1)

/-- Rate of change of the restriction along the field obtained by
Euclidean descent in fixed tangent coordinates. -/
def fixed (p : Y) (x : X) :=
  -∑ i, (cos (x.2 i - p i)) ^ 4 * part F (0,x.2) i * part F x i

/-- Rate of change along angular gradient flow. -/
def angular (x : X) := -∑ i, part F (0,x.2) i * part F x i

variable {F}

omit [DecidableEq ι] in
theorem smooth_slice (hF : ContDiff ℝ 2 F) : ContDiff ℝ 2 (slice F) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

/-- Restriction of the differential to the face, in coordinates. -/
theorem differential (hF : ContDiff ℝ 2 F) (y v : Y) :
    fderiv ℝ (slice F) y v = ∑ i, v i * part F (0,y) i := by
  let z := fun t : ℝ => y + t • v
  have hz : HasDerivAt z v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have d := ((smooth_slice hF).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0 hz
  have g := (hF.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ (0 : ℝ)).prodMk hz)
  have e := d.unique g
  rw [show z 0 = y by simp [z]] at e
  have vec : (0,v) = ∑ i, v i • ((0,Pi.single i 1) : X) := by
    ext i
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [e,vec,map_sum]
  simp only [map_smul,smul_eq_mul,part]

/-- On the face the two rates are negative quadratic forms with diagonal
weights cos⁴ and 1, strictly negative away from critical points inside the chart. -/
theorem inward (hF : ContDiff ℝ 2 F) (y p : Y) (hc : ∀ i, cos (y i - p i) ≠ 0)
    (hd : fderiv ℝ (slice F) y ≠ 0) :
    fixed F p (0,y) < 0 ∧ angular F (0,y) < 0 := by
  have nonzero : ∃ i, part F (0,y) i ≠ 0 := by
    by_contra! he
    apply hd
    ext v
    simp [differential hF,he]
  obtain ⟨j,hj⟩ := nonzero
  constructor
  · apply neg_neg_of_pos
    apply Finset.sum_pos'
    · intro i _
      dsimp
      rw [mul_assoc,← sq]
      positivity
    · refine ⟨j,Finset.mem_univ j,?_⟩
      dsimp
      rw [mul_assoc,← sq]
      exact mul_pos (by rw [show (4 : ℕ) = 2 * 2 from rfl,pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero _ (hc j))) (sq_pos_of_ne_zero hj)
  · apply neg_neg_of_pos
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨j,Finset.mem_univ j,mul_self_pos.mpr hj⟩

/-- Construction of both inward fields and the forward invariant
neighborhood from the Hessian and first partial at the face. -/
theorem strip (hF : ContDiff ℝ 2 F) (a p : Y)
    (hc : ∀ i, a i - p i ∈ Ioo (-(π/2)) (π/2))
    (hn : 0 < normal F (0,a)) (ha : fderiv ℝ (slice F) a = 0)
    (hh : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (slice F)) a v v) :
    ∃ k : Face.Strip (slice F) (normal F) (fixed F p) (angular F) a,
      ∀ y ∈ k.K, ∀ i, y i - p i ∈ Ioo (-(π/2)) (π/2) := by
  have c := hF.continuous_fderiv (by decide)
  have cn : Continuous (normal F) := c.clm_apply continuous_const
  have cg (i) : Continuous (fun x => part F x i) := c.clm_apply continuous_const
  have cg' (i) : Continuous (fun x : X => part F (0,x.2) i) :=
    (cg i).comp (continuous_const.prodMk continuous_snd)
  have cosc (i) : Continuous (fun y : Y => cos (y i - p i)) :=
    continuous_cos.comp ((continuous_apply i).sub continuous_const)
  have cp : Continuous (fixed F p) := by
    unfold fixed
    apply Continuous.neg
    exact continuous_finsetSum _ fun i _ =>
      ((((cosc i).comp continuous_snd).pow 4).mul (cg' i)).mul (cg i)
  have cq : Continuous (angular F) := by
    unfold angular
    exact (continuous_finsetSum _ fun i _ => (cg' i).mul (cg i)).neg
  let C := {y : Y | ∀ i, y i - p i ∈ Ioo (-(π/2)) (π/2)}
  have near : C ∈ 𝓝 a := by
    change ∀ᶠ y in 𝓝 a, ∀ i, y i - p i ∈ Ioo (-(π/2)) (π/2)
    exact eventually_all.mpr fun i =>
      ((continuous_apply i).sub continuous_const).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (hc i))
  suffices ∃ k : Face.Strip (slice F) (normal F) (fixed F p) (angular F) a, k.K ⊆ C by
    obtain ⟨k,hk⟩ := this
    exact ⟨k,fun _ hy => hk hy⟩
  apply Face.strip_in (smooth_slice hF).continuous cn cp cq hn near
  filter_upwards [near,FaceSmoothHessian.minimum (smooth_slice hF) ha hh] with y hcy hmy
  intro ne
  exact ⟨(hmy ne).1,inward hF y p (fun i => (cos_pos_of_mem_Ioo (hcy i)).ne') (hmy ne).2⟩

end Divergence.FaceSmoothField
