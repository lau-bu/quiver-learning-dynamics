import Divergence.ReferenceBox

/-! Tangential derivatives of the extended graph loss. On the slice
s = 0 the normal output vanishes. Restricting the loss and then its
tangential gradient to that slice determines both required boundary
identities. -/

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceSmooth
open ReferenceField ReferenceRectangle

variable {P Y : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The Riesz representative of the differential in the z variables. -/
def tangentGradient (F : ℝ × P → ℝ) (x : ℝ × P) : P :=
  (toDual ℝ P).symm ((fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ ℝ P))

/-- The derivative of the tangential gradient in the same variables. -/
def block (F : ℝ × P → ℝ) (x : ℝ × P) : P →L[ℝ] P :=
  (fderiv ℝ (tangentGradient F) x).comp (ContinuousLinearMap.inr ℝ ℝ P)

variable {F : ℝ × P → ℝ} {x : ℝ × P}

theorem pairing (F : ℝ × P → ℝ) (x : ℝ × P) (v : P) :
    ⟪tangentGradient F x,v⟫ = fderiv ℝ F x (0,v) :=
  toDual_symm_apply

theorem first (h : ContDiffAt ℝ 2 F x) : ContDiffAt ℝ 1 (tangentGradient F) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) x := h.fderiv_right (by decide)
  exact (toDual ℝ P).symm.contDiff.contDiffAt.comp x (hd.clm_comp contDiffAt_const)

/-- Splitting each full differential into its s column and its
tangential columns gives the two formulas required for a Jet. -/
theorem jets (h : ContDiffAt ℝ 2 F x) :
    ∃ j : Jet F (tangentGradient F) x, j.g = fderiv ℝ F x (1,0) ∧
      j.B = fderiv ℝ (tangentGradient F) x (1,0) ∧ j.A = block F x := by
  have split (r : ℝ) (v : P) : (r,v) = r • ((1,0) : ℝ × P) + (0,v) := by simp
  refine ⟨⟨_,_,_,_,_,(h.differentiableAt (by decide)).hasFDerivAt,
    ((first h).differentiableAt (by decide)).hasFDerivAt,?_,?_⟩,rfl,rfl,rfl⟩
  · intro r v
    rw [split r v,map_add,map_smul,smul_eq_mul,mul_comm,pairing]
  · intro r v
    rw [split r v,map_add,map_smul]
    rfl

variable {ε : ℝ} {Q : P → Y} {z₀ : P} {y : Y}

/-- Differentiating the restriction to s = 0 gives exactly z - z₀,
since the entire normal contribution is constant on the slice. -/
theorem slice {z : P} (h : DifferentiableAt ℝ (G ε Q z₀ y) (0,z)) :
    tangentGradient (G ε Q z₀ y) (0,z) = z-z₀ := by
  apply ext_inner_right ℝ
  intro v
  rw [pairing]
  let a := fun t : ℝ => z + t • v
  have ha : HasDerivAt a v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have he : a 0 = z := by simp [a]
  have dg := h.hasFDerivAt
  rw [← he] at dg
  have d := dg.comp_hasDerivAt 0 ((hasDerivAt_const _ (0:ℝ)).prodMk ha)
  have e := (((ha.sub_const z₀).norm_sq.div_const 2).add_const (‖(0 : Y)-y‖^2/2))
  rw [he] at d
  rw [he,mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at e
  apply d.unique
  simpa only [Function.comp_def,G,normal,div_zero,zero_smul] using e

/-- At the base point the tangential Hessian is the identity. This
follows by differentiating the slice gradient on its neighborhood. -/
theorem identity (h : ContDiffAt ℝ 2 (G ε Q z₀ y) (0,z₀))
    (e : ∀ᶠ z in 𝓝 z₀, tangentGradient (G ε Q z₀ y) (0,z) = z-z₀) :
    block (G ε Q z₀ y) (0,z₀) = ContinuousLinearMap.id ℝ P := by
  have d := ((first h).differentiableAt (by decide)).hasFDerivAt
  have h' : HasFDerivAt (fun z => tangentGradient (G ε Q z₀ y) (0,z))
      (block (G ε Q z₀ y) (0,z₀)) z₀ :=
    d.comp z₀ (ContinuousLinearMap.inr ℝ ℝ P).hasFDerivAt
  exact h'.unique (((hasFDerivAt_id (𝕜 := ℝ) z₀).sub_const z₀).congr_of_eventuallyEq e)

/-- Local C² regularity of the extended graph loss and continuity of
the normal output suffice for every derivative input of ReferenceBox. -/
theorem smooth (h : ContDiffAt ℝ 2 (G ε Q z₀ y) (0,z₀))
    (cn : ContinuousAt (normal ε Q) (0,z₀)) :
    Nonempty (ReferenceBox.Smooth ε Q z₀ y) := by
  let F := G ε Q z₀ y
  have cp := first h
  have hp := cp.continuousAt_fderiv (by decide)
  have near := h.eventually (by decide)
  have inc : Tendsto (fun z : P => ((0:ℝ),z)) (𝓝 z₀) (𝓝 (0,z₀)) :=
    (ContinuousLinearMap.inr ℝ ℝ P).continuous.continuousAt
  have e : ∀ᶠ z in 𝓝 z₀, tangentGradient F (0,z) = z-z₀ :=
    (inc.eventually near).mono fun _ hz => slice (hz.differentiableAt (by decide))
  refine ⟨⟨tangentGradient F,fun x => fderiv ℝ F x (1,0),block F,
    fun x => fderiv ℝ (tangentGradient F) x (1,0),?_,cp.continuousAt,?_,?_,
    cn,e,identity h e,?_⟩⟩
  · exact (h.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  · exact hp.clm_comp continuousAt_const
  · exact hp.clm_apply continuousAt_const
  · exact near.mono fun _ hx => jets hx

end Divergence.ReferenceSmooth
