import Divergence.ReferenceSmooth

/-! The standard analytic division theorem (Hadamard's lemma)
extends Q(ε s z)/s smoothly to s = 0. Its limiting value is zero
because DQ(0) = 0. This file identifies that extension with the
normal term used in the proof and constructs the required derivatives. -/
open Filter Topology
noncomputable section
namespace Divergence.ReferenceExtension
open ReferenceRectangle

variable {P Y : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {Q : P → Y} {z₀ : P} {y : Y}

/-- Ordinary smooth factorization by a coordinate, with the value
of the factor at zero specified by the first derivative. -/
def Division (Q : P → Y) (z₀ : P) :=
  ∀ ε : ℝ, ε^2 = 1 → ∃ R : ℝ × P → Y, ContDiffAt ℝ 2 R (0,z₀) ∧
    ∀ᶠ v in 𝓝 ((0:ℝ),z₀), Q ((ε*v.1) • v.2) = v.1 • R v ∧
      (v.1 = 0 → R v = fderiv ℝ Q 0 (ε • v.2))

theorem smooth (div : Division Q z₀) (dQ : fderiv ℝ Q 0 = 0) :
    ∀ ε : ℝ, ε^2 = 1 → Nonempty (ReferenceBox.Smooth ε Q z₀ y) := by
  intro ε he
  obtain ⟨R,cR,e⟩ := div ε he
  have congr : normal ε Q =ᶠ[𝓝 ((0:ℝ),z₀)] fun v => ε • R v := by
    filter_upwards [e] with v hv
    unfold normal
    rw [hv.1,smul_smul]
    rcases eq_or_ne v.1 0 with z|z
    · simp [hv.2 z,dQ]
    · rw [div_mul_cancel₀ _ z]
  have cn : ContDiffAt ℝ 2 (normal ε Q) (0,z₀) :=
    (cR.const_smul ε).congr_of_eventuallyEq congr
  have ct : ContDiffAt ℝ 2 (fun v : ℝ × P => v.2-z₀) (0,z₀) :=
    contDiffAt_snd.sub contDiffAt_const
  apply ReferenceSmooth.smooth _ cn.continuousAt
  exact ((ct.norm_sq ℝ).div_const 2).add
    (((cn.sub contDiffAt_const).norm_sq ℝ).div_const 2)

end Divergence.ReferenceExtension
