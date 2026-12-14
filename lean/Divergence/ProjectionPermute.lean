import Divergence.ProjectionUnique
import Divergence.ProjectionSubmersion

/-! Arbitrary output column order on a single QR draw.
For any fixed permutation Π send X = QR to QΠR. Uniqueness of QR gives
the inverse on the open full-rank locus. Both maps are smooth there,
so taking the preimage of an exceptional set still gives a null set.
No invariance in law under column permutations is required. -/
open Set Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Divergence.ProjectionPermute
open Divergence.ProjectionQR Divergence.ProjectionUnique
variable {V L : Type} [Fintype V] [Fintype L]
  [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L]

def reorder (σ : Equiv.Perm L) (Q : Matrix V L ℝ) : Matrix V L ℝ :=
  Matrix.of fun i j => Q i (σ j)

def right (x : V × L → ℝ) := (frame x)ᵀ * Projection.data x

def change (σ : Equiv.Perm L) (x : V × L → ℝ) :=
  raw (reorder σ (frame x)) (right x)

variable (σ : Equiv.Perm L) {x : V × L → ℝ}

omit [Fintype L] [LocallyFiniteOrderBot L] [WellFoundedLT L] in
theorem orth {Q : Matrix V L ℝ} (hq : Qᵀ * Q = 1) :
    (reorder σ Q)ᵀ * reorder σ Q = 1 := by
  ext i j
  change (Qᵀ * Q) (σ i) (σ j) = _
  simp [hq,Matrix.one_apply]

theorem left_eq (hx : Full x) : frame (change σ x) = reorder σ (frame x) :=
  ProjectionUnique.unique (orth σ (orthogonal hx))
    ⟨fun _ _ h => ProjectionQR.triangular x h,fun _ => diagonal hx _⟩

theorem right_eq (hx : Full x) : right (change σ x) = right x := by
  unfold right
  rw [left_eq σ hx]
  change (reorder σ (frame x))ᵀ * (reorder σ (frame x) * right x) = _
  rw [← Matrix.mul_assoc,orth σ (orthogonal hx),Matrix.one_mul]
  rfl

theorem inverse (hx : Full x) : change σ.symm (change σ x) = x := by
  unfold change
  change raw (reorder σ.symm (frame (change σ x))) (right (change σ x)) = x
  rw [left_eq σ hx,right_eq σ hx]
  have he : reorder σ.symm (reorder σ (frame x)) = frame x := by
    ext i j; simp [reorder]
  rw [he]
  funext p
  exact congrArg (fun M => M p.1 p.2) (reconstruction hx)

theorem full (hx : Full x) : Full (change σ x) := by
  apply independent.mpr
  intro v w h
  have ht : (right (change σ x)) *ᵥ v = (right (change σ x)) *ᵥ w := by
    unfold right
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h]
  rw [right_eq σ hx] at ht
  apply independent.mp hx
  rw [← reconstruction hx,← Matrix.mulVec_mulVec v,← Matrix.mulVec_mulVec w]
  exact congrArg ((frame x).mulVec) ht

omit [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L] in
theorem neighborhood (hx : Full x) : ∀ᶠ y in 𝓝 x, Full y := by
  have hc : Continuous (columns (V := V) (L := L)) := by
    apply continuous_pi
    intro i
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V => ℝ)).symm.continuous.comp
      (continuous_pi (fun v => continuous_apply (v,i)))
  exact hc.continuousAt.eventually (LinearIndependent.eventually hx)

theorem smooth (hx : Full x) : ContDiffAt ℝ 2 (change σ) x := by
  let : DecidableEq V := Classical.typeDecidableEq V
  have hf := ProjectionQR.smooth hx
  have ht : ContDiffAt ℝ 2 (fun y : V × L → ℝ => (frame y)ᵀ) x :=
    PairedMatrix.cmat (fun i j => PairedMatrix.centry hf j i)
  have hm : ContDiffAt ℝ 2 Projection.data x :=
    PairedMatrix.cmat (fun i j =>
      (ContinuousLinearMap.proj (i,j) : (V × L → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt)
  have hl : ContDiffAt ℝ 2 (fun y : V × L → ℝ => reorder σ (frame y)) x :=
    PairedMatrix.cmat (fun i j => PairedMatrix.centry hf i (σ j))
  have hr := PairedMatrix.cmul hl (PairedMatrix.cmul ht hm)
  exact contDiffAt_pi.mpr fun p => PairedMatrix.centry hr p.1 p.2

theorem surj (hx : Full x) : Function.Surjective (fderiv ℝ (change σ) x) := by
  have h1 := ((smooth σ hx).differentiableAt (by decide)).hasFDerivAt
  have h2 := ((smooth σ.symm (full σ hx)).differentiableAt (by decide)).hasFDerivAt
  have he : id =ᶠ[𝓝 x] change σ.symm ∘ change σ :=
    (neighborhood hx).mono (fun _ hy => (inverse σ hy).symm)
  have h := ((h2.comp x h1).congr_of_eventuallyEq he).unique (hasFDerivAt_id x)
  apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ (change σ) x).toLinearMap)).mp
  intro u v huv
  change fderiv ℝ (change σ) x u = fderiv ℝ (change σ) x v at huv
  have heq := congrArg (fderiv ℝ (change σ.symm) (change σ x)) huv
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,h] at heq
  exact heq

theorem pull {P : (V × L → ℝ) → Prop} (hp : ∀ᵐ y ∂volume, P y) :
    ∀ᵐ x ∂volume, Full x → P (change σ x) := by
  filter_upwards [ProjectionSubmersion.pull volume volume hp (change σ)] with x h hx
  exact h (smooth σ hx) (surj σ hx)

end Divergence.ProjectionPermute
