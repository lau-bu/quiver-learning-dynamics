import Divergence.ProjectionRows

/-! From the fitted input vectors and predictions to the root covariance
formula. A root path vector w predicts a multiple of w. The multiplier
is the child coefficient plus the direct root contribution. -/
open Set Filter Topology Matrix
noncomputable section
namespace Divergence.ProjectionErrors
open Divergence.ProjectionRows Divergence.ProjectionRoot Divergence.ProjectionDraw

variable {I J N V D : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype N]

def w (v : I ⊕ J → ℝ) (t : ℝ) : Columns I J → ℝ :=
  let k := Real.sqrt (1-t*t)
  Sum.elim (fun i => k * v (.inl i)) (ProjectionRoot.insert (fun j => v (.inr j)) k t)

def child (x : Columns I J → ℝ) (v : I ⊕ J → ℝ) :=
  ∑ i, v (.inl i) * x (.inl i)

def direct (x : Columns I J → ℝ) (v : I ⊕ J → ℝ) (t : ℝ) :=
  ∑ j, w v t (.inr j) * x (.inr j)

def predict (x : Columns I J → ℝ) (v : I ⊕ J → ℝ) (t ℓ : ℝ) (i : Columns I J) :=
  (Real.sqrt (1-t*t) * ℓ + direct x v t) * w v t i

theorem unit {v : I ⊕ J → ℝ} (hv : (∑ i, v i ^ 2) = 1) {t : ℝ} (ht : 0 ≤ 1-t*t) :
    (∑ i, w v t i ^ 2) = 1 := by
  rw [Fintype.sum_sum_type] at hv
  simp only [Fintype.sum_sum_type,w,Sum.elim_inl,Sum.elim_inr,Fintype.sum_option,
    ProjectionRoot.insert,mul_pow,Real.sq_sqrt ht,← Finset.mul_sum]
  linarith only [congrArg (fun r => (1-t*t)*r) hv]

theorem reduction (x : Columns I J → ℝ) {v : I ⊕ J → ℝ} (hv : (∑ i, v i ^ 2) = 1)
    {t : ℝ} (ht : 0 ≤ 1-t*t) (ℓ : ℝ) :
    let k := Real.sqrt (1-t*t)
    (∑ i, (x i - predict x v t ℓ i)^2) = (∑ i, x i ^ 2) -
      (k^2 * (child x v ^ 2 - (child x v - ℓ)^2) +
        2 * (k * child x v) * direct x v t + direct x v t ^ 2) := by
  intro k
  have he : (∑ i, w v t i * x i) = k * child x v + direct x v t := by
    rw [Fintype.sum_sum_type]
    unfold child direct
    rw [Finset.mul_sum]
    simp only [w,Sum.elim_inl,mul_assoc,k]
  unfold predict
  rw [ProjectionRows.error x _ _ (unit hv ht),he]
  unfold k
  ring

def cost (T : Matrix N V ℝ) (a : ℝ) (A : Frame V I J) (v : I ⊕ J → ℝ) (t : ℝ) (ℓ : N → ℝ) :=
  ∑ n, a * ∑ i, (ProjectionRows.row T a A n i -
    predict (ProjectionRows.row T a A n) v t (ℓ n) i)^2

def baseline (T : Matrix N V ℝ) (a : ℝ) (A : Frame V I J) :=
  ∑ n, a * ∑ i, (ProjectionRows.row T a A n i)^2

variable [DecidableEq I] [LinearOrder J] [TopologicalSpace D]

def childGain (T : Matrix N V ℝ) (a : ℝ) (A : Frame V I J) (v : I ⊕ J → ℝ)
    (ℓ : N → ℝ) := ∑ n, a *
  ((child (ProjectionRows.row T a A n) v)^2 - (child (ProjectionRows.row T a A n) v - ℓ n)^2)

/-- The complete weighted squared error is the zero-predictor baseline
less the reduction encoded by the mixed and root covariance blocks. -/
theorem identity (T : Matrix N V ℝ) (a : ℝ) (A : Frame V I J)
    (B : ProjectionFamily.Family (Base V I) D I J) (s : D) (ℓ : N → ℝ)
    (hb : B.b (ProjectionLift.left A,safe (variance (covariance T a) A)) s =
      childGain T a A (B.v s) ℓ)
    {t : ℝ} (ht : 0 ≤ 1-t*t) :
    cost T a A (B.v s) t ℓ =
      baseline T a A - ProjectionRoot.full (covariance T a) A B s t := by
  let X := fun n i => ProjectionRows.row T a A n (.inl i)
  let Y := fun n j => ProjectionRows.row T a A n (.inr j)
  let k := Real.sqrt (1-t*t)
  let u := fun i => k * B.v s (.inl i)
  let b := ProjectionRoot.insert (fun j => B.v s (.inr j)) k t
  have hc : cross u b (fun i j => ProjectionFormula.W (covariance T a) A (.inl i) (.inr j)) =
      ∑ n, a * (2 * (k * child (ProjectionRows.row T a A n) (B.v s)) *
        direct (ProjectionRows.row T a A n) (B.v s) t) := by
    unfold cross
    simp_rw [moment]
    refine (bilinear a 2 X Y u b).trans ?_
    apply Finset.sum_congr rfl
    intro n _
    have he : (∑ i, u i * X n i) = k * child (ProjectionRows.row T a A n) (B.v s) := by
      unfold child
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_assoc k (B.v s (.inl i)) (X n i))
    rw [he]
    rfl
  have hg : block b (fun i j => ProjectionFormula.W (covariance T a) A (.inr i) (.inr j)) =
      ∑ n, a * direct (ProjectionRows.row T a A n) (B.v s) t ^ 2 := by
    unfold block
    simp_rw [moment]
    simpa only [one_mul,sq] using! bilinear a 1 Y Y b b
  unfold ProjectionRoot.full
  dsimp only
  rw [hb,hc,hg]
  unfold childGain cost baseline
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [reduction _ (B.unit s) ht]
  ring

end Divergence.ProjectionErrors
