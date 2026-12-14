import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! Gram-Schmidt on ordered inputs. The construction is smooth at
independent families, depends only on preceding columns and the
current one, and commutes to first order with infinitesimal rotations. -/
open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ProjectionSchmidt

variable {L H E : Type*} [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem step (f : L → H) (i : L) : gramSchmidt ℝ f i =
    f i - ∑ j ∈ Finset.Iio i, (⟪gramSchmidt ℝ f j, f i⟫ / ‖gramSchmidt ℝ f j‖^2) •
      gramSchmidt ℝ f j := by
  rw [eq_sub_iff_add_eq]
  simpa using (gramSchmidt_def'' ℝ f i).symm

theorem preceding {f g : L → H} (i : L) (h : ∀ j ≤ i, f j = g j) :
    gramSchmidt ℝ f i = gramSchmidt ℝ g i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [step,step _ i,h i le_rfl]
    apply congrArg (g i - ·)
    apply Finset.sum_congr rfl
    intro j hj
    have hji := Finset.mem_Iio.mp hj
    rw [ih j hji (fun k hk => h k (hk.trans hji.le))]

theorem smooth {f : E → L → H} {x : E}
    (hf : ∀ i, ContDiffAt ℝ 2 (fun t => f t i) x) (hi : LinearIndependent ℝ (f x))
    (i : L) : ContDiffAt ℝ 2 (fun t => gramSchmidt ℝ (f t) i) x := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp_rw [step (f _) i]
    refine (hf i).sub (ContDiffAt.sum fun j hj => ?_)
    have h := ih j (Finset.mem_Iio.mp hj)
    have hn := gramSchmidt_ne_zero j hi
    exact (((h.inner ℝ (hf i)).div ((h.norm ℝ hn).pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).smul h)

theorem smooth_normal {f : E → L → H} {x : E}
    (hf : ∀ i, ContDiffAt ℝ 2 (fun t => f t i) x) (hi : LinearIndependent ℝ (f x))
    (i : L) : ContDiffAt ℝ 2 (fun t => gramSchmidtNormed ℝ (f t) i) x := by
  have h := smooth hf hi i
  have hn := gramSchmidt_ne_zero i hi
  simpa only [gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq,Pi.smul_apply,Pi.inv_apply] using!
    ((h.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul h

def Skew (A : H →L[ℝ] H) := ∀ x y, ⟪x,A y⟫ + ⟪A x,y⟫ = 0

variable {A : H →L[ℝ] H} (ha : Skew A)

include ha in
theorem norm_sq {f : ℝ → H} (hf : HasDerivAt f (A (f 0)) 0) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) 0 0 := by
  simpa only [ha (f 0) (f 0),real_inner_self_eq_norm_sq] using hf.inner ℝ hf

include ha in
theorem rotation {f : ℝ → L → H}
    (hf : ∀ i, HasDerivAt (fun t => f t i) (A (f 0 i)) 0) (hi : LinearIndependent ℝ (f 0))
    (i : L) : HasDerivAt (fun t => gramSchmidt ℝ (f t) i) (A (gramSchmidt ℝ (f 0) i)) 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp_rw [step (f _) i]
    rw [map_sub,map_sum]
    apply HasDerivAt.fun_sub (hf i)
    apply HasDerivAt.fun_sum
    intro j hj
    have h := ih j (Finset.mem_Iio.mp hj)
    have hn := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j hi)
    have hq := (h.inner ℝ (hf i)).div (norm_sq ha h) (pow_ne_zero 2 hn)
    simpa only [ha _ _,zero_mul,mul_zero,sub_zero,zero_div,zero_smul,add_zero,map_smul,
      Pi.div_apply] using hq.fun_smul h

include ha in
theorem rotation_normal {f : ℝ → L → H}
    (hf : ∀ i, HasDerivAt (fun t => f t i) (A (f 0 i)) 0) (hi : LinearIndependent ℝ (f 0))
    (i : L) :
    HasDerivAt (fun t => gramSchmidtNormed ℝ (f t) i) (A (gramSchmidtNormed ℝ (f 0) i)) 0 := by
  have h := rotation ha hf hi i
  have hn := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hi)
  have hq : HasDerivAt (fun t => ‖gramSchmidt ℝ (f t) i‖) 0 0 := by
    simpa using (norm_sq ha h).sqrt (pow_ne_zero 2 hn)
  simpa [gramSchmidtNormed] using (hq.inv hn).fun_smul h

end Divergence.ProjectionSchmidt
