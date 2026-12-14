import Mathlib.Analysis.InnerProductSpace.ProdL2
import Divergence.Barrier
import Mathlib.Tactic.Positivity

/-! Differential identity for the exact two-supervised-output loss.
We use the Euclidean product inner product, so all three blocks train. -/
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.OutputsModel
variable {T U W H M : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]

abbrev State (T U W : Type*) := WithLp 2 (T × WithLp 2 (U × W))

def theta : State T U W →L[ℝ] T := WithLp.fstL 2 ℝ _ _
def coeff : State T U W →L[ℝ] U :=
  (WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
def output : State T U W →L[ℝ] W :=
  (WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)

def pack (t : T) (a : U) (w : W) : State T U W := WithLp.toLp 2 (t,WithLp.toLp 2 (a,w))

variable (B : T → U →L[ℝ] H) (A : H →L[ℝ] W →L[ℝ] M) (Y : M) (y : H)

def feature (x : State T U W) : H := B (theta x) (coeff x)
def product (x : State T U W) : M := A (feature B x) (output x)
def loss (x : State T U W) := (‖feature B x - y‖^2 + ‖product B A x - Y‖^2)/2
def balance (x : State T U W) := (‖output x‖^2 - ‖coeff x‖^2)/2

theorem bound (x : State T U W) : ‖output x‖ ≤ ‖x‖ ∧ balance x ≤ ‖output x‖^2 := by
  refine ⟨?_,?_⟩
  · have hi : ‖x‖^2 = ‖theta x‖^2 + (‖coeff x‖^2 + ‖output x‖^2) := by
      rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
      rfl
    nlinarith [norm_nonneg x,norm_nonneg (output x),sq_nonneg ‖theta x‖,sq_nonneg ‖coeff x‖]
  unfold balance
  linarith [sq_nonneg ‖coeff x‖,sq_nonneg ‖output x‖]

theorem smooth_feature (hs : ContDiff ℝ 2 B) :
    ContDiff ℝ 2 (feature B : State T U W → H) :=
  (hs.comp (theta (U := U) (W := W)).contDiff).clm_apply (coeff (T := T) (W := W)).contDiff

theorem smooth (hs : ContDiff ℝ 2 B) : ContDiff ℝ 2 (loss B A Y y) := by
  have h := smooth_feature (W := W) B hs
  have f := ((A.contDiff.comp h).clm_apply output.contDiff).sub (contDiff_const (c := Y))
  exact (((h.sub (contDiff_const (c := y))).norm_sq ℝ).add (f.norm_sq ℝ)).div_const 2

/-- Both outputs are coupled, but the product has zero velocity along
the balance gradient. The scalar loss is the only surviving derivative. -/
theorem drift [CompleteSpace T] [CompleteSpace U] [CompleteSpace W]
    (hs : ContDiff ℝ 2 B) (x : State T U W) :
    Barrier.along (loss B A Y y) balance x (‖feature B x‖^2 - ⟪y,feature B x⟫) := by
  let V := pack (0:T) (-coeff x) (output x)
  let γ := fun t : ℝ => x + t • V
  have dg : HasDerivAt γ V 0 := by
    simpa only [γ,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const V).const_add x
  have g0 : γ 0 = x := by simp [γ]
  have dc : HasDerivAt (fun t => coeff (γ t)) (-coeff x) 0 :=
    by have e := (coeff (T := T) (U := U) (W := W)).hasFDerivAt.comp_hasDerivAt _ dg
       exact e
  have dw : HasDerivAt (fun t => output (γ t)) (output x) 0 :=
    by have e := (output (T := T) (U := U) (W := W)).hasFDerivAt.comp_hasDerivAt _ dg
       exact e
  have dt : HasDerivAt (fun t => theta (γ t)) 0 0 :=
    by have e := (theta (T := T) (U := U) (W := W)).hasFDerivAt.comp_hasDerivAt _ dg
       exact e
  have dB := ((hs.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ dt)
  have dh : HasDerivAt (fun t => feature B (γ t)) (-feature B x) 0 := by
    simpa only [Function.comp_def,feature,g0,map_zero,zero_apply,zero_add,map_neg] using
      dB.clm_apply dc
  have df : HasDerivAt (fun t => product B A (γ t)) 0 0 := by
    simpa only [Function.comp_def,product,g0,map_neg,neg_apply,neg_add_cancel]
      using (A.hasFDerivAt.comp_hasDerivAt _ dh).clm_apply dw
  let g := gradient (loss B A Y y) x
  have grad : HasDerivAt (fun t => loss B A Y y (γ t)) ⟪g,V⟫ 0 := by
    have hg : HasGradientAt (loss B A Y y) g (γ 0) := by
      rw [g0]
      exact ((smooth B A Y y hs).differentiable (by decide) x).hasGradientAt
    exact hg.hasFDerivAt.comp_hasDerivAt _ dg
  have loss_d := (((dh.sub_const y).norm_sq).add ((df.sub_const Y).norm_sq)).div_const 2
  have eq := grad.unique loss_d
  simp only [g0,inner_zero_right,inner_neg_right,
    inner_sub_left,real_inner_self_eq_norm_sq] at eq
  intro α s hα hsol
  have du := coeff.hasFDerivAt.comp_hasDerivAt s hsol
  have dv := output.hasFDerivAt.comp_hasDerivAt s hsol
  have e := (dv.norm_sq.sub du.norm_sq).div_const 2
  change HasDerivAt (fun r => balance (α r))
    ((2 * ⟪output (α s),output (-g)⟫ - 2 * ⟪coeff (α s),coeff (-g)⟫)/2) s at e
  rw [hα,map_neg,map_neg,inner_neg_right,inner_neg_right,real_inner_comm (output g),
    real_inner_comm (coeff g)] at e
  have id : ⟪g,V⟫ = -⟪coeff g,coeff x⟫ + ⟪output g,output x⟫ := by
    change ⟪theta g,(0:T)⟫ + (⟪coeff g,-coeff x⟫ + ⟪output g,output x⟫) = _
    rw [inner_zero_right,zero_add,inner_neg_right]
  have ee : ⟪g,V⟫ = (2 * (- (‖feature B x‖ ^ 2 - ⟪y,feature B x⟫)) + 2 * 0) / 2 := by
    exact eq
  convert! e using 1
  linarith only [id,ee]

end Divergence.OutputsModel
