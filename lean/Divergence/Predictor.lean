import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two real lines with one arrow, Sections 5.2 and 5.3

The change of basis argument adapts the method of Jeffreys and Lau,
*Kähler Geometry of Quiver Varieties and Machine Learning*, Lemmas 4.13
and 4.14. See their Lean files FramedActivationDescent.lean
('framedActivation_covariant', 'quotientFramedActivation') and
FlatNetworkChart.lean ('lemma_4_14_chart'). Here the nonlinear operation
acts on an externally reconstructed vector. We check both orthogonal
projectors explicitly for the real two-vertex model.
-/

open scoped RealInnerProductSpace ENat
noncomputable section
namespace Divergence.Predictor

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Orthogonal projection onto the line spanned by v. -/
def firstProject (v x : E) : E := (⟪v,x⟫ / ‖v‖^2) • v

/-- Orthogonal projection onto the line spanned by (u,b), with the
sum inner product on the two external blocks. -/
def rootProject (u : E) (b : F) (x : E) (h : F) : E × F :=
  ((⟪u,x⟫ + ⟪b,h⟫) / (‖u‖^2 + ‖b‖^2)) • (u,b)

/-- The first residual is perpendicular to the first path vector. -/
theorem first_orthogonal (v x : E) (hv : v ≠ 0) :
    ⟪v, x - firstProject v x⟫ = 0 := by
  rw [firstProject, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)), sub_self]

/-- The second residual is perpendicular to the second path vector. -/
theorem root_orthogonal (u : E) (b : F) (x : E) (h : F)
    (hu : 0 < ‖u‖^2 + ‖b‖^2) :
    ⟪u, x - (rootProject u b x h).1⟫ + ⟪b, h - (rootProject u b x h).2⟫ = 0 := by
  simp only [rootProject, Prod.smul_fst, Prod.smul_snd, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The arbitrary map σ acts in the fixed first external space. -/
def predict (σ : E → E) (v : E) (a : ℝ) (b : F) (x : E) (h : F) : E × F :=
  rootProject (a • v) b (σ (firstProject v x)) h

theorem first_invariant (v x : E) (s : ℝ) (hs : s ≠ 0) :
    firstProject (s • v) x = firstProject v x := by
  unfold firstProject
  rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_right_comm _ (‖v‖^2)⁻¹]
  rw [show s * ⟪v,x⟫ * (s^2)⁻¹ * s = ⟪v,x⟫ by field_simp, div_eq_mul_inv]

theorem root_invariant (u : E) (b : F) (x : E) (h : F) (t : ℝ) (ht : t ≠ 0) :
    rootProject (t • u) (t • b) x h = rootProject u b x h := by
  unfold rootProject
  rw [real_inner_smul_left, real_inner_smul_left, ← mul_add, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← mul_add]
  change ((t * (⟪u,x⟫ + ⟪b,h⟫)) / (t^2 * (‖u‖^2 + ‖b‖^2))) • (t • (u,b)) = _
  rw [smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_right_comm _ (‖u‖^2 + ‖b‖^2)⁻¹]
  rw [show t * (⟪u,x⟫ + ⟪b,h⟫) * (t^2)⁻¹ * t = ⟪u,x⟫ + ⟪b,h⟫ by field_simp,
    div_eq_mul_inv]

/-- Independent changes of basis at both vertices preserve every output,
without any equivariance condition on the activation. -/
theorem predict_invariant (σ : E → E) (v : E) (a : ℝ) (b : F)
    (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    predict σ (s • v) (t * a / s) (t • b) = predict σ v a b := by
  funext x h
  unfold predict
  rw [first_invariant v x s hs, smul_smul, div_mul_cancel₀ _ hs, mul_smul,
    root_invariant _ _ _ _ _ ht]

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- Under the generation hypotheses the second path vector has positive squared norm. -/
theorem root_norm_pos (v : E) (a : ℝ) (b : F) (hv : v ≠ 0) (hab : (a,b) ≠ 0) :
    0 < a^2 * ‖v‖^2 + ‖b‖^2 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun h => hab (Prod.ext ha h)
    exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb))
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))) (sq_nonneg _)

/-- Normalization lands in the two unit spheres and preserves the predictor
for all inputs. The arrow coefficient can vanish. -/
theorem normalize_preserves_prediction (σ : E → E) (v : E) (a : ℝ) (b : F)
    (hv : v ≠ 0) (hab : (a,b) ≠ 0) :
    let r := ‖v‖
    let s := Real.sqrt (a^2*r^2 + ‖b‖^2)
    ‖r⁻¹ • v‖ = 1 ∧ (a*r/s)^2 + ‖s⁻¹ • b‖^2 = 1 ∧
    predict σ (r⁻¹ • v) (a*r/s) (s⁻¹ • b) = predict σ v a b := by
  intro r s
  have hr : 0 < r := norm_pos_iff.mpr hv
  have hp := root_norm_pos v a b hv hab
  have hs : 0 < s := Real.sqrt_pos.2 hp
  have he : s^2 = a^2*r^2 + ‖b‖^2 := Real.sq_sqrt hp.le
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_pow, mul_pow]
    field_simp
    linarith
  · rw [show a*r/s = s⁻¹*a/r⁻¹ by field_simp]
    exact predict_invariant σ v a b _ _ (inv_ne_zero hr.ne') (inv_ne_zero hs.ne')

/-- Generated two-vertex representations have nonzero first and second
incoming rows. -/
abbrev Frames (E F : Type*) [Zero E] [Zero F] :=
  {p : E × ℝ × F // p.1 ≠ 0 ∧ p.2 ≠ 0}

/-- The change of basis relation on generated representations. -/
def related (p q : Frames E F) : Prop :=
  ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ q.val = (s • p.val.1, t * p.val.2.1 / s, t • p.val.2.2)

/-- The actual predictor on equivalence classes of generated frames.
Internal bases need not be chosen during its evaluation. -/
def quotientPredict (σ : E → E) :
    Quot (related (E := E) (F := F)) → E → F → E × F :=
  Quot.lift (fun p => predict σ p.val.1 p.val.2.1 p.val.2.2) (by
    intro p q hpq
    obtain ⟨s,t,hs,ht,h⟩ := hpq
    rw [h]
    exact (predict_invariant σ p.val.1 p.val.2.1 p.val.2.2 s t hs ht).symm)

/-- The descended map has the prescribed value in every representative. -/
theorem quotient_predict_eq (σ : E → E) (p : Frames E F) :
    quotientPredict σ (Quot.mk related p) = predict σ p.val.1 p.val.2.1 p.val.2.2 := rfl

/-- This smooth formula uses no division. Its restriction to the product
of spheres agrees with the predictor. -/
def lifted (σ : E → E) (v : E) (a : ℝ) (b : F) (x : E) (h : F) : E × F :=
  (⟪a • v, σ (⟪v,x⟫ • v)⟫ + ⟪b,h⟫) • (a • v,b)

theorem lifted_eq_predict (σ : E → E) (v : E) (a : ℝ) (b : F)
    (hv : ‖v‖ = 1) (hb : a^2 + ‖b‖^2 = 1) :
    lifted σ v a b = predict σ v a b := by
  funext x h
  simp only [lifted, predict, firstProject, rootProject, norm_smul, Real.norm_eq_abs,
    hv, one_pow, mul_one, sq_abs, hb, div_one]

/-- Joint smoothness in all trainable coordinates and both external
inputs, including zero arrow coefficients. -/
theorem lifted_smooth {n : WithTop ℕ∞} (σ : E → E) (hs : ContDiff ℝ n σ) :
    ContDiff ℝ n (fun p : (E × ℝ × F) × E × F =>
      lifted σ p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  have hv : ContDiff ℝ n (fun p : (E × ℝ × F) × E × F => p.1.1) := by fun_prop
  have ha : ContDiff ℝ n (fun p : (E × ℝ × F) × E × F => p.1.2.1) := by fun_prop
  have hb : ContDiff ℝ n (fun p : (E × ℝ × F) × E × F => p.1.2.2) := by fun_prop
  have hx : ContDiff ℝ n (fun p : (E × ℝ × F) × E × F => p.2.1) := by fun_prop
  have hh : ContDiff ℝ n (fun p : (E × ℝ × F) × E × F => p.2.2) := by fun_prop
  have hσ := hs.comp ((hv.inner ℝ hx).smul hv)
  exact (((ha.smul hv).inner ℝ hσ).add (hb.inner ℝ hh)).smul ((ha.smul hv).prodMk hb)

omit [InnerProductSpace ℝ F] in
/-- The differential of the second path is (da • v + a • dv, db).
The two paths put weight 1 + a² on the first sphere and 1 on the second. -/
theorem path_weights (v dv : E) (a da : ℝ) (db : F)
    (hv : ‖v‖ = 1) (ht : ⟪v,dv⟫ = 0) :
    ‖dv‖^2 + (‖da • v + a • dv‖^2 + ‖db‖^2) =
      (1 + a^2)*‖dv‖^2 + (da^2 + ‖db‖^2) := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ht,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, hv]
  ring

/-- Section 5.2. Changing the pivot of the framing (1,a) to the second
column uses basis factors s = 1/a and t = 1. The new arrow is av.
The old prediction equals σ(s*(av)*x)/s for any activation. -/
theorem reciprocal_chart (a v : ℝ) (ha : a ≠ 0) (σ : ℝ → ℝ) (x : ℝ) :
    let s := 1 / a
    let r := a * v
    (s • ((1 : ℝ),a) = (s,1)) ∧ 1 * v / s = r ∧
      a * σ (v*x) = σ (s*r*x) / s := by
  intro s r
  have he : s * r = v := by unfold s r; field_simp
  rw [he]
  unfold s r
  refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩
  all_goals simp [ha, div_eq_mul_inv, mul_comm]

/-- Evaluating the predictor after normalizing its frames gives precisely
the division-free formula used for training on the product of spheres. -/
theorem normalized_lift_eq (σ : E → E) (v : E) (a : ℝ) (b : F)
    (hv : v ≠ 0) (hab : (a,b) ≠ 0) :
    let r := ‖v‖
    let s := Real.sqrt (a^2*r^2 + ‖b‖^2)
    lifted σ (r⁻¹ • v) (a*r/s) (s⁻¹ • b) = predict σ v a b := by
  obtain ⟨h₁,h₂,he⟩ := normalize_preserves_prediction σ v a b hv hab
  exact (lifted_eq_predict σ _ _ _ h₁ h₂).trans he

/-- Along a differentiable curve with unit first frame, the actual second
path derivative yields the path weights from Section 5.3. -/
theorem path_velocity (v : ℝ → E) (a : ℝ → ℝ) (b : ℝ → F) (t : ℝ)
    (dv : E) (da : ℝ) (db : F) (hv : ∀ r, ‖v r‖ = 1)
    (hdv : HasDerivAt v dv t) (hda : HasDerivAt a da t) (hdb : HasDerivAt b db t) :
    let d := deriv (fun r => (a r • v r, b r)) t
    ‖dv‖^2 + (‖d.1‖^2 + ‖d.2‖^2) =
      (1 + (a t)^2)*‖dv‖^2 + (da^2 + ‖db‖^2) := by
  have ht : ⟪v t,dv⟫ = 0 := by
    have hd := hdv.norm_sq
    simp only [hv, one_pow] at hd
    have he := hd.unique (hasDerivAt_const t (1 : ℝ))
    linarith
  have h : HasDerivAt (fun r => (a r • v r, b r)) (da • v t + a t • dv, db) t := by
    rw [add_comm]
    exact (hda.smul hdv).prodMk hdb
  dsimp only
  rw [h.deriv]
  exact path_weights _ _ _ _ _ (hv t) ht

/-- Section 5.4, reduction of squared error for one input at a tree root.
The normalized path row is (u,b). The raw child inputs x are replaced by
their activated reconstructions z before the final projection. -/
theorem root_gain (u : E) (b : F) (x z : E) (h : F)
    (hunit : ‖u‖^2 + ‖b‖^2 = 1) :
    let y := rootProject u b z h
    ‖x‖^2 + ‖h‖^2 - (‖x - y.1‖^2 + ‖h - y.2‖^2) =
      (⟪u,x⟫ + ⟪b,h⟫)^2 - (⟪u,x⟫ - ⟪u,z⟫)^2 := by
  simp only [rootProject, hunit, div_one, Prod.smul_fst, Prod.smul_snd,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm u x,
    real_inner_comm b h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [congrArg (fun r : ℝ => (⟪u,z⟫ + ⟪b,h⟫)^2 * r) hunit]

/-- The root gain formula for an arbitrary finite training set. This is
J from Section 5.4, written as a sum over examples. -/
theorem total_root_gain {ι : Type*} (I : Finset ι) (u : E) (b : F)
    (x z : ι → E) (h : ι → F) (hunit : ‖u‖^2 + ‖b‖^2 = 1) :
    let y := fun i => rootProject u b (z i) (h i)
    (∑ i ∈ I, (‖x i‖^2 + ‖h i‖^2)) -
      (∑ i ∈ I, (‖x i - (y i).1‖^2 + ‖h i - (y i).2‖^2)) =
    (∑ i ∈ I, (⟪u,x i⟫ + ⟪b,h i⟫)^2) - ∑ i ∈ I, (⟪u,x i⟫ - ⟪u,z i⟫)^2 := by
  intro y
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => root_gain u b (x i) (z i) (h i) hunit

end Divergence.Predictor
