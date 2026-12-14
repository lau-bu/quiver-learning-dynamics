import Divergence.ReferenceField

/-! Chain rule for the fast derivative p, squared distance to the
reference, and the dissipation bound. -/

open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceVelocity
open ReferenceField ReferenceControl Barrier
variable {T P : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {G : ℝ × P → ℝ} {p : ℝ × P → P} {ε : ℝ} {u : T → P}
    {L : State T → ℝ} {x : State T} {J : T →L[ℝ] P}

omit [CompleteSpace T] in
theorem abs_coeff (hε : ε^2 = 1) (hw : 0 < scale ε x) :
    |coeff x| = scale ε x := by
  have eq : scale ε x ^ 2 = coeff x ^ 2 := by
    change (ε * coeff x)^2 = _
    rw [mul_pow,hε,one_mul]
  nlinarith only [hw,eq,sq_abs (coeff x),abs_nonneg (coeff x)]

theorem fast (hε : ε^2 = 1) (hw : 0 < scale ε x)
    (hu : HasFDerivAt u J (theta x)) (j : Jet G p (coord ε u x))
    {W : ℝ} (hw' : scale ε (-_root_.gradient L x) = W)
    (ht : theta (-_root_.gradient L x) = -coeff x • J.adjoint (p (coord ε u x))) :
    let s := (scale ε x)⁻¹
    velocity L (p ∘ coord ε u) x
      ((-s⁻¹^2) • j.A (J (J.adjoint (p (coord ε u x)))) +
        ((-W*s^2) • j.B + (s*W) • j.A (loc u x))) := by
  intro s α t h hα
  have h1 := coord_velocity hw hu h hα
  rw [hw',ht] at h1
  have h2 := (show HasFDerivAt p j.dp (coord ε u (α t)) from h.symm ▸ j.pl).comp_hasDerivAt t h1
  rw [j.evalp,map_add,map_smul,map_smul,map_smul,map_smul,smul_smul,mul_neg,← sq] at h2
  have eq : s⁻¹^2 = coeff x ^ 2 := by
    rw [show s = (scale ε x)⁻¹ from rfl,inv_inv,← abs_coeff hε hw,sq_abs]
  rw [eq,add_comm,add_assoc]
  exact h2

theorem distance {a : T} {K s : ℝ} (hk : 0 < K)
    (hε : ε^2 = 1) (hw : 0 < scale ε x) (hs : s = (scale ε x)⁻¹)
    (ha : ‖theta x-a‖ ≤ K) {q : P}
    (ht : theta (-_root_.gradient L x) = -coeff x • J.adjoint q)
    (hj : ‖J.adjoint q‖ ≤ K*‖q‖) :
    ∃ d, along L (distSq a) x d ∧ d ≤ 2*K^2 * (‖q‖/s) := by
  refine ⟨2 * ⟪theta x-a,theta (-_root_.gradient L x)⟫,?_,?_⟩
  · intro α t he hα
    have h := ((theta.hasFDerivAt.comp_hasDerivAt t hα).sub_const a).norm_sq
    simp only [Function.comp_apply,he] at h
    exact h
  · have h := real_inner_le_norm (theta x-a) (theta (-_root_.gradient L x))
    rw [ht,norm_smul,Real.norm_eq_abs,abs_neg,abs_coeff hε hw] at h
    rw [ht,hs,div_inv_eq_mul]
    linarith only [h,mul_le_mul_of_nonneg_right ha
      (mul_nonneg hw.le (norm_nonneg (J.adjoint q))),
      mul_le_mul_of_nonneg_left hj (mul_nonneg hk.le hw.le)]

theorem energy {K s : ℝ} (hk : 0 < K)
    (hε : ε^2 = 1) (hw : 0 < scale ε x) (hs : s = (scale ε x)⁻¹)
    {q : P} (ht : theta (-_root_.gradient L x) = -coeff x • J.adjoint q)
    (hj : ‖q‖^2 ≤ K*‖J.adjoint q‖^2) :
    (‖q‖/s)^2 ≤ K * ‖_root_.gradient L x‖^2 := by
  have eq : ‖-_root_.gradient L x‖^2 =
      ‖coeff (-_root_.gradient L x)‖^2 + ‖theta (-_root_.gradient L x)‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [ht,norm_smul,Real.norm_eq_abs (-coeff x),abs_neg,abs_coeff hε hw,norm_neg] at eq
  rw [hs,div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg (scale ε x)),
    congrArg (fun a => K*a) eq,mul_nonneg hk.le (sq_nonneg ‖coeff (-_root_.gradient L x)‖)]

omit [CompleteSpace P] in
theorem remainder {s g K : ℝ} {z q B V : P}
    (hs : 0 < s) (hs1 : s ≤ 1) (hk : 0 < K)
    (hg : |g| ≤ K) (hz : ‖z‖ ≤ K) (hb : ‖B‖ ≤ K) (hv : ‖V‖ ≤ K) :
    let W := s^2*g-s*⟪z,q⟫
    ‖(-W*s^2) • B + (s*W) • V‖ ≤ (2*K^2)*s^3 + (2*K^2)*s^2*‖q‖ := by
  intro W
  have hq := (abs_real_inner_le_norm z q).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg q))
  have hw : |W| ≤ s^2*K + s*(K*‖q‖) := by
    unfold W
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_pos (pow_pos hs 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hg (sq_nonneg s))
      (mul_le_mul_of_nonneg_left hq hs.le)
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,
    abs_of_pos hs,abs_of_pos (pow_pos hs 2)]
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*K*s by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ |W| *s^2 by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ s*|W| by positivity),
    mul_le_mul_of_nonneg_left hs1 (show 0 ≤ |W| *s*K by positivity)]

end Divergence.ReferenceVelocity
