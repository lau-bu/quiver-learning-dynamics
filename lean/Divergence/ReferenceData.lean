import Divergence.ReferenceVelocity
import Divergence.ReferenceRectangle
import Divergence.Reference

/-! The exact fixed-reference loss in the orthogonal tangent/normal
splitting. The local graph and its section are the constant-rank
coordinates. Bounds are solely on derivatives in that local chart. -/

open Filter Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceData
open ReferenceField ReferenceVelocity ReferenceRectangle ReferenceDynamics ReferenceEstimates

variable {T P Y : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def prediction (u : T → P) (h : T → Y) (x : State T) :=
  (loc u x,coeff x • h (theta x))

def loss (u : T → P) (h : T → Y) (z₀ : P) (y : Y) (x : State T) :=
  ‖loc u x - z₀‖^2/2 + ‖coeff x • h (theta x) - y‖^2/2

/-- Local constant rank data. The tangent coordinate is u. The normal
coordinate is h, which factors as Q after u near the reference t₀.
The bounds concern the derivatives of u and the extended map G only.
No dynamical estimate, solution or initial condition is assumed. -/
structure Data (u : T → P) (h : T → Y) (t₀ : T) (z₀ : P) (y : Y) (Q : P → Y) where
  ε : ℝ
  sign : ε^2 = 1
  oriented : ε*coefficient Q z₀ y = |coefficient Q z₀ y|
  curved : coefficient Q z₀ y ≠ 0
  su : ContDiff ℝ 2 u
  sh : ContDiff ℝ 2 h
  sQ : ContDiffAt ℝ 2 Q 0
  hQ : Q 0 = 0
  dQ : fderiv ℝ Q 0 = 0
  lift : P → T
  lift0 : lift 0 = t₀
  liftC : ContinuousAt lift 0
  liftU : ∀ᶠ v in 𝓝 (0:P), u (lift v) = v
  R : ℝ
  W : ℝ
  δ : ℝ
  c : ℝ
  K : ℝ
  hR : 0 < R
  hW : 1 ≤ W
  hδ : 0 < δ
  hδ' : δ ≤ 1
  hc : 0 < c
  hK : 1 ≤ K
  tbound : ‖t₀‖ ≤ K
  rbound : R ≤ K^2
  graph : ∀ t, ‖t-t₀‖^2 ≤ R → h =ᶠ[𝓝 t] Q ∘ u
  p : ℝ × P → P
  g : ℝ × P → ℝ
  p0 : ∀ z, ‖z-z₀‖ ≤ δ → p (0,z) = z-z₀
  cg : ContinuousAt g (0,z₀)
  cn : ContinuousAt (normal ε Q) (0,z₀)
  jets : ∀ (s : ℝ) (z : P), s ∈ Icc 0 W⁻¹ → ‖z-z₀‖ ≤ δ →
    ∃ j : Jet (G ε Q z₀ y) p (s,z),
      j.g = g (s,z) ∧ c ≤ j.g ∧ |j.g| ≤ K ∧ ‖j.B‖ ≤ K ∧ ‖j.A z‖ ≤ K ∧
      ‖z‖ ≤ K ∧ 2*K^2*s^4*(1+‖p (s,z)‖) ≤ c ∧
      ∀ t, ‖t-t₀‖^2 ≤ R → ∀ q,
        let J := fderiv ℝ u t
        ‖J.adjoint q‖ ≤ K*‖q‖ ∧ ‖q‖^2 ≤ K*‖J.adjoint q‖^2 ∧
        2*c*‖q‖^2 ≤ ⟪q,j.A (J (J.adjoint q))⟫

variable {u : T → P} {h : T → Y} {t₀ : T} {z₀ : P} {y : Y} {Q : P → Y}
    (a : Data u h t₀ z₀ y Q)

def bound (K : ℝ) := 9*(2*K^2)^2*(1+K)
def U := box (scale a.ε) (distSq t₀) (loc u) z₀ a.R a.W a.δ

omit [CompleteSpace T] [CompleteSpace P] in
theorem smooth (hu : ContDiff ℝ 2 u) (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 2 (loss u h z₀ y) := by
  have a : ContDiff ℝ 2 (loc u) := coeff.contDiff.smul (hu.comp theta.contDiff)
  have b : ContDiff ℝ 2 (fun x : State T => coeff x • h (theta x)) :=
    coeff.contDiff.smul (hh.comp theta.contDiff)
  exact (((a.sub (contDiff_const (c := z₀))).norm_sq ℝ).div_const 2).add
    (((b.sub (contDiff_const (c := y))).norm_sq ℝ).div_const 2)

variable {x : State T}

theorem small (hx : x ∈ U a) :
    0 < scale a.ε x ∧ (scale a.ε x)⁻¹ ∈ Icc 0 a.W⁻¹ ∧ (scale a.ε x)⁻¹ ≤ 1 := by
  have hw : 1 ≤ scale a.ε x := a.hW.trans hx.2.1
  have he := zero_lt_one.trans_le hw
  exact ⟨he,⟨(inv_pos.mpr he).le,(inv_le_inv₀ he (zero_lt_one.trans_le a.hW)).mpr hx.2.1⟩,
    inv_le_one_of_one_le₀ hw⟩

theorem visible (hx : x ∈ U a) :
    (fun x => coeff x • h (theta x)) =ᶠ[𝓝 x] (normal a.ε Q ∘ coord a.ε u) := by
  have hg := (a.graph (theta x) hx.1).comp_tendsto theta.continuous.continuousAt.tendsto
  filter_upwards [hg,(scale a.ε).continuous.continuousAt.eventually
    (lt_mem_nhds (small a hx).1)] with y hy hw
  have sw : scale a.ε y ≠ 0 := ne_of_gt hw
  have e1 : a.ε / (scale a.ε y)⁻¹ = coeff y := by
    rw [div_inv_eq_mul]
    change a.ε*(a.ε * coeff y) = _
    rw [← mul_assoc,← sq,a.sign,one_mul]
  have e2 : (a.ε * (scale a.ε y)⁻¹) * coeff y = 1 := by
    rw [mul_right_comm]
    exact mul_inv_cancel₀ sw
  change h (theta y) = Q (u (theta y)) at hy
  simp only [Function.comp_apply,normal,coord,loc,e1,hy,smul_smul,e2,one_smul]

theorem equal (hx : x ∈ U a) :
    loss u h z₀ y =ᶠ[𝓝 x] (G a.ε Q z₀ y ∘ coord a.ε u) := by
  filter_upwards [visible a hx] with t ht
  unfold loss
  rw [ht]
  rfl

theorem magnitude (hx : x ∈ U a) : ‖theta x-t₀‖ ≤ a.K ∧
    ‖x‖ ≤ bound a.K + scale a.ε x := by
  have h : ‖theta x-t₀‖^2 ≤ a.K^2 := hx.1.trans a.rbound
  have h1 := a.hK
  have kk : ‖theta x-t₀‖ ≤ a.K := by nlinarith
  refine ⟨kk,?_⟩
  have h2 : ‖x‖^2 = ‖coeff x‖^2+‖theta x‖^2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h3 : ‖x‖ ≤ ‖coeff x‖ + ‖theta x‖ := by
    nlinarith only [h2,norm_nonneg (coeff x),norm_nonneg (theta x),
      mul_nonneg (norm_nonneg (coeff x)) (norm_nonneg (theta x))]
  rw [Real.norm_eq_abs,abs_coeff a.sign (small a hx).1] at h3
  have h4 : a.K ≤ a.K^4 := by exact le_self_pow₀ h1 (by decide)
  unfold bound
  linarith only [h3,kk,h1,h4,a.tbound,norm_le_norm_sub_add (theta x) t₀,
    pow_nonneg (zero_le_one.trans h1) 5]

theorem center : a.g (0,z₀) = |coefficient Q z₀ y| ∧ a.p (0,z₀) = 0 := by
  obtain ⟨j,hg,_⟩ := a.jets 0 z₀ (left_mem_Icc.mpr (inv_nonneg.mpr (zero_le_one.trans a.hW)))
    (by simpa using a.hδ.le)
  rw [← hg,boundary j a.sign a.sQ a.hQ a.dQ,a.oriented,a.p0 _ (by simpa using a.hδ.le),sub_self]
  exact ⟨rfl,rfl⟩

end Divergence.ReferenceData
