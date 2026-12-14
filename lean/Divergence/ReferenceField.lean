import Divergence.ReferenceEstimates
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Euclidean equations of the two trainable blocks of the fixed-reference
network. The chart uses w = εa and z = a u(θ), with the original
Euclidean metric on (a,θ). -/

open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceField
open ReferenceControl ReferenceEstimates Barrier
abbrev State (T : Type*) := WithLp 2 (ℝ × T)
variable {T P : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

def theta : State T →L[ℝ] T := WithLp.sndL 2 ℝ _ _
def coeff : State T →L[ℝ] ℝ := WithLp.fstL 2 ℝ _ _
def scale (ε : ℝ) : State T →L[ℝ] ℝ := ε • coeff
def pack (a : ℝ) (t : T) : State T := WithLp.toLp 2 (a,t)
def loc (u : T → P) (x : State T) := coeff x • u (theta x)
def distSq (t : T) (x : State T) := ‖theta x - t‖^2
def coord (ε : ℝ) (u : T → P) (x : State T) := ((scale ε x)⁻¹,loc u x)

/-- Supplied differentials of G(s,z) and p(s,z)=G_z(s,z). -/
structure Jet (G : ℝ × P → ℝ) (p : ℝ × P → P) (y : ℝ × P) where
  g : ℝ
  B : P
  A : P →L[ℝ] P
  dG : (ℝ × P) →L[ℝ] ℝ
  dp : (ℝ × P) →L[ℝ] P
  gl : HasFDerivAt G dG y
  pl : HasFDerivAt p dp y
  evalg : ∀ r q, dG (r,q) = g*r + ⟪p y,q⟫
  evalp : ∀ r q, dp (r,q) = r • B + A q

variable {G : ℝ × P → ℝ} {p : ℝ × P → P} {ε : ℝ} {u : T → P}
    {L : State T → ℝ} {x : State T} {J : T →L[ℝ] P}

omit [CompleteSpace T] [CompleteSpace P] in
theorem coord_velocity (hw : 0 < scale ε x) (hu : HasFDerivAt u J (theta x))
    {v : State T} {α : ℝ → State T} {t} (ht : α t = x) (dh : HasDerivAt α v t) :
    HasDerivAt (fun r => coord ε u (α r))
      (-(scale ε v)*((scale ε x)⁻¹)^2, ((scale ε x)⁻¹*scale ε v) • loc u x +
        coeff x • J (theta v)) t := by
  have hw' := (scale ε).hasFDerivAt.comp_hasDerivAt t dh
  have h1 := hw'.inv (by simpa only [Function.comp_apply,ht] using hw.ne')
  have ha := coeff.hasFDerivAt.comp_hasDerivAt t dh
  have ht' := theta.hasFDerivAt.comp_hasDerivAt t dh
  have h2 := ha.smul ((show HasFDerivAt u J (theta (α t)) from ht.symm ▸ hu).comp_hasDerivAt t ht')
  simp only [Function.comp_apply,ht] at h1 h2
  have eq : ((scale ε x)⁻¹ * scale ε v) * coeff x = coeff v := by
    have ex : scale ε x ≠ 0 := hw.ne'
    change ε * coeff x ≠ 0 at ex
    change ((ε*coeff x)⁻¹*(ε*coeff v))*coeff x = coeff v
    field_simp [(mul_ne_zero_iff.mp ex).1,(mul_ne_zero_iff.mp ex).2]
  unfold loc
  rw [smul_smul,eq]
  convert h1.prodMk h2 using 1
  · rfl
  · simp [div_eq_mul_inv,inv_pow,add_comm]

/-- Testing the graph differential separately on coefficient and
parameter variations identifies both Euclidean velocities. -/
theorem gradient (hε : ε^2 = 1) (hw : 0 < scale ε x)
    (hu : HasFDerivAt u J (theta x)) (hL : DifferentiableAt ℝ L x)
    (he : L =ᶠ[𝓝 x] G ∘ coord ε u) (j : Jet G p (coord ε u x)) :
    scale ε (-_root_.gradient L x) =
      (scale ε x)⁻¹^2*j.g - (scale ε x)⁻¹*⟪loc u x,p (coord ε u x)⟫ ∧
    theta (-_root_.gradient L x) = -coeff x • J.adjoint (p (coord ε u x)) := by
  let s := (scale ε x)⁻¹
  let b := p (coord ε u x)
  let g := _root_.gradient L x
  have e (v : State T) : ⟪g,v⟫ = j.g * (-(scale ε v)*s^2) +
      ⟪b,(s*scale ε v) • loc u x + coeff x • J (theta v)⟫ := by
    let α := fun r : ℝ => x + r • v
    have eq : α 0 = x := by simp [α]
    have ha : HasDerivAt α v 0 := by
      simpa only [α,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have h1 : HasDerivAt (fun t => L (α t)) ⟪g,v⟫ 0 :=
      (show HasGradientAt L g (α 0) from eq.symm ▸ hL.hasGradientAt).hasFDerivAt.comp_hasDerivAt _ ha
    have h2 := coord_velocity hw hu eq ha
    have hg := (show HasFDerivAt G j.dG (coord ε u (α 0)) from eq.symm ▸ j.gl).comp_hasDerivAt 0 h2
    rw [j.evalg] at hg
    apply h1.unique
    apply hg.congr_of_eventuallyEq
    exact he.comp_tendsto (show Tendsto α (𝓝 0) (𝓝 x) from eq ▸ ha.continuousAt.tendsto)
  constructor
  · have eq := e (pack ε 0)
    have ee : scale ε (pack ε (0:T)) = 1 := by change ε*ε = 1; exact (sq ε).symm.trans hε
    change ⟪coeff g,ε⟫ + ⟪theta g,(0:T)⟫ = _ at eq
    rw [ee,show theta (pack ε (0:T)) = 0 from rfl] at eq
    simp only [inner_zero_right,add_zero,map_zero,smul_zero,mul_one,real_inner_smul_right] at eq
    rw [real_inner_comm (loc u x) b] at eq
    change ε * coeff g = _ at eq
    rw [map_neg]
    change -(ε * coeff g) = s^2*j.g-s*⟪loc u x,b⟫
    linarith only [eq]
  · apply ext_inner_right ℝ
    intro v
    have eq := e (pack 0 v)
    change ⟪coeff g,(0:ℝ)⟫ + ⟪theta g,v⟫ = _ at eq
    have ee : scale ε (pack 0 v) = 0 := by change ε*0 = 0; ring
    rw [ee,show theta (pack 0 v) = v from rfl] at eq
    simp only [inner_zero_right,zero_add,neg_zero,zero_mul,mul_zero,zero_smul,
      real_inner_smul_right] at eq
    rw [map_neg,inner_neg_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,eq]
    ring

end Divergence.ReferenceField
