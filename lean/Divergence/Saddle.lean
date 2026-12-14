import Divergence.GlobalODE
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Filter Set MeasureTheory Topology
open scoped RealInnerProductSpace Pointwise NNReal
noncomputable section
namespace Divergence.Saddle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {L : E → ℝ}

/-- A shifted negative Hessian. Strict positivity in just one direction
suffices. The shift avoids the finite spectrum, even at a degenerate saddle. -/
structure Cone (L : E → ℝ) (p : E) where
  B : E →L[ℝ] E
  δ : ℝ
  pos : 0 < δ
  sym : ∀ u v, ⟪B u,v⟫ = ⟪B v,u⟫
  shift : ∀ u, B u = -(fderiv ℝ (gradient L) p u) - δ • u
  direction : ∃ v, 0 < ⟪B v,v⟫
  r : ℝ
  rad : 0 < r
  error : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
    8 * ‖gradient L y - gradient L x - δ • (x-y) - B (x-y)‖ ≤ ‖B (x-y)‖

theorem gradC (h : ContDiff ℝ 2 L) : ContDiff ℝ 1 (gradient L) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (h.fderiv_right (by decide))

theorem cone_exists (h : ContDiff ℝ 2 L) (p : E)
    (neg : ∃ v, ⟪fderiv ℝ (gradient L) p v,v⟫ < (0:ℝ)) : Nonempty (Cone L p) := by
  let H := fderiv ℝ (gradient L) p
  have hsym (v w : E) : ⟪H v,w⟫ = ⟪H w,v⟫ := by
    let T := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have eq : H = T.comp (fderiv ℝ (fderiv ℝ L) p) :=
      (T.hasFDerivAt.comp p (((h.fderiv_right (by decide : 1 + 1 ≤ (2 : WithTop ℕ∞))).differentiable
        (by decide)) p).hasFDerivAt).fderiv
    rw [eq]
    simp only [ContinuousLinearMap.comp_apply,T,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, InnerProductSpace.toDual_symm_apply]
    exact (h.contDiffAt.isSymmSndFDerivAt (by simp)) v w
  obtain ⟨v,hv⟩ := neg
  change ⟪H v,v⟫ < 0 at hv
  have vn : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨d,⟨hd,hu⟩,hn⟩ := (Set.Ioo_infinite (show 0 < -⟪H v,v⟫ / ‖v‖ ^ 2 from
    div_pos (neg_pos.mpr hv) (pow_pos (norm_pos_iff.mpr vn) _))).exists_notMem_finite
    (Module.End.finite_hasEigenvalue (-H).toLinearMap)
  let B := -H - d • ContinuousLinearMap.id ℝ E
  have sh (u : E) : B u = -(H u) - d • u := rfl
  have inj : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).2
    intro u he
    by_contra hne
    exact hn (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp he),hne⟩)
  let e := (LinearEquiv.ofBijective B.toLinearMap
      ⟨inj,LinearMap.injective_iff_surjective.mp (show Function.Injective B.toLinearMap from inj)⟩).toContinuousLinearEquiv
  let c : ℝ≥0 := ⟨1 / (8 * (‖e.symm.toContinuousLinearMap‖ + 1)),by positivity⟩
  have hc : 0 < c := by
    change (0:ℝ) < 1 / (8 * (‖e.symm.toContinuousLinearMap‖ + 1))
    positivity
  obtain ⟨s,hs,ha⟩ := ((gradC h).contDiffAt (x := p)).hasStrictFDerivAt
    (by decide) |>.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨⟨B,d,hd,?_,sh,⟨v,?_⟩,r,hr,?_⟩⟩
  · intro a b
    simp only [sh,inner_sub_left,inner_neg_left,real_inner_smul_left]
    rw [hsym a b,real_inner_comm a b]
  · rw [sh,inner_sub_left,inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact sub_pos.mpr ((lt_div_iff₀ (pow_pos (norm_pos_iff.mpr vn) _)).mp hu)
  · intro x hx y hy
    rw [sh,show gradient L y - gradient L x - d • (x-y) - (-(H (x-y)) - d • (x-y)) =
       -(gradient L x - gradient L y - H (x-y)) by abel, norm_neg]
    have hh := ha x (sub hx) y (sub hy)
    have hD : ‖x-y‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖B (x-y)‖ := by
      have he : e (x-y) = B (x-y) := rfl
      rw [← he]
      simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using e.symm.toContinuousLinearMap.le_opNorm (e (x-y))
    have hc' : (c:ℝ) = 1 / (8 * (‖e.symm.toContinuousLinearMap‖ + 1)) := rfl
    calc
      _ ≤ 8 * ((c:ℝ) * ‖x-y‖) := by gcongr
      _ ≤ ‖B (x-y)‖ := by
        rw [hc',← mul_assoc,← mul_div_assoc, mul_one,div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [hD,norm_nonneg (B (x-y))]

variable {p : E}
namespace Cone
def Q (C : Cone L p) (x : E) := ⟪C.B x,x⟫

theorem bounds (C : Cone L p) {x y : E} (hx : x ∈ Metric.ball p C.r)
    (hy : y ∈ Metric.ball p C.r) :
    let d := x - y
    let w := gradient L y - gradient L x - C.δ • d
    3 * ‖w‖ ^ 2 ≤ 5 * ⟪C.B d,w⟫ ∧ 0 ≤ ⟪C.B d,w⟫ := by
  intro d w
  have h : 8 * ‖w - C.B d‖ ≤ ‖C.B d‖ := C.error x hx y hy
  have hw : ‖w‖ ≤ ‖w - C.B d‖ + ‖C.B d‖ := norm_le_norm_sub_add _ _
  have hz : ⟪C.B d,w⟫ ≥ ‖C.B d‖ ^ 2 - ‖C.B d‖ * ‖w-C.B d‖ := by
    have h1 := real_inner_le_norm (C.B d) (C.B d - w)
    rw [inner_sub_right, real_inner_self_eq_norm_sq,norm_sub_rev (C.B d)] at h1
    linarith
  have h₁ : 7 * ‖C.B d‖ ^ 2 ≤ 8 * ⟪C.B d,w⟫ := by
    nlinarith only [hz,mul_le_mul_of_nonneg_left h (norm_nonneg (C.B d))]
  have h₂ : (8 * ‖w‖)^2 ≤ (9 * ‖C.B d‖)^2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  constructor <;> nlinarith only [h₁,h₂,sq_nonneg ‖C.B d‖]
end Cone
end Divergence.Saddle
