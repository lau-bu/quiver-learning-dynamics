import Divergence.ReferenceNetwork
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! From the augmented rank test to the nonvanishing Hessian of a
normal graph. The calculation uses derivatives of the sampled map itself,
with zero variation of the inputs. -/

open Filter Topology Set MeasureTheory
noncomputable section
namespace Divergence.ReferenceCurvature
open ReferenceRank ReferenceFamily ReferenceAnalytic
variable {X T P Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {N r : ℕ}
  {S : Set X} {H : X × T → V N} {x : X} {t : T}

/-- At a maximal-rank point the independent columns span every first
derivative, so a second derivative increasing their rank is nontangent. -/
theorem outside (h : MaxRank S H r) (hx : x ∈ S)
    (cur : Curved (first H x t) (second H x t) r) :
    ∃ v w, second H x t v w ∉ range (first H x t) := by
  obtain ⟨d,v,w,hi,hb⟩ := cur
  refine ⟨v,w,?_⟩
  rintro ⟨q,hq⟩
  have he : first H x t ∘ (Fin.cons q d : Fin (r+1) → T) =
      (Fin.cons (second H x t v w) (first H x t ∘ d) : Fin (r+1) → V N) := by
    ext i
    cases i using Fin.cases with
    | zero => exact congrFun hq _
    | succ i => rfl
  have hl := h.2 x hx t (r+1) (Fin.cons q d) (he.symm ▸ hi.finCons hb)
  exact Nat.not_succ_le_self _ hl

set_option maxHeartbeats 600000 in
theorem nonzero (hr : MaxRank S H r) (hx : x ∈ S)
    (cur : Curved (first H x t) (second H x t) r)
    (ha : AnalyticAt ℝ H (x,t))
    (n : V N →L[ℝ] Y) (ker : ∀ v, n v = 0 → v ∈ range (first H x t))
    (u : T → P) (hu : ContDiffAt ℝ 2 u t) (h0 : u t = 0)
    (Q : P → Y) (hq : ContDiffAt ℝ 2 Q 0) (hq1 : fderiv ℝ Q 0 = 0)
    (hg : (fun a => n (H (x,a) - H (x,t))) =ᶠ[𝓝 t] Q ∘ u) :
    fderiv ℝ (fderiv ℝ Q) 0 ≠ 0 := by
  intro hz
  obtain ⟨v,w,hv⟩ := outside hr hx cur
  apply hv
  apply ker
  let lift := fun a : T => (x,a)
  let B := ContinuousLinearMap.inr ℝ X T
  have hl (a : T) : HasFDerivAt lift B a := by
    exact (hasFDerivAt_const (𝕜 := ℝ) x a).prodMk (hasFDerivAt_id _)
  have hu0 := hu.differentiableAt (by decide)
  have d0 : HasFDerivAt (𝕜 := ℝ) (fderiv ℝ Q) 0 (u t) := by
    rw [h0]
    exact hz ▸ ((hq.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have right := (d0.comp t hu0.hasFDerivAt).clm_apply
    (((ContinuousLinearMap.apply ℝ P w).hasFDerivAt).comp t
      ((hu.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt)
  have left := n.hasFDerivAt.comp t
    ((ContinuousLinearMap.apply ℝ (V N) ((0:X),w)).hasFDerivAt.comp t
      ((ha.fderiv.differentiableAt.hasFDerivAt).comp t (hl t)))
  have he : (fun a => n (first H x a w)) =ᶠ[𝓝 t]
      (fun a => fderiv ℝ Q (u a) (fderiv ℝ u a w)) := by
    have hq0 := hu.continuousAt.tendsto
    rw [h0] at hq0
    filter_upwards [hg.eventuallyEq_nhds,(hl t).continuousAt.eventually ha.eventually_analyticAt,
      hu.eventually (by decide),hq0.eventually (hq.eventually (by decide))] with a he ah au aq
    have dl := n.hasFDerivAt.comp a
      ((ah.differentiableAt.hasFDerivAt.comp a (hl a)).sub_const (H (x,t)))
    have dr := (aq.differentiableAt (by decide)).hasFDerivAt.comp a
      (au.differentiableAt (by decide)).hasFDerivAt
    exact DFunLike.congr_fun (dl.unique (dr.congr_of_eventuallyEq he)) w
  have eq := DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq he)) v
  simpa [second,lift,B,h0,hq1] using eq

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-- For a maximal-rank chart whose normal map n annihilates precisely
the tangent space, the sampled curvature test supplies the nonzero
coefficient for generic regression targets. -/
theorem targets {ρ : Measure (V N)} (law : ZeroLaw ρ univ)
    (hr : MaxRank S H r) (hx : x ∈ S)
    (cur : Curved (first H x t) (second H x t) r)
    (ha : AnalyticAt ℝ H (x,t))
    (z : V N →L[ℝ] P) (n : V N →L[ℝ] D)
    (ker : ∀ v, n v = 0 → v ∈ range (first H x t))
    (split : ∀ p q, ∃ y, z y = p ∧ n y = q)
    (u : T → P) (hu : ContDiffAt ℝ 2 u t) (h0 : u t = 0)
    (Q : P → D) (hq : ContDiffAt ℝ 2 Q 0) (hq1 : fderiv ℝ Q 0 = 0)
    (hg : (fun a => n (H (x,a) - H (x,t))) =ᶠ[𝓝 t] Q ∘ u) :
    Generic ρ univ (fun y => curvature z n (fderiv ℝ (fderiv ℝ Q) 0) y ≠ 0) :=
  ReferenceAnalytic.targets law z n _ split (hq.isSymmSndFDerivAt (by simp))
    (nonzero hr hx cur ha n ker u hu h0 Q hq hq1 hg)

end Divergence.ReferenceCurvature
