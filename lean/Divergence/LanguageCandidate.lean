import Divergence.LanguageBall

/-! Transfer the certified minimum from preconditioned coordinates v
to the physical angles y = y₀ + T v. A lower Hessian bound for the
pullback already implies that the square map T is invertible. -/
open Set Metric
noncomputable section
namespace Divergence.LanguageCandidate
open LanguageBall

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {V : Y → ℝ} (y₀ : Y) (T : E →L[ℝ] Y)

/-- The loss in preconditioned coordinates. -/
def W (V : Y → ℝ) (v : E) := V (y₀ + T v)

theorem smooth (hV : ContDiff ℝ 2 V) : ContDiff ℝ 2 (W y₀ T V) :=
  hV.comp (contDiff_const.add T.contDiff)

theorem differential (hV : ContDiff ℝ 2 V) (x : E) :
    fderiv ℝ (W y₀ T V) x = (fderiv ℝ V (y₀ + T x)).comp T :=
  ((hV.differentiable (by decide) _).hasFDerivAt.comp x
    (T.hasFDerivAt.const_add y₀)).fderiv

theorem hessian (hV : ContDiff ℝ 2 V) (x v : E) :
    fderiv ℝ (fderiv ℝ (W y₀ T V)) x v v =
    fderiv ℝ (fderiv ℝ V) (y₀ + T x) (T v) (T v) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by decide)
  have d := ((h1.differentiable (by decide) _).hasFDerivAt.comp x
    (T.hasFDerivAt.const_add y₀)).clm_comp (hasFDerivAt_const T x (𝕜 := ℝ))
  have e := funext (differential y₀ T hV)
  rw [e]
  change fderiv ℝ (fun z => ((fderiv ℝ V) ∘ (fun t => y₀ + T t)) z |>.comp T) x v v = _
  rw [d.fderiv]
  simp

/-- Positivity in the v directions precludes a kernel. -/
theorem injective (hV : ContDiff ℝ 2 V) {x : E}
    (pos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (W y₀ T V)) x v v) :
    Function.Injective T := by
  intro u v eq
  by_contra hne
  have h := pos (u-v) (sub_ne_zero.mpr hne)
  rw [hessian y₀ T hV,map_sub,eq,sub_self,map_zero] at h
  exact (lt_irrefl (0:ℝ)) h

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
  {r m : ℝ}

/-- A critical point and positive-definite Hessian for V are obtained
from the bounds on W. The preconditioner need only be square. -/
theorem certify (hV : ContDiff ℝ 2 V)
    (dim : Module.finrank ℝ E = Module.finrank ℝ Y)
    (hr : 0 < r) (hm : 0 < m) (H : Curvature (W y₀ T V) r m)
    (small : ‖fderiv ℝ (W y₀ T V) 0‖ < m*r/4) :
    Function.Bijective T ∧ ∃ x ∈ ball (0 : E) r, fderiv ℝ V (y₀ + T x) = 0 ∧
      ∀ v : Y, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) (y₀ + T x) v v := by
  obtain ⟨x,hx,_,critical⟩ := minimum (smooth y₀ T hV) H hr small
  have pos (v : E) (hn : v ≠ 0) : 0 < fderiv ℝ (fderiv ℝ (W y₀ T V)) x v v :=
    lt_of_lt_of_le (mul_pos hm (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)))
      (H x (ball_subset_closedBall hx) v)
  have inj := injective y₀ T hV pos
  have surj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := T.toLinearMap) dim).mp inj
  refine ⟨⟨inj,surj⟩,x,hx,?_,?_⟩
  · rw [differential y₀ T hV] at critical
    ext v
    obtain ⟨u,rfl⟩ := surj v
    exact congrArg (fun A : E →L[ℝ] ℝ => A u) critical
  · intro v hn
    obtain ⟨u,rfl⟩ := surj v
    rw [← hessian y₀ T hV]
    exact pos u (fun hu => hn (hu ▸ map_zero T))

end Divergence.LanguageCandidate
