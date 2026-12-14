import Divergence.BoolQLoss

/-! Euclidean metric on the original three weights. -/
open Set Filter Topology
noncomputable section
namespace Divergence.BoolQEuclidean
open BoolQ BoolQGradient
abbrev E := EuclideanSpace ℝ (Fin 3)

def loss (q : Profile) (C : ℝ) (x : E) := BoolQLoss.loss q C (x 0) (x 1) (x 2)

variable {q : Profile} {C : ℝ} {θ : ℝ → E}

theorem coordinates (smooth : ContDiff ℝ 2 (loss q C))
    (flow : ∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (loss q C) (θ t)) t) :
    ∀ t ≥ (0:ℝ),
      HasDerivAt (fun t => θ t 0) (-deriv (fun u => BoolQLoss.loss q C u (θ t 1) (θ t 2)) (θ t 0)) t ∧
      HasDerivAt (fun t => θ t 1) (-deriv (fun u => BoolQLoss.loss q C (θ t 0) u (θ t 2)) (θ t 1)) t ∧
      HasDerivAt (fun t => θ t 2) (-deriv (fun u => BoolQLoss.loss q C (θ t 0) (θ t 1) u) (θ t 2)) t := by
  intro t ht
  let x := θ t
  have step (i : Fin 3) :
      HasDerivAt (fun t => θ t i) (-deriv (fun r => loss q C
        (x + (r-x i) • EuclideanSpace.single i (1:ℝ))) (x i)) t := by
    let e : E := EuclideanSpace.single i 1
    let z := fun r => x + (r-x i) • e
    have h : HasDerivAt z e (x i) := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (x i)).sub_const (x i)).smul_const e).const_add x
    have eq := (((smooth.differentiable (by decide) _).hasGradientAt.hasFDerivAt).comp_hasDerivAt (x i) h).deriv
    rw [show z (x i) = x by simp [z],InnerProductSpace.toDual_apply_apply] at eq
    simp only [e,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul] at eq
    change HasDerivAt _ (-deriv (loss q C ∘ z) (x i)) _
    rw [eq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (flow t ht)
  refine ⟨?_,?_,?_⟩
  · simpa [loss,EuclideanSpace.single,PiLp.single_apply,x] using step 0
  · simpa [loss,EuclideanSpace.single,PiLp.single_apply,x] using step 1
  · simpa [loss,EuclideanSpace.single,PiLp.single_apply,x] using step 2

theorem growth (smooth : ContDiff ℝ 2 (loss q C))
    (bounded : BddBelow (range (loss q C)))
    (flow : ∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (loss q C) (θ t)) t) :
    Tendsto (fun t => ((θ t 0)^2 + (θ t 1)^2 + (θ t 2)^2)/t) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := bounded
  have h := Prediction.norm_sq_sublinear (fun x =>
    (smooth.differentiable (by decide) x).hasGradientAt) flow (fun t _ => hb (mem_range_self (θ t)))
  simpa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,← add_assoc] using h

end Divergence.BoolQEuclidean
