import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness

/-! Infinite affine dimension of a function family supplies finite samples
of any prescribed size with full affine span. -/

open Set Matrix Module
noncomputable section
namespace Divergence.ReferenceEvaluation
variable {X T : Type*} {n : ℕ}

private theorem row_span (v : Fin n → X → ℝ) (hi : LinearIndependent ℝ v) :
    Submodule.span ℝ (range fun x i => v i x) = ⊤ := by
  by_contra h
  obtain ⟨l,hn,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr h) (by infer_instance)
  let b := Pi.basisFun ℝ (Fin n)
  have e (w : Fin n → ℝ) : l w = ∑ i, l (b i) * w i := by
    have hh := congrArg l (b.sum_repr w)
    rw [map_sum] at hh
    simpa only [map_smul,smul_eq_mul,b,Pi.basisFun_repr,mul_comm] using hh.symm
  have hl : ∀ i, l (b i) = 0 := by
    refine Fintype.linearIndependent_iff.mp hi (fun i => l (b i)) ?_
    funext x
    have hh : l (fun i => v i x) ∈ (⊥ : Submodule ℝ ℝ) := by
      rw [← hzero]
      exact ⟨_,Submodule.subset_span ⟨x,rfl⟩,rfl⟩
    rw [Submodule.mem_bot,e] at hh
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hh
  apply hn
  apply LinearMap.ext
  intro w
  rw [e]
  simp [hl]

/-- In particular, N independent feature functions have an invertible
evaluation matrix at some N inputs. -/
theorem evaluation (v : Fin n → X → ℝ) (hi : LinearIndependent ℝ v) :
    ∃ x : Fin n → X, (Matrix.of (fun i j => v j (x i))).det ≠ 0 := by
  let u := fun x i => v i x
  obtain ⟨I,a,_,ha,li⟩ := exists_linearIndependent' ℝ u
  have : Finite I := li.finite
  let := Fintype.ofFinite I
  rw [show Submodule.span ℝ (range u) = ⊤ from row_span v hi] at ha
  have eq := finrank_eq_card_basis (Basis.mk li ha.ge)
  rw [finrank_pi] at eq
  let e := Fintype.equivOfCardEq eq
  refine ⟨a ∘ e,?_⟩
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← linearIndependent_rows_iff_isUnit]
  exact li.comp e e.injective

/-- Infinite-dimensional span, expressed directly using Module.Finite. -/
theorem witness (g : T → X → ℝ) (b : T)
    (hinf : ¬ Module.Finite ℝ (Submodule.span ℝ (range fun t => g t - g b))) (N : ℕ) :
    ∃ (v : Fin N → T) (x : Fin N → X),
      (Matrix.of fun i j => g (v j) (x i) - g b (x i)).det ≠ 0 := by
  let u := fun t => g t - g b
  obtain ⟨I,a,_,ha,li⟩ := exists_linearIndependent' ℝ u
  have : Infinite I := by
    refine ⟨fun h => hinf ?_⟩
    change Module.Finite ℝ (Submodule.span ℝ (range u))
    rw [← ha]
    exact Module.Finite.span_of_finite ℝ (finite_range _)
  let e := (Fin.valEmbedding (n := N)).trans (Infinite.natEmbedding I)
  exact ⟨a ∘ e,evaluation _ (li.comp e e.injective)⟩

end Divergence.ReferenceEvaluation
