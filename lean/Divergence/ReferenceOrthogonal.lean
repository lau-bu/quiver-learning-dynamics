import Divergence.ReferenceSection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Construction of orthogonal tangent and normal coordinates from a
maximal independent set of derivative columns. The sampled vector is
given the Euclidean norm through the canonical equivalence. -/

open Set Module
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceOrthogonal
open ReferenceRank ReferenceSection
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {N r : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

def embed (n : ℕ) : V n ≃L[ℝ] E n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

structure Pair (D : T →L[ℝ] V N) (r : ℕ) where
  z : V N →L[ℝ] E r
  n : V N →L[ℝ] E (N-r)
  split : ∀ p q, ∃ y, z y = p ∧ n y = q
  norm : ∀ y, ‖z y‖^2 + ‖n y‖^2 = ∑ i, (y i)^2
  ker : ∀ y, n y = 0 ↔ y ∈ range D
  surj : Function.Surjective (fun v => z (D v))

private theorem image {D : T →L[ℝ] V N} {d : Fin r → T}
    (limit : Limit D r) (h : LinearIndependent ℝ (D ∘ d)) :
    ∃ K : Submodule ℝ (E N), finrank ℝ K = r ∧
      ∀ y, embed N y ∈ K ↔ y ∈ range D := by
  let F := (embed N).toContinuousLinearMap.comp D
  let K := LinearMap.range F.toLinearMap
  have eq : K = Submodule.span ℝ (range (F ∘ d)) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      have hv : D x ∈ Submodule.span ℝ (range (D ∘ d)) := by
        by_contra no
        have e : D ∘ (Fin.cons x d : Fin (r+1) → T) =
            (Fin.cons (D x) (D ∘ d) : Fin (r+1) → V N) := by
          funext i
          cases i using Fin.cases <;> rfl
        exact Nat.not_succ_le_self r (limit _ _ (e.symm ▸ h.finCons no))
      have hh : (embed N).toLinearMap (D x) ∈
          Submodule.map (embed N).toLinearMap (Submodule.span ℝ (range (D ∘ d))) :=
        ⟨_,hv,rfl⟩
      rw [Submodule.map_span,← range_comp] at hh
      exact hh
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨d i,rfl⟩
  have li : LinearIndependent ℝ (F ∘ d) :=
    h.map' (embed N).toLinearMap (LinearMap.ker_eq_bot.mpr (embed N).injective)
  refine ⟨K,?_,?_⟩
  · rw [eq,finrank_span_eq_card li,Fintype.card_fin]
  · intro y
    exact ⟨fun ⟨t,ht⟩ => ⟨t,(embed N).injective ht⟩,fun ⟨t,ht⟩ => ⟨t,congrArg (embed N) ht⟩⟩

/-- In tangent coordinates the sampled derivative is surjective and
its normal component vanishes. -/
theorem pair {D : T →L[ℝ] V N} {d : Fin r → T}
    (limit : Limit D r) (h : LinearIndependent ℝ (D ∘ d)) : Nonempty (Pair D r) := by
  obtain ⟨K,hd,he⟩ := image limit h
  have hn : finrank ℝ Kᗮ = N-r := by
    have hh := K.finrank_add_finrank_orthogonal
    rw [hd,finrank_euclideanSpace_fin] at hh
    omega
  let a := ((stdOrthonormalBasis ℝ K).reindex (finCongr hd)).repr
  let b := ((stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hn)).repr
  let z : V N →L[ℝ] E r := a.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (K.orthogonalProjectionOnto.comp (embed N).toContinuousLinearMap)
  let n : V N →L[ℝ] E (N-r) := b.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Kᗮ.orthogonalProjectionOnto.comp (embed N).toContinuousLinearMap)
  have split (p : E r) (q : E (N-r)) : ∃ y, z y = p ∧ n y = q := by
    let v := a.symm p
    let w := b.symm q
    have hv : Kᗮ.orthogonalProjectionOnto (v : E N) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (by rw [K.orthogonal_orthogonal]; exact v.property)
    have hw : K.orthogonalProjectionOnto (w : E N) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal w.property
    let u := (embed N).symm ((v : E N) + (w : E N))
    refine ⟨u,?_,?_⟩
    · change a (K.orthogonalProjectionOnto (embed N u)) = p
      unfold u
      rw [ContinuousLinearEquiv.apply_symm_apply,map_add,hw,add_zero,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      exact a.apply_symm_apply _
    · change b (Kᗮ.orthogonalProjectionOnto (embed N u)) = q
      unfold u
      rw [ContinuousLinearEquiv.apply_symm_apply,map_add,hv,zero_add,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      exact b.apply_symm_apply _
  have ker (y) : n y = 0 ↔ y ∈ range D := by
    change b (Kᗮ.orthogonalProjectionOnto (embed N y)) = 0 ↔ _
    rw [map_eq_zero_iff _ b.injective,Submodule.orthogonalProjectionOnto_eq_zero_iff,
      K.orthogonal_orthogonal,he]
  refine ⟨⟨z,n,split,?_,ker,?_⟩⟩
  · intro y
    change ‖a (K.orthogonalProjectionOnto (embed N y))‖^2 +
      ‖b (Kᗮ.orthogonalProjectionOnto (embed N y))‖^2 = _
    rw [a.norm_map,b.norm_map,← Submodule.norm_sq_eq_add_norm_sq_projection,
      EuclideanSpace.real_norm_sq_eq]
    rfl
  · intro p
    obtain ⟨y,hp,hq⟩ := split p 0
    obtain ⟨v,hv⟩ := (ker y).mp hq
    exact ⟨v,(congrArg z hv).trans hp⟩

end Divergence.ReferenceOrthogonal
