module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Divergence.Disk

/-!
# Continuity of the intrinsic norm in measurable orthonormal frames
-/

@[expose] public section
open Set MeasureTheory Bundle Manifold Filter
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Divergence.GradientNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type*} [TopologicalSpace K] {I : ModelWithCorners ℝ E K}
  {M : Type*} [MetricSpace M] [ChartedSpace K M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)]

local notation "𝓡" => 𝓘(ℝ, ℝ)



variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {F : M → ℝ}

open scoped RealInnerProductSpace

omit [RiemannianBundle (fun (x : M) => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace I x)] in
/-- The differential, viewed as a real-valued map on the entire tangent bundle. -/
theorem total_derivative (hF : ContMDiff I 𝓡 2 F) :
    Continuous (fun q : TangentBundle I M => (mfderiv I 𝓡 F q.1 q.2 : ℝ)) :=
  ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓡 (n := 1)).continuous.comp
    (hF.continuous_tangentMap one_le_two))

/-- The differential of a smooth function attains its norm on a
compact fiber. Upper semicontinuity follows by projecting closed
subsets of the compact disk bundle. Extending one tangent vector
in a local trivialization proves lower semicontinuity. No continuity
assumption on the orthonormal frame is used. -/
theorem continuous [FiniteDimensional ℝ E] [CompactSpace M]
    (hF : ContMDiff I 𝓡 2 F)
    (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D)
    (p : M → D)
    (hp : ∀ (x : M) (v : TangentSpace I x), mfderiv I 𝓡 F x v = ⟪p x,frame x v⟫) :
    Continuous (fun x => ‖p x‖) := by
  let Q (z : TangentBundle I M) : ℝ := mfderiv I 𝓡 F z.1 z.2
  have hQ : Continuous Q := total_derivative hF
  have bound (x : M) (v : TangentSpace I x) : Q ⟨x,v⟩ ≤ ‖p x‖ * ‖v‖ := by
    rw [show Q ⟨x,v⟩ = ⟪p x,frame x v⟫ from hp x v]
    have hb := norm_inner_le_norm (𝕜 := ℝ) (p x) (frame x v)
    rw [Real.norm_eq_abs, (frame x).norm_map] at hb
    exact (le_abs_self _).trans hb
  have att (x : M) : ∃ v : TangentSpace I x, ‖v‖ ≤ 1 ∧ Q ⟨x,v⟩ = ‖p x‖ := by
    by_cases hx : p x = 0
    · refine ⟨0, by simp, ?_⟩
      change (mfderiv I 𝓡 F x 0 : ℝ) = _
      rw [hp, hx, inner_zero_left, norm_zero]
    refine ⟨(frame x).symm ((‖p x‖⁻¹ : ℝ) • p x), ?_, ?_⟩
    · rw [(frame x).symm.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    · change (mfderiv I 𝓡 F x _ : ℝ) = _
      rw [hp, LinearIsometryEquiv.apply_symm_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),
        one_mul]
  refine continuous_iff_continuousAt.mpr (fun x => tendsto_order.mpr ⟨?_,?_⟩)
  · intro c hc
    by_cases hc' : c < 0
    · exact Eventually.of_forall fun y => hc'.trans_le (norm_nonneg _)
    obtain ⟨v,hv,hvx⟩ := att x
    let e := trivializationAt E (TangentSpace I) x
    have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    let w : M → TangentBundle I M := fun z => ⟨z, e.symm z (e ⟨x,v⟩).2⟩
    have hw : ContinuousAt w x :=
      (e.continuousOn_symm.continuousAt (prod_mem_nhds (e.open_baseSet.mem_nhds he)
        univ_mem)).comp (f := fun z => (z,(e ⟨x,v⟩).2))
          (continuousAt_id.prodMk continuousAt_const)
    have hwx : w x = ⟨x,v⟩ := by simp only [w,e.symm_apply_apply_mk he]
    have ht : ∀ᶠ y in 𝓝 x, c * ‖(w y).2‖ < Q (w y) := by
      apply (continuousAt_const.mul (Disk.norm_continuous.continuousAt.comp hw)).eventually_lt
        (hQ.continuousAt.comp hw)
      change c * ‖(w x).2‖ < Q (w x)
      rw [hwx,hvx]
      exact (mul_le_of_le_one_right (le_of_not_gt hc') hv).trans_lt hc
    filter_upwards [ht] with y hy
    by_contra! h
    exact hy.not_ge ((bound y (w y).2).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  · intro c hc
    let D₁ := {q : TangentBundle I M | ‖q.2‖ ≤ 1}
    let K := D₁ ∩ {q | c ≤ Q q}
    have hK : IsCompact K := Disk.compact.inter_right (isClosed_le continuous_const hQ)
    have hproj : IsClosed ((fun q : TangentBundle I M => q.1) '' K) :=
      (hK.image (FiberBundle.continuous_proj E (TangentSpace I))).isClosed
    have hx : x ∉ (fun q : TangentBundle I M => q.1) '' K := by
      rintro ⟨⟨z,v⟩, ⟨hv,hc'⟩, rfl⟩
      exact hc.not_ge (le_trans hc' ((bound z v).trans
        (mul_le_of_le_one_right (norm_nonneg _) hv)))
    filter_upwards [hproj.isOpen_compl.mem_nhds hx] with y hy
    by_contra! h
    obtain ⟨v,hv,hvy⟩ := att y
    exact hy ⟨⟨y,v⟩, ⟨hv, h.trans_eq hvy.symm⟩, rfl⟩

end Divergence.GradientNorm
