import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform bounds for the tangent derivatives near a reference model.
Surjectivity makes the adjoint injective. Compactness first gives a gap
on the unit sphere, then makes the neighborhood uniform in the direction. -/
open Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceCoercive

private theorem uniform {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} (hc : IsCompact S) {b : X} (P : X → Y → Prop)
    (hp : ∀ y ∈ S, ∀ᶠ p in 𝓝 (b,y), P p.1 p.2) :
    ∀ᶠ x in 𝓝 b, ∀ y ∈ S, P x y := by
  let W := {p : X × Y | P p.1 p.2}
  have h : ({b} : Set X) ×ˢ S ⊆ interior W := by
    rintro ⟨x,y⟩ ⟨rfl : x = b,hy⟩
    exact mem_interior_iff_mem_nhds.mpr (hp y hy)
  obtain ⟨u,v,hu,_,hx,hy,hw⟩ := generalized_tube_lemma isCompact_singleton hc isOpen_interior h
  filter_upwards [hu.mem_nhds (hx (mem_singleton b))] with x hxu
  intro y hys
  change (x,y) ∈ W
  exact interior_subset (hw (show (x,y) ∈ u ×ˢ v from ⟨hxu,hy hys⟩))

variable {T P : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

private theorem gap (B : T →L[ℝ] P) (hs : Function.Surjective B)
    (hc : IsCompact (Metric.sphere (0:P) 1)) :
    ∃ d > (0 : ℝ), ∀ q ∈ Metric.sphere (0:P) 1, d ≤ ‖B.adjoint q‖ ^ 2 := by
  by_cases h : (Metric.sphere (0:P) 1).Nonempty
  · obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn h (B.adjoint.continuous.norm.pow 2).continuousOn
    have hn : B.adjoint u ≠ 0 := by
      intro hz
      obtain ⟨v,hv⟩ := hs u
      have he := B.adjoint_inner_left v u
      rw [hv,hz,inner_zero_left,real_inner_self_eq_norm_sq] at he
      rw [Metric.mem_sphere,dist_zero_right] at hu
      norm_num [hu] at he
    exact ⟨_,sq_pos_of_pos (norm_pos_iff.mpr hn),fun _ hq => hmin hq⟩
  · exact ⟨1,one_pos,fun q hq => (h ⟨q,hq⟩).elim⟩

private theorem rescale (B : T →L[ℝ] P) (C : P →L[ℝ] P) {c K : ℝ}
    (h : ∀ q ∈ Metric.sphere (0:P) 1,
      ‖B.adjoint q‖ ≤ K ∧ 1 ≤ K * ‖B.adjoint q‖ ^ 2 ∧ 2*c ≤ ⟪q,C (B (B.adjoint q))⟫)
    (q : P) : ‖B.adjoint q‖ ≤ K*‖q‖ ∧ ‖q‖^2 ≤ K*‖B.adjoint q‖^2 ∧
      2*c*‖q‖^2 ≤ ⟪q,C (B (B.adjoint q))⟫ := by
  by_cases h0 : q = 0
  · simp [h0]
  let r := ‖q‖
  let u := r⁻¹ • q
  have hr : 0 < r := norm_pos_iff.mpr h0
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,r,inv_mul_cancel₀ hr.ne']
  obtain ⟨h1,h2,h3⟩ := h u (by rw [Metric.mem_sphere,dist_zero_right,hu])
  have he : q = r • u := (smul_inv_smul₀ hr.ne' q).symm
  rw [he]
  simp only [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one,
    real_inner_smul_left,real_inner_smul_right]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h1 hr.le]
  · linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]
  · linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg r)]

variable [FiniteDimensional ℝ P]

/-- A common coercivity constant and norm bounds for every q. -/
theorem coercive {J : T → T →L[ℝ] P} {A : ℝ × P → P →L[ℝ] P} {t₀ : T} {z₀ : P}
    (hj : ContinuousAt J t₀) (hs : Function.Surjective (J t₀))
    (ha : ContinuousAt A (0,z₀)) (he : A (0,z₀) = ContinuousLinearMap.id ℝ P) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ᶠ b in 𝓝 (t₀, ((0:ℝ),z₀)), ∀ q : P,
      ‖(J b.1).adjoint q‖ ≤ K*‖q‖ ∧ ‖q‖^2 ≤ K*‖(J b.1).adjoint q‖^2 ∧
      2*c*‖q‖^2 ≤ ⟪q,A b.2 (J b.1 ((J b.1).adjoint q))⟫ := by
  let b₀ := (t₀, ((0:ℝ),z₀))
  have : ProperSpace P := FiniteDimensional.proper_real P
  have hc := isCompact_sphere (0:P) 1
  obtain ⟨d,hd,hgap⟩ := gap _ hs hc
  let K := max 1 (max (‖(J t₀).adjoint‖ + 1) (2/d))
  have hk : 1 ≤ K := le_max_left _ _
  have hk1 : ‖(J t₀).adjoint‖ + 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk2 : 2/d ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨d/4,by linarith,K,hk,?_⟩
  let R := fun (b : T × ℝ × P) (q : P) =>
    ‖(J b.1).adjoint q‖ ≤ K ∧ 1 ≤ K*‖(J b.1).adjoint q‖^2 ∧
      2*(d/4) ≤ ⟪q,A b.2 (J b.1 ((J b.1).adjoint q))⟫
  suffices h : ∀ᶠ b in 𝓝 b₀, ∀ q ∈ Metric.sphere (0:P) 1, R b q from
    h.mono (fun b hb => rescale (J b.1) (A b.2) hb)
  apply uniform hc R
  intro q hq
  have h1 := (J t₀).adjoint.le_opNorm q
  have h2 := hgap q hq
  rw [Metric.mem_sphere,dist_zero_right] at hq
  rw [hq,mul_one] at h1
  have hj' : ContinuousAt (fun p : (T × ℝ × P) × P => J p.1.1) (b₀,q) :=
    hj.comp (continuousAt_fst.comp continuousAt_fst)
  have ha' : ContinuousAt (fun p : (T × ℝ × P) × P => A p.1.2) (b₀,q) :=
    ha.comp (f := fun p : (T × ℝ × P) × P => p.1.2)
      (continuousAt_snd.comp continuousAt_fst)
  have hu := (ContinuousLinearMap.adjoint.continuous.continuousAt.comp hj').clm_apply continuousAt_snd
  have hv := continuousAt_snd.inner (𝕜 := ℝ) (ha'.clm_apply (hj'.clm_apply hu))
  have h3 : d/2 < ⟪q,A b₀.2 (J b₀.1 ((J b₀.1).adjoint q))⟫ := by
    dsimp [b₀]
    rw [he,ContinuousLinearMap.id_apply,← ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
    linarith
  filter_upwards [hu.norm.eventually (gt_mem_nhds (show ‖(J t₀).adjoint q‖ < K by linarith)),
    (hu.norm.pow 2).eventually (lt_mem_nhds (show d/2 < ‖(J t₀).adjoint q‖^2 by linarith)),
    hv.eventually (lt_mem_nhds h3)] with p hp hl ht
  refine ⟨hp.le,?_,(show 2*(d/4) ≤ d/2 by linarith).trans ht.le⟩
  have hK : 2 ≤ K*d := (div_le_iff₀ hd).mp hk2
  exact (show 1 ≤ K*(d/2) by linarith).trans (mul_le_mul_of_nonneg_left hl.le (by linarith))

end Divergence.ReferenceCoercive
