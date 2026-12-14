import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Divergence.Flow

/-! Generic separation of the nearest product from the scalar target's
orthogonal complement. Distances are Frobenius distances for the application.
The product measure uses matrix coordinates first and scalar targets second. -/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.OutputsGeneric
variable {M H W : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Differentiability of distance forces uniqueness of a nearest point. -/
theorem nearest_unique {K : Set M} {Y Z Q : M}
    (hd : DifferentiableAt ℝ (fun y => infDist y K) Y)
    (hz : Z ∈ K) (he : infDist Y K = dist Y Z)
    (hq : Q ∈ K) (hf : infDist Y K = dist Y Q) : Z = Q := by
  let f := fun y => infDist y K ^ 2
  have df : DifferentiableAt ℝ f Y := hd.pow 2
  have eq (X : M) (hm : X ∈ K) (hl : infDist Y K = dist Y X) :
      (2 : ℝ) * ⟪Y-X,Z-Q⟫ = fderiv ℝ f Y (Z-Q) := by
    have hmin : IsLocalMin (fun y => ‖y-X‖^2 - f y) Y := by
      apply Eventually.of_forall
      intro y
      change ‖Y-X‖^2 - f Y ≤ ‖y-X‖^2 - f y
      simp only [f,hl,← dist_eq_norm,sub_self]
      exact sub_nonneg.mpr (pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hm) 2)
    have h := hmin.hasFDerivAt_eq_zero
      (((hasFDerivAt_id (𝕜 := ℝ) Y).sub_const X).norm_sq.sub df.hasFDerivAt)
    have e := DFunLike.congr_fun h (Z-Q)
    simpa [sub_eq_zero,innerSL_apply_apply,two_smul,two_mul,inner_sub_left] using e
  have h := (eq Z hz he).trans (eq Q hq hf).symm
  rw [inner_sub_left,inner_sub_left] at h
  have hh : ⟪Z-Q,Z-Q⟫ = 0 := by rw [inner_sub_left]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

/-- A fixed direction v witnesses strict separation for every almost
optimal product. This condition need not require uniqueness. -/
def Good (K : Set M) (A : H →L[ℝ] W →L[ℝ] M) (Y : M) (y : H) :=
  ∃ v : W, ∃ b > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ P ∈ K,
    dist Y P ≤ infDist Y K + δ → b < |⟪P, A y v⟫|

set_option maxHeartbeats 520000 in
private theorem near [ProperSpace M] {K : Set M} (hc : IsClosed K)
    (A : H →L[ℝ] W →L[ℝ] M) {Z Y : M} {y : H} {v : W}
    (uniq : ∀ P ∈ K, infDist Y K = dist Y P → Z = P)
    (hn : ⟪Z,A y v⟫ ≠ 0) :
    (Y,y) ∈ interior {p : M × H | Good K A p.1 p.2} := by
  let b := |⟪Z,A y v⟫| / 2
  have hb : 0 < b := half_pos (abs_pos.mpr hn)
  let S := K ∩ closedBall Y (infDist Y K + 3)
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_left hc
  let U : Set (((M × H) × ℝ) × M) :=
    {p | infDist p.1.1.1 K + p.1.2 < dist p.1.1.1 p.2 ∨
      b < |⟪p.2,A p.1.1.2 v⟫|}
  have op : IsOpen U := by
    refine IsOpen.union (s₁ := {p : ((M × H) × ℝ) × M | infDist p.1.1.1 K + p.1.2 < dist p.1.1.1 p.2}) (s₂ := {p : ((M × H) × ℝ) × M | b < |⟪p.2,A p.1.1.2 v⟫|}) ?_ ?_
    · exact isOpen_lt (((continuous_infDist_pt K).comp
        continuous_fst.fst.fst).add continuous_fst.snd)
        (continuous_fst.fst.fst.dist continuous_snd)
    · have hh : Continuous (fun p : ((M × H) × ℝ) × M => |⟪p.2,A p.1.1.2 v⟫|) := by fun_prop
      exact isOpen_lt (continuous_const (y := b)) hh
  have hh : {((Y,y),(0:ℝ))} ×ˢ S ⊆ U := by
    rintro ⟨p,P⟩ ⟨hp,hP⟩
    change p = ((Y,y),(0:ℝ)) at hp
    subst p
    change infDist Y K + 0 < dist Y P ∨ b < |⟪P,A y v⟫|
    rcases (infDist_le_dist_of_mem (x := Y) hP.1).eq_or_lt with he|he
    · rw [← uniq P hP.1 he]
      exact Or.inr (half_lt_self (abs_pos.mpr hn))
    · exact Or.inl (by simpa using he)
  obtain ⟨s,t,os,_,hs',ht,hst⟩ := generalized_tube_lemma (isCompact_singleton (x := ((Y,y),(0:ℝ)))) hs op hh
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp os ((Y,y),(0:ℝ)) (hs' (mem_singleton _))
  let δ := min (r/2) (1/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hdr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hd1 : δ ≤ 1/2 := min_le_right _ _
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [ball_mem_nhds (Y,y) hδ] with p hp
  have hdist : dist p (Y,y) < δ := hp
  have h1 : dist p.1 Y < 1 := by
    rw [Prod.dist_eq] at hdist
    exact ((max_lt_iff.mp hdist).1).trans (by linarith)
  have hpi : (p,δ) ∈ s := by
    apply hball
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos hδ]
    exact ⟨hdist.trans hdr,hdr⟩
  refine ⟨v,b,hb,δ,hδ,?_⟩
  intro P hP hnear
  have hle := (lipschitz_infDist_pt K).dist_le_mul p.1 Y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hle
  have hballP : P ∈ closedBall Y (infDist Y K + 3) := by
    rw [mem_closedBall,dist_comm]
    have ht' := dist_triangle Y p.1 P
    rw [dist_comm Y p.1] at ht'
    linarith only [(abs_le.mp hle).2, ht', hnear, h1, hd1]
  exact (show infDist p.1 K + δ < dist p.1 P ∨ b < |⟪P,A p.2 v⟫| from
    @hst ((p,δ),P) ⟨hpi,@ht P ⟨hP,hballP⟩⟩).resolve_left (not_lt.mpr hnear)


private theorem linear_ne {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] (μ : Measure U)
    [μ.IsAddHaarMeasure] (f : U →L[ℝ] ℝ) (u : U) (hu : f u ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  have h : LinearMap.ker f.toLinearMap ≠ ⊤ := by
    intro eq
    apply hu
    change u ∈ LinearMap.ker f.toLinearMap
    rw [eq]
    exact Submodule.mem_top
  rw [ae_iff]
  simp only [not_not]
  exact μ.addHaar_submodule _ h

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ H] [MeasurableSpace M]
    [BorelSpace M] [MeasurableSpace H] [BorelSpace H]

/-- Genericity of the separation condition. The closed set of attainable
limits contains an entire line, supplied by the constant feature column. -/
theorem generic (μ : Measure M) [μ.IsAddHaarMeasure]
    (ν : Measure H) [ν.IsAddHaarMeasure] (K : Set M) (hc : IsClosed K)
    (A : H →L[ℝ] W →L[ℝ] M)
    (hK : K ⊆ closure {P | ∃ h w, P = A h w})
    (line : ∃ c : M, c ≠ 0 ∧ ∀ t : ℝ, t • c ∈ K) :
    let S := interior {p : M × H | Good K A p.1 p.2}
    IsOpen S ∧ Dense S ∧ μ.prod ν Sᶜ = 0 := by
  intro S
  obtain ⟨c,hn,hl⟩ := line
  have hc' : innerSL ℝ c c ≠ 0 := fun h => hn (inner_self_eq_zero.mp h)
  have ae : ∀ᵐ p ∂μ.prod ν, p ∈ S := by
    apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet S from isOpen_interior.measurableSet)).mpr
    filter_upwards [(lipschitz_infDist_pt K).ae_differentiableAt,linear_ne μ _ _ hc'] with Y hd hy
    obtain ⟨Z,hz,he⟩ := hc.exists_infDist_eq_dist ⟨_,hl 0⟩ Y
    have uniq := fun P hp he' => nearest_unique hd hz he (Q := P) hp he'
    have nZ : Z ≠ 0 := by
      intro hz'
      rw [hz'] at he
      have hm : IsLocalMin (fun t : ℝ => ‖Y-t • c‖^2) 0 := by
        apply Eventually.of_forall
        intro t
        change ‖Y-(0:ℝ) • c‖^2 ≤ ‖Y-t • c‖^2
        rw [zero_smul,← dist_eq_norm,← dist_eq_norm,← he]
        exact pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem (hl t)) _
      have deriv := ((hasDerivAt_const (0:ℝ) Y).sub ((hasDerivAt_id' (0:ℝ)).smul_const c)).norm_sq
      have h := hm.hasDerivAt_eq_zero deriv
      simp only [Pi.sub_apply,zero_smul,sub_zero,one_smul,zero_sub,inner_neg_right,neg_eq_zero,
        mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h
      exact hy (by rw [innerSL_apply_apply, real_inner_comm]; exact h)
    have hpos : 0 < ⟪Z,Z⟫ := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nZ)
    obtain ⟨P,⟨a,v,rfl⟩,hnn⟩ := ((mem_closure_iff_frequently.mp (hK hz)).and_eventually
      ((innerSL ℝ Z).continuous.continuousAt.eventually (lt_mem_nhds hpos))).exists
    have hnv : ((innerSL ℝ Z).comp (A.flip v)) a ≠ 0 := ne_of_gt hnn
    filter_upwards [linear_ne ν _ _ hnv] with y hy'
    exact near hc A (v := v) uniq hy'
  exact ⟨isOpen_interior,Measure.dense_of_ae ae,ae_iff.mp ae⟩

end Divergence.OutputsGeneric
