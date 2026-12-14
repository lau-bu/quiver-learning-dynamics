import Divergence.ProjectionEnvelope
import Divergence.Projection

/-! The normal coefficient in the random projection corollary.
The variables z are the free entries in the mixed covariance block and
the symmetric face block. The variable h is the unused last column.
We work conditionally on the other coordinates and the common scale. -/
open Filter Topology MeasureTheory Polynomial
noncomputable section
namespace Divergence.ProjectionNormal
open Divergence.ProjectionEnvelope

variable {D E A J : Type} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Fintype A]
  {b : D → ℝ} {L : D → E →L[ℝ] ℝ} {q : D → J → ℝ} {v : D → A → ℝ}

private theorem ae_linear (ν : Measure E) [ν.IsAddHaarMeasure] {f : E → ℝ}
    (hf : Continuous f) (hw : ∃ x, f x ≠ 0)
    (ha : ∀ x y (t : ℝ), f (x + t • y) = f x + t * f y) :
    ∀ᵐ z ∂ν, f z ≠ 0 := by
  obtain ⟨x,hx⟩ := hw
  refine Projection.line_ae ν hf ?_ hx
  exact fun y => ⟨C (f x) + X * C (f y),fun t => by rw [eval_add,eval_mul,eval_C,
    eval_X,eval_C,ha]⟩

/-- The slice where γ vanishes can be compared with every other
state on that slice independently of z. A curve with nonzero linear
first variation excludes simultaneous maximality almost everywhere. -/
theorem no_zero (hb : Continuous b) (hL : Continuous L)
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (h0 : ∀ s, (∀ j, q s j = 0) → L s = 0)
    (vary : ∀ s, (∀ j, q s j = 0) →
      ∃ f : E →L[ℝ] ℝ, (∃ z, f z ≠ 0) ∧
        ∀ z, ∃ c : ℝ → D, c 0 = s ∧ HasDerivAt (fun t => score b L z (c t)) (f z) 0) :
    ∀ᵐ z ∂ν, ∀ s, score b L z s = best b L z → ∃ j, q s j ≠ 0 := by
  by_cases hk : ∃ s z, (∀ j, q s j = 0) ∧ score b L z s = best b L z
  · obtain ⟨s,z,hs,hw⟩ := hk
    obtain ⟨f,hf,hd⟩ := vary s hs
    filter_upwards [ae_linear ν f.continuous hf (fun x y t => by
      rw [map_add,map_smul,smul_eq_mul])] with y hy
    intro t ht
    by_contra! hq
    have hi := (maximum hb hL z).2 t
    have hs' : best b L y ≤ score b L y s := by
      rw [← ht]
      rw [← hw] at hi
      simpa only [score,h0 t hq,h0 s hs,zero_apply,add_zero] using hi
    obtain ⟨c,hc,hc'⟩ := hd y
    have hm : IsLocalMax (fun t => score b L y (c t)) 0 := by
      apply Eventually.of_forall
      intro u
      change score b L y (c u) ≤ score b L y (c 0)
      rw [hc]
      exact ((maximum hb hL y).2 _).trans hs'
    exact hy (hm.hasDerivAt_eq_zero hc')
  · exact Eventually.of_forall fun z s h => by
      by_contra! hq
      exact hk ⟨s,z,hq,h⟩

private theorem dot_nonzero (ν : Measure (A → ℝ)) [ν.IsAddHaarMeasure]
    (v : A → ℝ) (hv : ∃ i, v i ≠ 0) : ∀ᵐ h ∂ν, v ⬝ᵥ h ≠ 0 := by
  refine ae_linear ν (f := fun h => v ⬝ᵥ h) ?_ ?_ ?_
  · unfold dotProduct
    fun_prop
  · classical
    obtain ⟨i,hi⟩ := hv
    exact ⟨Pi.single i 1,by simpa [dotProduct_single]⟩
  · intro x y t
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]

/-- When all products vᵢγⱼ coincide, nonorthogonality to one
maximizer implies nonorthogonality to every maximizer. -/
theorem simultaneous (hb : Continuous b) (hL : Continuous L) (hv : Continuous v)
    (hn : ∀ s, ∃ i, v s i ≠ 0)
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (η : Measure (A → ℝ)) [η.IsAddHaarMeasure]
    (μ : Measure (E × (A → ℝ))) (hμ : μ ≪ ν.prod η)
    (hq : ∀ᵐ z ∂ν, ∀ s, score b L z s = best b L z → ∃ j, q s j ≠ 0)
    (entries : ∀ i j, ∃ d : E, ∀ s, L s d = v s i * q s j) :
    ∀ᵐ p ∂μ, ∀ s, score b L p.1 s = best b L p.1 → 2 * (v s ⬝ᵥ p.2) ≠ 0 := by
  obtain ⟨_,hl⟩ := lipschitz hb hL
  let bad : Set ((E × (A → ℝ)) × D) :=
    {p | score b L p.1.1 p.2 = best b L p.1.1 ∧ 2 * (v p.2 ⬝ᵥ p.1.2) = 0}
  have cl : IsClosed bad := by
    have hs : Continuous (fun p : (E × (A → ℝ)) × D => score b L p.1.1 p.2) :=
      (hb.comp continuous_snd).add ((hL.comp continuous_snd).clm_apply
        (continuous_fst.comp continuous_fst))
    have hd : Continuous (fun p : (E × (A → ℝ)) × D => 2 * (v p.2 ⬝ᵥ p.1.2)) := by
      unfold dotProduct
      fun_prop
    exact (isClosed_eq hs (hl.continuous.comp (continuous_fst.comp continuous_fst))).inter
      (isClosed_eq hd continuous_const)
  have meas : MeasurableSet {p : E × (A → ℝ) |
      ∀ s, score b L p.1 s = best b L p.1 → 2 * (v s ⬝ᵥ p.2) ≠ 0} := by
    have eq : {p : E × (A → ℝ) | ∀ s, score b L p.1 s = best b L p.1 →
        2 * (v s ⬝ᵥ p.2) ≠ 0} = (Prod.fst '' bad)ᶜ := by
      ext p
      constructor
      · rintro hp ⟨⟨q,s⟩,⟨hw,hh⟩,rfl⟩
        exact hp _ hw hh
      · intro hp s hs h
        exact hp ⟨(p,s),⟨hs,h⟩,rfl⟩
    rw [eq]
    exact (isClosedMap_fst_of_compactSpace bad cl).measurableSet.compl
  apply Eventually.filter_mono (Measure.ae_mono' hμ)
  apply (Measure.ae_prod_iff_ae_ae meas).mpr
  filter_upwards [common hb hL ν,hq] with z hz hne
  obtain ⟨s,hs⟩ := (maximum hb hL z).1
  obtain ⟨j,hj⟩ := hne s hs
  filter_upwards [dot_nonzero η (v s) (hn s)] with h hh
  intro t ht
  have eq : (v s ⬝ᵥ h) * q s j = (v t ⬝ᵥ h) * q t j := by
    unfold dotProduct
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨d,hd⟩ := entries i j
    rw [mul_right_comm,← hd,hz s t hs ht,hd,mul_right_comm]
  exact mul_ne_zero two_ne_zero fun hzero =>
    (mul_ne_zero hh hj) (eq.trans (by rw [hzero,zero_mul]))

end Divergence.ProjectionNormal
