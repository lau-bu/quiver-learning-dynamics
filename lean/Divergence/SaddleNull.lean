import Divergence.Saddle
open Filter Set MeasureTheory Topology
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
noncomputable section
namespace Divergence.Saddle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {L : E → ℝ} {p : E}


variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Steinhaus gives a direct proof, without parametrizing the survivor
set. A positive-measure closed set has differences in every direction. -/
theorem Cone.null (C : Cone L p) {s : Set E}
    (h : ∀ x ∈ s, ∀ y ∈ s, C.Q (x-y) ≤ 0) : μ s = 0 := by
  have hc : Continuous C.Q := C.B.continuous.inner continuous_id
  have hh (x) (hx : x ∈ closure s) (y) (hy : y ∈ closure s) : C.Q (x-y) ≤ 0 := by
    refine closure_minimal (s := s) (t := {u | C.Q (x-u) ≤ 0}) ?_
      (isClosed_le (hc.comp (continuous_const.sub continuous_id)) continuous_const) hy
    intro z hz
    exact closure_minimal (s := s) (t := {v | C.Q (v-z) ≤ 0}) (fun w hw => h w hw z hz)
      (isClosed_le (hc.comp (continuous_id.sub continuous_const)) continuous_const) hx
  apply measure_mono_null subset_closure
  by_contra hpos
  have ht := Measure.sub_mem_nhds_zero_of_addHaar_pos μ (closure s)
    isClosed_closure.measurableSet (pos_of_ne_zero hpos)
  obtain ⟨v,hv⟩ := C.direction
  have he : Tendsto (fun z : ℝ => z • v) (𝓝[>] 0) (𝓝 0) := by
    have t : Continuous (fun z : ℝ => z • v) := by fun_prop
    simpa only [zero_smul] using t.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hp : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  have hq : ∀ᶠ z : ℝ in 𝓝[>] 0, z • v ∈ closure s - closure s := he ht
  obtain ⟨z,hz,x,hx,y,hy,hxy⟩ := (hp.and hq).exists
  have hn := hh x hx y hy
  change x-y = z • v at hxy
  rw [hxy, Q, map_smul, real_inner_smul_left,real_inner_smul_right] at hn
  exact (not_lt_of_ge hn) (mul_pos hz (mul_pos hz hv))

/-- A Lipschitz inverse on the indicated piece suffices for the pullback. -/
theorem pull_null {f : E → E} {s : Set E} {K : ℝ}
    (inv : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (f x) (f y))
    (h : μ (f '' s) = 0) : μ s = 0 := by
  classical
  have hi : InjOn f s := by
    intro x hx y hy he
    have q := inv x hx y hy
    rw [he,dist_self,mul_zero] at q
    exact dist_le_zero.mp q
  let g := Function.invFunOn f s
  have hg : LeftInvOn g f s := hi.leftInvOn_invFunOn
  have lip : LipschitzOnWith (Real.toNNReal K) g (f '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg hx,hg hy]
    exact (inv _ hx _ hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  let ν : Measure E := μH[(Module.finrank ℝ E : ℝ)]
  have hu : ν (f '' s) = 0 := Measure.absolutelyContinuous_isAddHaarMeasure ν μ h
  apply Measure.absolutelyContinuous_isAddHaarMeasure μ ν
  apply measure_mono_null (show s ⊆ g '' (f '' s) from
    fun x hx => ⟨_,⟨x,hx,rfl⟩,hg hx⟩)
  have ht := lip.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (by positivity)
  change ν _ ≤ _ * ν (f '' s) at ht
  rw [hu,mul_zero] at ht
  exact nonpos_iff_eq_zero.mp ht

/-- A null image estimate for any countable family of initial sets. -/
theorem tails_null {s : Set E} (C : Cone L p) (X : E → ℕ → E)
    (P : E → ℕ → Prop)
    (inv : ∀ n, ∃ A : ℕ → Set E, s ⊆ ⋃ k, A k ∧
      ∀ k, ∃ K : ℝ, ∀ x ∈ A k, ∀ y ∈ A k, dist x y ≤ K * dist (X x n) (X y n))
    (survive : ∀ n, ∀ x ∈ s, ∀ y ∈ s,
      (∀ m ≥ n, P x m) →
      (∀ m ≥ n, P y m) → C.Q (X x n - X y n) ≤ 0) :
    μ {x ∈ s | ∀ᶠ n in atTop, P x n} = 0 := by
  choose A hA hK using inv
  let D := fun n k => {x ∈ s | x ∈ A n k ∧ ∀ m ≥ n, P x m}
  refine measure_mono_null (t := ⋃ n, ⋃ k, D n k) ?_
    (measure_iUnion_null (fun n => measure_iUnion_null (fun k => ?_)))
  · rintro x ⟨hx,ht⟩
    obtain ⟨n,hn⟩ := eventually_atTop.1 ht
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hA n hx)
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨k,hx,hk,hn⟩⟩
  · obtain ⟨K,h⟩ := hK n k
    apply pull_null μ (f := fun x => X x n) (K := K)
      (fun x hx y hy => h x hx.2.1 y hy.2.1)
    apply C.null μ
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact survive n x hx.1 y hy.1 hx.2.2 hy.2.2

end Divergence.Saddle
