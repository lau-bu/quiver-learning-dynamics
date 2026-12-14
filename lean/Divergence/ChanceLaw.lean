import Divergence.ChanceRatio
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! From the standard Cauchy ratio laws to the mass of a rectangular box.
For G and H independent standard Gaussian vectors in dimensions 2 and 3,
the inputs are the familiar Student t laws with one degree of freedom in
dimensions one and two. Conditional on G, the sign in the first coordinate
of the bivariate ratio is fixed. Reflection leaves that distribution unchanged. -/
open Real Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Divergence.ChanceLaw
open ChanceRatio

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The independent univariate and bivariate Cauchy laws in Proposition 13.
Only the standard densities and independence are supplied as inputs. -/
structure Ratios (μ : Measure Ω) (z s w : Ω → ℝ) : Prop where
  z_meas : Measurable z
  s_meas : Measurable s
  w_meas : Measurable w
  indep : IndepFun z (fun ω => (s ω,w ω)) μ
  one : ∀ A : Set ℝ, MeasurableSet A →
    μ.real (z ⁻¹' A) = ∫ x in A, (1+x*x)⁻¹ / π
  two : ∀ A : Set (ℝ × ℝ), MeasurableSet A →
    μ.real ((fun ω => (s ω,w ω)) ⁻¹' A) =
      ∫ y in A, (1+y.1*y.1+y.2*y.2)^(-(3:ℝ)/2)/(2*π) ∂(volume.prod volume)

variable {μ : Measure Ω} {z s w : Ω → ℝ}

theorem uni (h : Ratios μ z s w) {x y : ℝ} (hxy : x ≤ y) :
    μ.real (z ⁻¹' Ico x y) = (arctan y-arctan x) / π := by
  rw [h.one _ measurableSet_Ico,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hxy,intervalIntegral.integral_div,line]

theorem bi (h : Ratios μ z s w) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    μ.real ((fun ω => (s ω,w ω)) ⁻¹' (Icc a b ×ˢ Icc c d)) =
    (angle b d + angle a c - angle b c - angle a d) / (2*π) := by
  let f := fun y : ℝ × ℝ => (1+y.1*y.1+y.2*y.2)^(-(3:ℝ)/2)
  have hc : Continuous f :=
    (show Continuous (fun y : ℝ × ℝ => 1+y.1*y.1+y.2*y.2) by fun_prop).rpow_const
      (fun y => Or.inl (by nlinarith [sq_nonneg y.1,sq_nonneg y.2]))
  have hi : IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [h.two _ (measurableSet_Icc.prod measurableSet_Icc),integral_div,setIntegral_prod f hi,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  simp_rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hcd]
  exact congrArg (fun x : ℝ => x/(2*π)) (ChanceRatio.rectangle a b c d)

theorem rectangle (h : Ratios μ z s w) {x y a b c d : ℝ}
    (hxy : x ≤ y) (hab : a ≤ b) (hcd : c ≤ d) :
    μ.real {ω | z ω ∈ Ico x y ∧ s ω ∈ Icc a b ∧ w ω ∈ Icc c d} =
      (arctan y-arctan x)*(angle b d + angle a c - angle b c - angle a d)/(2*π^2) := by
  have he : μ.real {ω | z ω ∈ Ico x y ∧ s ω ∈ Icc a b ∧ w ω ∈ Icc c d} =
      μ.real (z ⁻¹' Ico x y) * μ.real ((fun ω => (s ω,w ω)) ⁻¹' (Icc a b ×ˢ Icc c d)) := by
    rw [measureReal_def,measureReal_def,measureReal_def,← ENNReal.toReal_mul,
      ← h.indep.measure_inter_preimage_eq_mul _ _ measurableSet_Ico
        (measurableSet_Icc.prod measurableSet_Icc)]
    rfl
  rw [he,uni h hxy,bi h hab hcd]
  ring

/-- No boundary mass is introduced by a tie with the second denominator. -/
theorem w_one [IsProbabilityMeasure μ] (h : Ratios μ z s w) :
    μ {ω | w ω = 1} = 0 := by
  let A := fun n : ℕ => (fun ω => (s ω,w ω)) ⁻¹' (Icc (-(n:ℝ)) n ×ˢ Icc 1 1)
  have hzero (n : ℕ) : μ (A n) = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top μ _)]
    have he := bi h (show -(n:ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_refl 1)
    unfold A
    rw [he]
    ring
  refine measure_mono_null ?_ (measure_iUnion_null hzero)
  intro ω hw
  obtain ⟨n,hn⟩ := exists_nat_ge |s ω|
  exact mem_iUnion.mpr ⟨n,abs_le.mp hn,(show w ω = 1 from hw).symm.le,
    (show w ω = 1 from hw).le⟩

end Divergence.ChanceLaw
