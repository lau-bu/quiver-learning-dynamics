import Divergence.EnlargedBall
import Divergence.EnlargedNormal

/-! Probability of an event in the signed coordinates of Theorem 1(ii).
The two centered independent normal coordinates are independent of the
affine vector. The pairs are repeated independently at all units. -/
open Set MeasureTheory Real
noncomputable section
namespace Divergence.EnlargedMeasure
open EnlargedRectangle EnlargedBall EnlargedNormal EnlargedStarts ChanceNormal

variable {J κ : Type} [Fintype J] [Fintype κ]
local notation "U" => EuclideanSpace ℝ κ
local notation "E" => EuclideanSpace ℝ (κ ⊕ (J ⊕ J))
local notation "Pairs" => J → ℝ × ℝ

def event (V : Set E) : Set ((J → ℝ × ℝ) × U) :=
  {p | point p.2 (fun j => (p.1 j).1) (fun j => (p.1 j).2) ∈ V}

def law (s t : ℝ) := (normal s).prod (normal t)

instance (s t : ℝ) : IsProbabilityMeasure (law s t) := by unfold law; infer_instance

def prob (V : Set E) (μ : Measure U) (s t : ℝ) :=
  ((Measure.pi fun _ : J => law s t).prod μ).real (event V)

theorem measurable {V : Set E} (h : IsOpen V) : MeasurableSet (event V) := by
  let f := fun p : (J → ℝ × ℝ) × U => point p.2 (fun j => (p.1 j).1) (fun j => (p.1 j).2)
  have hf : Continuous f := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    rintro (i|i|i)
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_snd
    · exact continuous_fst.comp ((continuous_apply i).comp continuous_fst)
    · exact continuous_snd.comp ((continuous_apply i).comp continuous_fst)
  exact (h.preimage hf).measurableSet

theorem independent (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (J : Type) [Fintype J]
    (D : Set (ℝ × ℝ)) :
    (Measure.pi fun _ : J => ν).real (Set.univ.pi fun _ => D) =
      (ν.real D) ^ Fintype.card J := by
  rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,Finset.prod_const,Finset.card_univ]
  rfl

theorem conditional {μ : Measure U} [IsProbabilityMeasure μ] {ν : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ν] {D : Set (ℝ × ℝ)} (hd : MeasurableSet D) {p : ℝ} (hp : 0 ≤ p)
    {V : Set E} (hop : IsOpen V) (h : ∀ z : Pairs, (∀ j, z j ∈ D) →
      p ≤ μ.real (Prod.mk z ⁻¹' event V)) :
    p * ν.real D ^ Fintype.card J ≤ ((Measure.pi fun _ : J => ν).prod μ).real (event V) := by
  let A := Set.univ.pi fun _ : J => D
  let ν₀ := Measure.pi fun _ : J => ν
  have hm : MeasurableSet A := MeasurableSet.univ_pi (fun _ => hd)
  have hle : ENNReal.ofReal p * ν₀ A ≤ (ν₀.prod μ) (event V) := by
    rw [Measure.prod_apply (measurable hop)]
    calc
      _ = ∫⁻ _ in A, ENNReal.ofReal p ∂ν₀ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in A, μ (Prod.mk z ⁻¹' event V) ∂ν₀ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hm] with z hz
        exact (ENNReal.ofReal_le_of_le_toReal (h z fun j => hz j (mem_univ _)))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp] at hreal
  rw [← independent ν J D]
  exact hreal

theorem upper {μ : Measure U} [IsProbabilityMeasure μ] {V : Set E} {s t : ℝ}
    (hv : ∀ x ∈ V, ∀ j, |Coordinates.z j x| < Coordinates.w j x) :
    prob V μ s t ≤ ((law s t).real {p | |p.2| < p.1}) ^ Fintype.card J := by
  let D := {p : ℝ × ℝ | |p.2| < p.1}
  let A := Set.univ.pi fun _ : J => D
  have hs : event V ⊆ A ×ˢ (Set.univ : Set U) := fun p hp =>
    ⟨fun j _ => hv _ hp j,mem_univ _⟩
  unfold prob
  refine (measureReal_mono hs).trans ?_
  rw [← independent _ J _,measureReal_def,Measure.prod_prod,measure_univ,mul_one]
  exact le_rfl

theorem comparison (J : Type) [Fintype J] {s t C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hsC : (Fintype.card J : ℝ)*s^2 ≤ C) :
    (Measure.pi fun _ : J => law s t).real {z | ∀ j, 1 < (z j).1} =
      Φ (-1/s) ^ Fintype.card J ∧
    Φ (-1/s) ^ Fintype.card J ≤ exp (-((Fintype.card J : ℝ)^2)/(2*C)) := by
  let n := Fintype.card J
  obtain ⟨he,hb⟩ := tail hs
  constructor
  · let D := Ioi (1:ℝ) ×ˢ (Set.univ : Set ℝ)
    rw [show {z : J → ℝ × ℝ | ∀ j, 1 < (z j).1} = Set.univ.pi (fun _ => D) by
      ext z; simp [D,Set.mem_pi], independent]
    congr 1
    unfold law D
    rw [measureReal_def,Measure.prod_prod,measure_univ,mul_one]
    exact he
  · have hpos : 0 ≤ Φ (-1/s) := by rw [← he]; exact measureReal_nonneg
    refine (pow_le_pow_left₀ hpos hb n).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    change (n:ℝ) * (-1/(2*s^2)) ≤ -((n:ℝ)^2)/(2*C)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hsC (Nat.cast_nonneg (α:=ℝ) n)]

end Divergence.EnlargedMeasure
