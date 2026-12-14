import Divergence.BoxMass
import Divergence.NumEnd

open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Divergence.BoxProbability
open BoxGrid BoxBand BoxMass NumSound

set_option maxRecDepth 4096 in
theorem convert_bounds {l u : ℤ} {p : ℝ} (hp : 0 ≤ p)
    (ok : 34887 * (2*3141593^2) * (2400*(BoxGrid.count:ℤ)) * Num.S <
            10^8 * 10^12 * 1459 * l ∧
          10^8 * 10^12 * 1459 * u <
            34941 * (2*3141592^2) * (2400*(BoxGrid.count:ℤ)) * Num.S)
    (hb : Fits ⟨l,u⟩ (factor*p)) : 0.00034887 < p ∧ p < 0.00034941 := by
  have lo : (34887:ℝ) * (2*3141593^2) * (2400*(BoxGrid.count:ℝ)) * Num.S <
            10^8 * 10^12 * 1459 * l := by exact_mod_cast ok.1
  have hi : (10:ℝ)^8 * 10^12 * 1459 * u <
            34941 * (2*3141592^2) * (2400*(BoxGrid.count:ℝ)) * Num.S := by exact_mod_cast ok.2
  have pi₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.141592) pi_gt_d6.le 2) hp
  have pi₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2) hp
  unfold Fits factor width at hb
  norm_num [BoxGrid.count,Num.S] at hb lo hi
  constructor
  · linarith only [pi₂,lo,hb.1]
  · linarith only [pi₁,hi,hb.2]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z S W : Ω → ℝ}

def selected (Z S W : Ω → ℝ) := {ω | hit (Z ω) (S ω) (W ω)}

theorem enclosure (law : ChanceLaw.Ratios μ Z S W) (ok : BoxGrid.passed = true) :
    0.00034887 < μ.real (selected Z S W) ∧ μ.real (selected Z S W) < 0.00034941 := by
  have he : μ.real (selected Z S W) = μ.real (band Z S W (z 0) (z BoxGrid.count)) := by
    apply le_antisymm
    · have sub : selected Z S W ⊆ band Z S W (z 0) (z BoxGrid.count) ∪ {ω | W ω = 1} := by
        intro ω h
        by_cases hw : W ω = 1
        · exact Or.inr hw
        exact Or.inl ⟨BoxBand.support h hw,h⟩
      refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
      simp only [measureReal_def, ChanceLaw.w_one law, ENNReal.toReal_zero, add_zero, le_refl]
    · exact measureReal_mono fun ω h => h.2
  rw [he]
  exact convert_bounds measureReal_nonneg (of_decide_eq_true ok) (fit law BoxGrid.count le_rfl)

open BoolQEuclidean (E)
def start (z s w : ℝ) : E := WithLp.toLp 2 ![z, s/radius z,w]

def diverges (q : BoolQGradient.Profile) (C : ℝ) (x : E) :=
  ∃ θ : ℝ → E, θ 0 = x ∧
    (∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (BoolQEuclidean.loss q C) (θ t)) t) ∧
    Tendsto (fun t => -θ t 2) atTop atBot

theorem probability (law : ChanceLaw.Ratios μ Z S W) (ok : BoxGrid.passed = true)
    {q : BoolQGradient.Profile} {c : BoolQAngular.Arc} {C : ℝ} (hf : NumExact.Euclidean q c C) :
    0.00034887 < μ.real (selected Z S W) ∧ μ.real (selected Z S W) < 0.00034941 ∧
      μ.real (selected Z S W) ≤ μ.real {ω | diverges q C (start (Z ω) (S ω) (W ω))} := by
  have e := enclosure law ok
  refine ⟨e.1,e.2,measureReal_mono ?_⟩
  intro ω hω
  have hi : NumExact.inside (start (Z ω) (S ω) (W ω)) := hω.2.2.2
  obtain ⟨θ,hθ,dθ,_,_,_,hd,_⟩ := hf _ hi
  exact ⟨θ,hθ,dθ,hd⟩

end Divergence.BoxProbability
