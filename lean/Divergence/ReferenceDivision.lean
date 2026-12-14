import Divergence.ReferenceExtension
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Analytic Hadamard factorization at the zero section. Shifting the
power series removes one argument while preserving its convergence
radius. The resulting analytic operator-valued map divides the graph
by a radial coordinate, also at zero. -/

open Filter Topology Metric
noncomputable section
namespace Divergence.ReferenceDivision
variable {P Y : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {Q : P → Y}

theorem factor (ha : AnalyticAt ℝ Q 0) (hz : Q 0 = 0) :
    ∃ F : P → P →L[ℝ] Y, AnalyticAt ℝ F 0 ∧ F 0 = fderiv ℝ Q 0 ∧
      ∀ᶠ x in 𝓝 (0:P), Q x = F x x := by
  obtain ⟨p,r,hp⟩ := ha
  have eq : p.shift.unshift (0:Y) = p := by
    ext1 n
    cases n with
    | zero =>
      have h0 : p 0 = 0 := by ext u; rw [hp.coeff_zero u,hz]; rfl
      rw [h0]
      ext u
      rfl
    | succ n =>
      exact LinearIsometryEquiv.symm_apply_apply
        (continuousMultilinearCurryRightEquiv' ℝ n P Y) (p n.succ)
  have hr : 0 < p.shift.radius := by rw [p.radius_shift]; exact hp.r_pos.trans_le hp.r_le
  have hs := p.shift.hasFPowerSeriesOnBall hr
  have hu := hs.unshift (z := (0:Y))
  rw [eq,p.radius_shift] at hu
  have he : ∀ᶠ x in 𝓝 (0:P), Q x = p.shift.sum x x := by
    filter_upwards [Metric.eball_mem_nhds (0:P) hp.r_pos] with x hx
    have h := (hp.sum hx).trans (hu.sum (Metric.eball_subset_eball hp.r_le hx)).symm
    simpa only [zero_add,sub_zero] using h
  have hf : AnalyticAt ℝ p.shift.sum 0 := ⟨_,_,hs⟩
  refine ⟨_,hf,?_,he⟩
  have dd := hf.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) (0:P))
  have hh := (dd.congr_of_eventuallyEq he).fderiv
  simpa only [id_eq,map_zero,add_zero,ContinuousLinearMap.comp_id] using hh.symm

/-- The extension required by the reference-network theorem follows
from analyticity of Q and its value at the origin. -/
theorem division (ha : AnalyticAt ℝ Q 0) (hz : Q 0 = 0) (z : P) :
    ReferenceExtension.Division Q z := by
  intro ε _
  obtain ⟨F,hF,h0,he⟩ := factor ha hz
  let w := fun v : ℝ × P => (ε*v.1) • v.2
  have hw : ContDiffAt ℝ 2 w (0,z) :=
    (contDiffAt_const.mul contDiffAt_fst).smul contDiffAt_snd
  have hw0 : w (0,z) = 0 := by simp [w]
  have hh : ContDiffAt ℝ 2 F (w (0,z)) := by rw [hw0]; exact hF.contDiffAt
  refine ⟨fun v => F (w v) (ε • v.2),
    (hh.comp _ hw).clm_apply (contDiffAt_snd.const_smul ε),?_⟩
  have ht := hw.continuousAt.tendsto
  rw [hw0] at ht
  filter_upwards [ht.eventually he] with v hv
  constructor
  · change Q (w v) = _
    rw [hv,← map_smul,smul_smul,mul_comm]
  · intro h
    simp [w,h,h0]

end Divergence.ReferenceDivision
