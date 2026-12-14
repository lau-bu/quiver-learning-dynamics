import Divergence.Root
import Divergence.Jet

/-! The graph of a fixed-reference model. Q has zero value and
zero derivative at the base point. The desingularized normal output
Q(t z)/t has derivative one half of the second directional derivative. -/
open Asymptotics Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceTaylor

variable {P Y : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem quotient {f g : ℝ → Y} {v : Y} (h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t)
    (h0 : f 0 = 0) (hg : g 0 = 0) (d : HasDerivAt g v 0) :
    HasDerivAt (fun t : ℝ => t⁻¹ • f t) ((1/2:ℝ) • v) 0 := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  let b := Metric.ball (0:ℝ) r
  let F (t : ℝ) := f t - (t^2/2) • v
  let G (t : ℝ) := g t - t • v
  have dF (t) (ht : t ∈ b) : HasDerivWithinAt F (G t) b t := by
    have e : HasDerivAt (fun x : ℝ => x^2/2) t t := by
      convert! ((hasDerivAt_id' t).pow 2).div_const 2 using 1
      ring
    exact ((hh ht).fun_sub (e.smul_const v)).hasDerivWithinAt
  have hb : b ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ hr
  have sm : G =o[𝓝[b] (0:ℝ)] fun t => (t-0)^1 := by
    rw [nhdsWithin_eq_nhds.mpr hb]
    simpa [G,hg] using d.isLittleO
  have e := (convex_ball (0:ℝ) r).isLittleO_pow_succ_real (Metric.mem_ball_self hr) dF sm
  rw [nhdsWithin_eq_nhds.mpr hb] at e
  have l : (fun t : ℝ => f t - (t^2/2) • v) =o[𝓝 (0:ℝ)] fun t => t^2 := by
    simpa [F,h0] using e
  rw [hasDerivAt_iff_isLittleO,isLittleO_iff]
  intro c hc
  filter_upwards [l.bound hc] with t ht
  simp only [inv_zero,zero_smul,sub_zero]
  rcases eq_or_ne t 0 with h|h
  · simp [h]
  have e' : t⁻¹ • f t - t • ((1/2:ℝ) • v) = t⁻¹ • (f t - (t^2/2) • v) := by
    rw [smul_sub,smul_smul,smul_smul,show t⁻¹*(t^2/2) = t*(1/2) by field_simp]
  rw [e',norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr h)]
  rw [norm_pow] at ht
  convert! ht using 1
  ring

set_option maxHeartbeats 700000 in
theorem ray (Q : P → Y) (z : P)
    (hQ : ContDiffAt ℝ 2 Q 0) (h0 : Q 0 = 0) (h1 : fderiv ℝ Q 0 = 0) :
    HasDerivAt (fun t : ℝ => t⁻¹ • Q (t • z)) ((1/2:ℝ) • fderiv ℝ (fderiv ℝ Q) 0 z z) 0 := by
  let g (t : ℝ) := fderiv ℝ Q (t • z) z
  have dz (t : ℝ) : HasDerivAt (fun x : ℝ => x • z) z t := by
    simpa using (hasDerivAt_id' t).smul_const z
  have ev : ∀ᶠ t in 𝓝 0, HasDerivAt (fun x : ℝ => Q (x • z)) (g t) t := by
    have m : Tendsto (fun x : ℝ => x • z) (𝓝 0) (𝓝 0) := by simpa using (dz 0).continuousAt.tendsto
    filter_upwards [m.eventually (hQ.eventually (by decide))] with t ht
    exact (ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (dz t)
  have dg : HasDerivAt g (fderiv ℝ (fderiv ℝ Q) 0 z z) 0 := by
    have m : DifferentiableAt ℝ (fderiv ℝ Q) ((0:ℝ) • z) := by
      rw [zero_smul]
      exact (hQ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have d := (ContinuousLinearMap.apply ℝ Y z).hasFDerivAt.comp_hasDerivAt 0
      (m.hasFDerivAt.comp_hasDerivAt 0 (dz 0))
    simp only [zero_smul] at d
    exact d
  exact quotient ev (by simp [h0]) (by simp [g,h1]) dg

theorem slope (Q : P → Y) (z : P) (y : Y) (ε : ℝ) (hε : ε^2 = 1)
    (hQ : ContDiffAt ℝ 2 Q 0) (h0 : Q 0 = 0) (h1 : fderiv ℝ Q 0 = 0) :
    HasDerivAt (fun t : ℝ => ‖(ε/t) • Q ((ε*t) • z) - y‖^2 / 2)
      (ε * (-⟪y, fderiv ℝ (fderiv ℝ Q) 0 z z⟫ / 2)) 0 := by
  have da := ray Q z hQ h0 h1
  have dl := da.sub_const y
  have sq := (dl.inner ℝ dl).div_const 2
  have de : HasDerivAt (fun t => ε*t) ε 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul ε
  have e : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right (by rw [← pow_two,hε])
  have comp {f : ℝ → ℝ} {x : ℝ} (a : HasDerivAt f x 0) :
      HasDerivAt (fun t => f (ε*t)) (x*ε) 0 := by
    have eq : HasDerivAt f x (ε*0) := by simpa using a
    exact eq.comp 0 de
  have d := comp sq
  simp only [real_inner_self_eq_norm_sq,inv_zero,zero_smul,zero_sub,
    inner_neg_left,inner_neg_right,real_inner_smul_right,
    real_inner_comm y,mul_inv_rev,e] at d
  simp only [show ∀ t : ℝ, ε / t = t⁻¹ * ε from fun t => by rw [div_eq_mul_inv,mul_comm]]
  convert! d using 1
  ring

end Divergence.ReferenceTaylor
