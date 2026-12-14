import Divergence.ReferenceData

/-! The pointwise graph inequalities needed for trapping, loss convergence
and the coefficient growth rate, deduced from ordinary derivative bounds. -/

open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferencePoint
open ReferenceData ReferenceField ReferenceVelocity ReferenceRectangle ReferenceDynamics
  ReferenceEstimates ReferenceControl Barrier

variable {T P Y : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {u : T → P} {h : T → Y} {t₀ : T} {z₀ : P} {y : Y} {Q : P → Y}
    (a : Data u h t₀ z₀ y Q) {x : State T}

private theorem large {K : ℝ} (hk : 1 ≤ K) :
    2*K^2 ≤ bound K ∧ 2*(2*K^2)^2*(1+K) ≤ bound K ∧ 9*K^2*K ≤ bound K := by
  unfold bound
  have h : 0 ≤ K := zero_le_one.trans hk
  have h2 : K^2 ≤ K^4 := pow_le_pow_right₀ hk (by decide)
  have h3 : K^3 ≤ K^4 := pow_le_pow_right₀ hk (by decide)
  refine ⟨?_,?_,?_⟩ <;> linarith only [h2,h3,pow_nonneg h 4,pow_nonneg h 5]

set_option maxHeartbeats 800000 in
theorem estimates (hx : x ∈ U a) :
    let L := loss u h z₀ y
    let w := scale a.ε
    let z := loc u x
    let s := (w x)⁻¹
    let C := bound a.K
    let m := ‖y‖^2/2
    a.c*s + ‖z-z₀‖^2/2 ≤ L x - m ∧
    Local L (distSq t₀) (fun r => (w r)⁻¹) (a.p ∘ coord a.ε u) a.c C x ∧
    (L x - m)^2 ≤ C * (s^2 + ‖_root_.gradient L x‖^2) ∧
    ∃ b, along L (fun r => w r ^ 3) x b ∧
      (b - 3*a.g (s,z)) ^ 2 ≤ C * ‖_root_.gradient L x‖^2 := by
  intro L w z s C m
  let J := fderiv ℝ u (theta x)
  let q := a.p (s,z)
  obtain ⟨hw,hs,hs1⟩ := small a hx
  have hk := zero_lt_one.trans_le a.hK
  have hsp : 0 < s := inv_pos.mpr hw
  have hz : ‖z-z₀‖ ≤ a.δ := hx.2.2
  obtain ⟨j,gj,cg,bg,hB,hA,bz,hsmall,hj⟩ := a.jets s z hs hz
  obtain ⟨jh,jq,jc⟩ := hj _ hx.1 q
  have hgap := segment hsp a.hK (hz.trans a.hδ') (a.p0 _ hz)
    (F := G a.ε Q z₀ y) (c := a.c) (by
      intro r hr
      obtain ⟨i,_,h1,h2,h3,_⟩ := a.jets r z ⟨hr.1,hr.2.trans hs.2⟩ hz
      exact ⟨i,h1,h2,h3⟩)
  have eq : G a.ε Q z₀ y (s,z) = L x := (equal a hx).eq_of_nhds.symm
  have e0 : G a.ε Q z₀ y (0,z) - ‖z-z₀‖^2/2 = m := by
    simp [G,normal,m]
  rw [eq,e0] at hgap
  have hu : HasFDerivAt u J (theta x) := (a.su.differentiable (by decide) _).hasFDerivAt
  have hL : DifferentiableAt ℝ L x := (smooth a.su a.sh).differentiable (by decide) x
  have gg := ReferenceField.gradient a.sign hw hu hL (equal a hx) j
  let W := s^2*j.g-s*⟪z,q⟫
  have dw : along L w x W := by
    intro α t _ hα
    have dd := w.hasFDerivAt.comp_hasDerivAt t hα
    rw [show w (-_root_.gradient L x) = W from gg.1] at dd
    exact dd
  have hv := ReferenceVelocity.energy hk a.sign hw (s := s) rfl gg.2 jq
  obtain ⟨d,hd,db⟩ := ReferenceVelocity.distance hk a.sign hw (s := s) rfl
    (magnitude a hx).1 gg.2 jh
  have hp := ReferenceVelocity.fast a.sign hw hu j gg.1 gg.2
  have hr := ReferenceVelocity.remainder hsp hs1 hk (q := q) bg bz hB hA
  have lc := ReferenceEstimates.local_estimate a.hc (show 0 < 2*a.K^2 by positivity)
    hw (s := s) rfl cg (bz.trans (by nlinarith only [a.hK,sq_nonneg (a.K-1)])) jc hr hsmall dw hd hp db
  obtain ⟨h1,h2,h3⟩ := large a.hK
  refine ⟨hgap.1,?_,?_,?_⟩
  · obtain ⟨e,r,v,he,ht,hv,hd',hr',hq'⟩ := lc
    refine ⟨e,r,v,he,ht,hv,hd'.trans ?_,hr'.trans ?_,hq'.trans ?_⟩
    all_goals
      dsimp only [Function.comp_apply]
      have hpos : 0 < (scale a.ε x)⁻¹ := hsp
      unfold C
      gcongr
  · have hm : m ≤ L x := by linarith only [hgap.1,mul_pos a.hc hsp,sq_nonneg ‖z-z₀‖]
    exact (gap_estimate hsp hs1 (norm_nonneg q) (sq_nonneg _) hk.le hm hgap.2 hv).trans
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  · obtain ⟨b,db',hb⟩ := cubic_estimate hw (s := s) rfl dw bz hv
    rw [← gj]
    exact ⟨b,db',hb.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))⟩

end Divergence.ReferencePoint
