import Divergence.Face

/-! Positive Hessian test on the missing face. Compactness of the unit
sphere makes positivity persist in a neighborhood. Applying the mean
value theorem twice along each ray gives both strict local minimality
and isolation of the critical point. -/

open Filter Topology Set Metric
noncomputable section
namespace Divergence.FaceSmoothHessian

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
    {V : Y → ℝ} {a : Y}

/-- The quadratic form of the second derivative is positive on all
nonzero directions, uniformly for points sufficiently close to a. -/
theorem positive (hV : ContDiff ℝ 2 V)
    (h : ∀ v : Y, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) a v v) :
    ∀ᶠ y in 𝓝 a, ∀ v : Y, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) y v v := by
  let H := fderiv ℝ (fderiv ℝ V)
  let W := {p : Y × Y | 0 < H p.1 p.2 p.2}
  have h1 : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by decide)
  have op : IsOpen W := isOpen_lt continuous_const
    ((((h1.continuous_fderiv (by decide)).comp continuous_fst).clm_apply
      continuous_snd).clm_apply continuous_snd)
  have hs : ({a} : Set Y) ×ˢ sphere (0 : Y) 1 ⊆ W := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    change x = a at hx
    subst x
    exact h v (by intro he; simp [he] at hv)
  obtain ⟨U,Z,hU,_,ha,hZ,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : Y) 1) op hs
  filter_upwards [hU.mem_nhds (ha (mem_singleton _))] with y hy
  intro v hv
  have hp := norm_pos_iff.mpr hv
  have hunit : ‖v‖⁻¹ • v ∈ sphere (0 : Y) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hu : 0 < H y (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hsub
    (show (y, ‖v‖⁻¹ • v) ∈ U ×ˢ Z from ⟨hy,hZ hunit⟩)
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hu
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hu (inv_pos.mpr hp).le) (inv_pos.mpr hp).le

/-- Positivity on the face gives strictly increasing loss along short
rays from the critical point and no other nearby critical points. -/
theorem minimum (hV : ContDiff ℝ 2 V) (ha : fderiv ℝ V a = 0)
    (h : ∀ v : Y, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) a v v) :
    ∀ᶠ y in 𝓝 a, y ≠ a → V a < V y ∧ fderiv ℝ V y ≠ 0 := by
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (positive hV h)
  filter_upwards [ball_mem_nhds a hr] with y hy
  intro hne
  let v := y - a
  let z := fun t : ℝ => a + t • v
  let D := fun t => fderiv ℝ V (z t) v
  let A := fun t => fderiv ℝ (fderiv ℝ V) (z t) v v
  have h0 : z 0 = a := by simp [z]
  have h1 : z 1 = y := by simp [z,v]
  have dz (t) : HasDerivAt z v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add a
  have dv (t) : HasDerivAt (fun t => V (z t)) (D t) t :=
    ((hV.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (dz t))
  have dd (t) : HasDerivAt D (A t) t := by
    have h' : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by decide)
    have q := ((h'.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (dz t))
      |>.clm_apply (hasDerivAt_const _ v)
    simpa only [map_zero,add_zero] using! q
  have pos (t) (ht : 0 < t) (h1t : t ≤ 1) : 0 < D t := by
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope D A ht
      (fun t _ => (dd t).continuousAt.continuousWithinAt) (fun t _ => dd t)
    have cp : 0 < A c := H ((convex_ball a r).add_smul_sub_mem (mem_ball_self hr) hy
      (show c ∈ Icc (0 : ℝ) 1 from ⟨hc.1.le,hc.2.le.trans h1t⟩)) v (sub_ne_zero.mpr hne)
    have d0 : D 0 = 0 := by simp [D,h0,ha]
    rw [he,d0,sub_zero,sub_zero] at cp
    simpa only [zero_mul] using (lt_div_iff₀ ht).mp cp
  refine ⟨?_,?_⟩
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun t => V (z t)) D zero_lt_one
      (fun t _ => (dv t).continuousAt.continuousWithinAt) (fun t _ => dv t)
    have hpos := pos t ht.1 ht.2.le
    rw [he,h1,h0,sub_zero,div_one] at hpos
    exact sub_pos.mp hpos
  · intro hz
    have hp := pos 1 zero_lt_one le_rfl
    simp [D,h1,hz] at hp

end Divergence.FaceSmoothHessian
