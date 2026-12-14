import Divergence.ProjectionFamily

/-! Realization of the projected covariance family on root spheres.
W is the space of root arrows and C the descendant frames. U expands
the arrows into nonroot path coordinates. The two linear maps P and L
give the target coefficient and activated child coefficient, respectively. -/
open Filter Topology
noncomputable section
namespace Divergence.ProjectionSphere
open Divergence.ProjectionFamily

abbrev Face (W J C : Type) [NormedAddCommGroup W] [Fintype J] :=
  {p : W × (J → ℝ) // ‖p.1‖ ^ 2 + (∑ j, (p.2 j)^2) = 1} × C

variable {W H X C I J : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace C] [TopologicalSpace X] [Fintype I] [DecidableEq I]
  [Fintype J] [LinearOrder J]

/-- Inserting one framing entry on the root sphere. The proof uses
only the linearity in the root arrows and their isometric expansion
into path coordinates. -/
def family (j : J)
    (U : C → W →L[ℝ] (I → ℝ)) (P L : X × C → W →L[ℝ] H)
    (cu : Continuous U) (cp : Continuous P) (cl : Continuous L)
    (hu : ∀ c u, (∑ i, (U c u i)^2) = ‖u‖^2) : Family X (Face W J C) I J where
  v p := Sum.elim (U p.2 p.1.val.1) p.1.val.2
  b x p := ‖P (x,p.2) p.1.val.1‖ ^ 2 - ‖P (x,p.2) p.1.val.1 - L (x,p.2) p.1.val.1‖ ^ 2
  j := j
  hv := by
    apply continuous_pi
    intro i
    cases i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  hb := by fun_prop
  unit := by
    intro p
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,hu]
    exact p.1.property
  insert := by
    rintro x ⟨⟨⟨u,g⟩,h⟩,c⟩ hg
    have hz : g = 0 := funext hg
    subst g
    change ‖u‖ ^ 2 + (∑ k, ((0 : J → ℝ) k)^2) = 1 at h
    simp only [Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      Finset.sum_const_zero,add_zero] at h
    let a := fun t : ℝ => Real.sqrt (1 - t * t)
    let y := fun t : ℝ => fun i : J => if i = j then t else 0
    have eq (t : ℝ) (ht : 0 ≤ 1 - t * t) :
        ‖a t • u‖^2 + (∑ i, (y t i)^2) = 1 := by
      have he (i : J) : (y t i)^2 = if i = j then t^2 else 0 := by
        by_cases hi : i = j <;> simp [y,hi]
      simp only [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,h,mul_one,
        show a t ^ 2 = 1 - t * t from Real.sq_sqrt ht]
      simp
      ring
    let p : ℝ → Face W J C := fun t =>
      if ht : 0 ≤ 1 - t * t then (⟨(a t • u,y t),eq t ht⟩,c)
      else (⟨(u,0),by simpa using h⟩,c)
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ 1 - t * t :=
      (ProjectionSlice.radial.continuousAt.eventually (lt_mem_nhds
        (by norm_num : (0:ℝ) < 1-0*0))).mono (fun _ h => h.le)
    refine ⟨p,?_,?_,?_⟩
    · have h0 : y 0 = 0 := by ext; simp [y]
      simp [p,a,h0]
    · filter_upwards [hn] with t ht
      simp only [p,dif_pos ht,map_smul,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,
        sq_abs,show a t ^ 2 = 1 - t * t from Real.sq_sqrt ht]
      ring
    · intro i
      filter_upwards [hn] with t ht
      simp only [p,dif_pos ht]
      cases i with
      | inl i => simp [a]
      | inr i =>
        by_cases hi : i = j <;> simp [y,hi]

omit [NormedSpace ℝ W] [LinearOrder J] in
/-- Compactness of the face follows from the unit equation and
compactness of the descendant frames. -/
theorem compact [ProperSpace W] [CompactSpace C] : CompactSpace (Face W J C) := by
  let S := {p : W × (J → ℝ) | ‖p.1‖ ^ 2 + (∑ j, (p.2 j)^2) = 1}
  have hc : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hb : S ⊆ Metric.closedBall 0 1 := by
    intro p hp
    change ‖p.1‖ ^ 2 + (∑ j, (p.2 j)^2) = 1 at hp
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    refine max_le ?_ ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
    · have h : 0 ≤ ∑ j, (p.2 j)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      nlinarith
    · intro i
      have hi : (p.2 i)^2 ≤ ∑ j, (p.2 j)^2 :=
        Finset.single_le_sum (f := fun j => (p.2 j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖p.1‖],by nlinarith [sq_nonneg ‖p.1‖]⟩
  have hs : IsCompact S := (isCompact_closedBall (0 : W × (J → ℝ)) 1).of_isClosed_subset hc hb
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  change CompactSpace (S × C)
  infer_instance

omit [NormedSpace ℝ W] [TopologicalSpace C] in
theorem nonempty [Nonempty C] (j : J) : Nonempty (Face W J C) := by
  let g : J → ℝ := fun i => if i = j then 1 else 0
  have hg (i : J) : (g i)^2 = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simp [g,h]
  refine ⟨(⟨(0,g),?_⟩,Classical.arbitrary C)⟩
  simp [hg]

end Divergence.ProjectionSphere
