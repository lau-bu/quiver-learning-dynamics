import Divergence.Tree

/-! Generic nonvanishing of the normal derivative at every optimizer.
The nonroot observations are held fixed in this module. -/
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.TreeGeneric
open Divergence.Tree

variable {D G H : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (F : Data D G H)

def Good (F : Data D G H) : Set ((G →L[ℝ] H) × H) :=
  {a | ∀ p, wins F a.1 p → ⟪F.x p + a.1 (F.g p),a.2⟫ ≠ 0}

theorem open_good : IsOpen (Good F) := by
  let bad : Set (((G →L[ℝ] H) × H) × D) :=
    {q | score F q.1.1 q.2 = best F q.1.1 ∧ ⟪Tree.residual F q.1.1 q.2,q.1.2⟫ = 0}
  have h : IsClosed bad := by
    have h1 : Continuous (fun p : ((G →L[ℝ] H) × H) × D => score F p.1.1 p.2) := (continuous_score F).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have x := F.cx
    have g := F.cg
    have h2 : Continuous (fun p : ((G →L[ℝ] H) × H) × D =>
        ⟪Tree.residual F p.1.1 p.2,p.1.2⟫) := by unfold Tree.residual; fun_prop
    exact (isClosed_eq h1 ((continuous_best F).comp (continuous_fst.comp continuous_fst))).inter
      (isClosed_eq h2 continuous_const)
  have he : Good F = (Prod.fst '' bad)ᶜ := by
    ext a
    constructor
    · rintro hp ⟨⟨b,p⟩,⟨hw,hh⟩,rfl⟩
      exact hp _ hw hh
    · intro h p hp hh
      exact h ⟨(a,p),⟨hp,hh⟩,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ h).isOpen_compl

/-- The face contains a unit pure framing and admits all first-order
variations of γ at γ=0. Scaling the other entries by √(1−‖γ‖²)
has zero derivative there. -/
structure Variations (F : Data D G H) : Prop where
  pure : ∃ p, F.g p ≠ 0 ∧ F.x p = 0 ∧ F.penalty p = 0
  move : ∀ p, F.g p = 0 → ∀ v : G, ∃ c : ℝ → D, c 0 = p ∧
    HasDerivAt (fun t => F.g (c t)) v 0 ∧ HasDerivAt (fun t => F.x (c t)) 0 0 ∧
    HasDerivAt (fun t => F.penalty (c t)) 0 0

theorem stationarity (V : Variations F) (A : G →L[ℝ] H) (p : D)
    (hp : wins F A p) (hg : F.g p = 0) (v : G) : ⟪F.x p,A v⟫ = 0 := by
  obtain ⟨c,e,dg,dx,dr⟩ := V.move p hg v
  have d : HasDerivAt (fun t => Tree.residual F A (c t)) (A v) 0 := by
    simpa only [zero_add,Function.comp_def,Tree.residual] using
      dx.fun_add (A.hasFDerivAt.comp_hasDerivAt 0 dg)
  have h : IsLocalMax (fun t => score F A (c t)) 0 := by
    apply Eventually.of_forall
    intro t
    change score F A (c t) ≤ score F A (c 0)
    rw [e,show score F A p = _ from hp]
    exact (maximum F A).2 _
  have deri := (d.inner ℝ d).fun_sub dr
  simp only [real_inner_self_eq_norm_sq,e,sub_zero] at deri
  have h0 := h.hasDerivAt_eq_zero deri
  simp only [Tree.residual,hg,map_zero,add_zero,real_inner_comm (F.x p)] at h0
  linarith

private theorem outside_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : E →L[ℝ] ℝ) (v : E) (h : f v ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  have hn : LinearMap.ker f.toLinearMap ≠ ⊤ := by
    intro eq
    apply h
    change v ∈ LinearMap.ker f.toLinearMap
    rw [eq]
    exact Submodule.mem_top
  rw [ae_iff]
  simp only [not_not]
  exact μ.addHaar_submodule _ hn

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ H]
    [MeasurableSpace (G →L[ℝ] H)] [BorelSpace (G →L[ℝ] H)]
    [Nontrivial H] [MeasurableSpace H] [BorelSpace H]

omit [Nontrivial H] [MeasurableSpace H] [BorelSpace H] [CompactSpace D] [Nonempty D] in
private theorem transverse (μ : Measure (G →L[ℝ] H)) [μ.IsAddHaarMeasure]
    {v : G} {x : H} (hv : v ≠ 0) (hx : x ≠ 0) : ∀ᵐ A ∂μ, ⟪x,A v⟫ ≠ 0 := by
  let W : G →L[ℝ] H := (innerSL ℝ v).smulRight x
  let f : (G →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ x).comp
    (ContinuousLinearMap.apply ℝ H v)
  refine outside_kernel μ f W ?_
  change ⟪x,⟪v,v⟫ • x⟫ ≠ 0
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

omit [MeasurableSpace H] [BorelSpace H] in
/-- For fixed nonroot data one fixed witness suffices to rule out all
maximizers in the zero slice, outside a single null hyperplane. -/
theorem visible (V : Variations F) (μ : Measure (G →L[ℝ] H)) [μ.IsAddHaarMeasure] :
    ∀ᵐ A ∂μ, ∀ p, wins F A p → Tree.residual F A p ≠ 0 ∧ F.g p ≠ 0 := by
  obtain ⟨u,hu,hx,hp⟩ := V.pure
  obtain ⟨x,hx'⟩ := exists_ne (0 : H)
  have pos : ∀ᵐ A ∂μ, 0 < best F A := by
    filter_upwards [transverse μ hu hx'] with A hA
    have hne : A (F.g u) ≠ 0 := fun h => hA (by rw [h,inner_zero_right])
    apply lt_of_lt_of_le _ ((maximum F A).2 u)
    simpa [score,Tree.residual,hx,hp] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have nn (A) (hA : 0 < best F A) (p) (hw : wins F A p) : Tree.residual F A p ≠ 0 := by
    intro h
    rw [← show score F A p = _ from hw,score,h,norm_zero] at hA
    linarith [F.nonneg p]
  by_cases h : ∃ (B : G →L[ℝ] H) (p : D), 0 < best F B ∧ wins F B p ∧ F.g p = 0
  · obtain ⟨B,p,hB,hw,hg⟩ := h
    have hn : F.x p ≠ 0 := by simpa [Tree.residual,hg] using nn B hB p hw
    filter_upwards [pos,transverse μ hu hn] with A ha hA
    intro q hq
    refine ⟨nn A ha q hq,fun hzero => hA (stationarity F V A p ?_ hg _)⟩
    have e (Z : G →L[ℝ] H) (d : D) (hz : F.g d = 0) :
        score F Z d = ‖F.x d‖^2 - F.penalty d := by simp [score,Tree.residual,hz]
    have l := (maximum F B).2 q
    rw [← show score F B p = _ from hw,e _ q hzero,e _ p hg] at l
    exact le_antisymm ((maximum F A).2 p) (by
      rw [← show score F A q = _ from hq,e _ q hzero,e _ p hg]; exact l)
  · filter_upwards [pos] with A hA
    exact fun q hq => ⟨nn A hA q hq,fun h' => h ⟨A,q,hA,hq,h'⟩⟩

/-- The free columns determine a common nonzero line. An independent
last column is transverse at every maximizer outside one null set. -/
theorem generic (V : Variations F) (μ : Measure (G →L[ℝ] H)) [μ.IsAddHaarMeasure]
    (ν : Measure H) [ν.IsAddHaarMeasure] :
    IsOpen (Good F) ∧ Dense (Good F) ∧ (μ.prod ν) (Good F)ᶜ = 0 := by
  obtain ⟨C,f,hf,he⟩ := envelope F
  have ae : ∀ᵐ z ∂μ.prod ν, z ∈ Good F := by
    apply (Measure.ae_prod_iff_ae_ae (open_good F).measurableSet).mpr
    filter_upwards [visible F V μ,hf.ae_differentiableAt (μ := μ)] with A ha hd
    have db : DifferentiableAt ℝ (best F) A := by
      rw [funext he]
      exact (hd.pow 2).sub_const _
    obtain ⟨p,hp⟩ := (maximum F A).1
    obtain ⟨hn,hg⟩ := ha p hp
    have hne : ⟪Tree.residual F A p,Tree.residual F A p⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
    filter_upwards [outside_kernel ν (innerSL ℝ (Tree.residual F A p)) _ hne] with h hh
    intro q hq hzero
    let W := (innerSL ℝ (F.g p)).smulRight h
    have eq := common F db hp hq W
    change ⟪Tree.residual F A p,⟪F.g p,F.g p⟫ • h⟫ = ⟪Tree.residual F A q,⟪F.g p,F.g q⟫ • h⟫ at eq
    change ⟪Tree.residual F A q,h⟫ = 0 at hzero
    rw [real_inner_smul_right,real_inner_smul_right,hzero,mul_zero,real_inner_self_eq_norm_sq] at eq
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hg)) hh eq
  exact ⟨open_good F,Measure.dense_of_ae ae,ae_iff.mp ae⟩

end Divergence.TreeGeneric
