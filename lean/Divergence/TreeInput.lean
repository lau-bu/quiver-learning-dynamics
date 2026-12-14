import Divergence.TreeGeneric

/-! Passing from a fixed nonroot data matrix to all data and all pivot choices. -/
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.TreeInput
open Divergence.Tree Divergence.TreeGeneric

variable {D G H T : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace T]
    (F : T → Data D G H)

/-- The inputs t control only the nonroot features, normalized root
coefficients and penalty. All three are jointly continuous on the face. -/
def allGood : Set (T × (G →L[ℝ] H) × H) :=
  {z | z.2 ∈ Good (F z.1)}

theorem open_all (hx : Continuous (fun p : T × D => (F p.1).x p.2))
    (hg : Continuous (fun p : T × D => (F p.1).g p.2))
    (hp : Continuous (fun p : T × D => (F p.1).penalty p.2)) :
    IsOpen (allGood F) := by
  let b (z : (T × (G →L[ℝ] H) × H) × D) := Tree.residual (F z.1.1) z.1.2.1 z.2
  let s (z : (T × (G →L[ℝ] H) × H) × D) := score (F z.1.1) z.1.2.1 z.2
  have f : Continuous (fun z : (T × (G →L[ℝ] H) × H) × D => (z.1.1,z.2)) := by fun_prop
  have cb : Continuous b := by
    apply (hx.comp f).add
    exact Continuous.clm_apply (by fun_prop) (hg.comp f)
  have cs : Continuous s := (cb.norm.pow 2).sub (hp.comp f)
  let B : Set ((T × (G →L[ℝ] H) × H) × D) := {z | (∀ q, s (z.1,q) ≤ s z) ∧ ⟪b z,z.1.2.2⟫ = 0}
  have cl : IsClosed B := by
    apply IsClosed.inter
    · change IsClosed {z | ∀ q, s (z.1,q) ≤ s z}
      rw [show {z : (T × (G →L[ℝ] H) × H) × D | ∀ q, s (z.1,q) ≤ s z} =
         ⋂ q, {z | s (z.1,q) ≤ s z} by ext; simp]
      exact isClosed_iInter fun q => isClosed_le (cs.comp (continuous_fst.prodMk continuous_const)) cs
    · exact isClosed_eq (cb.inner (𝕜 := ℝ) (by fun_prop)) continuous_const
  have eq : allGood F = (Prod.fst '' B)ᶜ := by
    ext z
    constructor
    · rintro h ⟨⟨w,p⟩,⟨h1,h2⟩,rfl⟩
      obtain ⟨a,ha⟩ := (maximum (F w.1) w.2.1).1
      have e : score (F w.1) w.2.1 p = best (F w.1) w.2.1 :=
        le_antisymm ((maximum (F w.1) w.2.1).2 p) ((show score (F w.1) w.2.1 a = _ from ha).ge.trans (h1 a))
      exact h p e h2
    · intro h p hp' h2
      refine h ⟨(z,p),⟨fun q => ?_,h2⟩,rfl⟩
      exact le_trans ((maximum (F z.1) z.2.1).2 q) (Eq.ge (show score (F z.1) z.2.1 p = _ from hp'))
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ cl).isOpen_compl

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ H]
    [MeasurableSpace (G →L[ℝ] H)] [BorelSpace (G →L[ℝ] H)]
    [Nontrivial H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace T] [BorelSpace T]

theorem generic_inputs (hx : Continuous (fun p : T × D => (F p.1).x p.2))
    (hg : Continuous (fun p : T × D => (F p.1).g p.2))
    (hp : Continuous (fun p : T × D => (F p.1).penalty p.2))
    (hv : ∀ t, Variations (F t)) (rho : Measure T) [SigmaFinite rho] [rho.IsOpenPosMeasure]
    (μ : Measure (G →L[ℝ] H)) [μ.IsAddHaarMeasure] (ν : Measure H) [ν.IsAddHaarMeasure] :
    IsOpen (allGood F) ∧ Dense (allGood F) ∧ (rho.prod (μ.prod ν)) (allGood F)ᶜ = 0 := by
  have ho := open_all F hx hg hp
  have ae : ∀ᵐ z ∂rho.prod (μ.prod ν), z ∈ allGood F := by
    apply (Measure.ae_prod_iff_ae_ae ho.measurableSet).mpr
    exact Eventually.of_forall fun t => ae_iff.mpr (generic (F t) (hv t) μ ν).2.2
  exact ⟨ho,Measure.dense_of_ae ae,ae_iff.mp ae⟩

theorem pivots {P Z : Type*} [Finite P] [TopologicalSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) [μ.IsOpenPosMeasure] (A : P → Set Z)
    (h : ∀ p, IsOpen (A p) ∧ μ (A p)ᶜ = 0) :
    IsOpen (⋂ p, A p) ∧ Dense (⋂ p, A p) ∧ μ (⋂ p, A p)ᶜ = 0 := by
  have ae : ∀ᵐ z ∂μ, z ∈ ⋂ p, A p := by
    simp only [mem_iInter,ae_all_iff]
    exact fun p => ae_iff.mpr (h p).2
  exact ⟨isOpen_iInter_of_finite fun p => (h p).1,Measure.dense_of_ae ae,ae_iff.mp ae⟩

end Divergence.TreeInput
