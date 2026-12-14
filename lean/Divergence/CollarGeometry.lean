import Divergence.Inward

/-! A compact one-sided neighborhood of the minimizing part of a face.

Here Y is the face, M the model manifold, η its inclusion, and Ψ the
positive gradient flow normalized to increase the objective at rate one.
The standard local flow and inverse function theorems supply the data
in LocalChart near the minimizing pairs. Neither a global tubular
neighborhood nor injectivity across different local patches is needed. -/
open Set Filter Topology
noncomputable section
namespace Divergence.CollarGeometry

variable {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M]
  {F : M → ℝ} {η : Y → M}

structure LocalChart (F : M → ℝ) (η : Y → M) where
  Ψ : Y × ℝ → M
  U : Set (Y × ℝ)
  base : ∀ y, Ψ (y,0) = η y
  continuous : Continuous (F ∘ η)
  domain : IsOpen U
  contains : ∀ y, (∀ z, F (η y) ≤ F (η z)) → (y,0) ∈ U
  cont : ContinuousOn Ψ U
  localOpen : ∀ V, IsOpen V → V ⊆ U → IsOpen (Ψ '' V)
  level : ∀ p ∈ U, F (Ψ p) = F (η p.1) + p.2

def band (F : M → ℝ) (η : Y → M) (b : ℝ) : Set (Y × ℝ) :=
  {p | 0 ≤ p.2 ∧ F (η p.1) + p.2 ≤ b}

variable (A : LocalChart F η) {b : ℝ}

def cap (b : ℝ) := A.Ψ '' band F η b

include A in
theorem height : Continuous (fun p : Y × ℝ => F (η p.1) + p.2) :=
  (A.continuous.comp continuous_fst).add continuous_snd

variable [CompactSpace Y] [Nonempty Y]

include A in
theorem compact_band (b : ℝ) : IsCompact (band F η b) := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty A.continuous.continuousOn
  have eq : band F η b = (univ ×ˢ Icc 0 (b - F (η y))) ∩
      {p : Y × ℝ | F (η p.1) + p.2 ≤ b} := by
    ext p
    change (0 ≤ p.2 ∧ F (η p.1) + p.2 ≤ b) ↔
      ((p.1 ∈ univ ∧ 0 ≤ p.2 ∧ p.2 ≤ b - F (η y)) ∧ F (η p.1) + p.2 ≤ b)
    have h : F (η y) ≤ F (η p.1) := hy (mem_univ p.1)
    exact ⟨fun h' => ⟨⟨trivial,h'.1,by linarith [h'.2]⟩,h'.2⟩,
      fun h' => ⟨h'.1.2.1,h'.2⟩⟩
  rw [eq]
  exact (isCompact_univ.prod isCompact_Icc).inter_right (isClosed_le (height A) continuous_const)

/-- The complement of the valid chart domain has an energy gap above
the face minimum in the half-cylinder of height one above that minimum. -/
theorem small_band :
    ∃ b, (∃ y, F (η y) < b) ∧ band F η b ⊆ A.U := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty A.continuous.continuousOn
  let m := F (η y)
  have hlo : ∀ z, m ≤ F (η z) := fun z => hy (mem_univ z)
  by_cases h : band F η (m + 1) ⊆ A.U
  · exact ⟨m+1,⟨y,lt_add_one m⟩,h⟩
  obtain ⟨p,hp,hmin⟩ := ((compact_band A (m+1)).diff A.domain).exists_isMinOn
    (not_subset.mp h |>.imp fun _ hp => hp) (height A).continuousOn
  have hp0 : 0 ≤ p.2 := hp.1.1
  have hp1 : F (η p.1) + p.2 ≤ m + 1 := hp.1.2
  have hgap : m < F (η p.1) + p.2 := by
    by_contra! hn
    have h0 : p.2 = 0 := by linarith [hlo p.1]
    have hU := A.contains p.1 (fun z => by linarith [hlo z])
    exact hp.2 (by simpa only [← h0,Prod.mk.eta] using hU)
  obtain ⟨b,hb,hb'⟩ := exists_between hgap
  refine ⟨b,⟨y,hb⟩,fun q hq => ?_⟩
  by_contra hn
  have hq' : q ∈ band F η (m+1) := ⟨hq.1,hq.2.trans (hb'.le.trans hp1)⟩
  exact hb'.not_ge ((hmin (show q ∈ band F η (m+1) \ A.U from ⟨hq',hn⟩)).trans hq.2)

theorem compact_cap (hb : band F η b ⊆ A.U) : IsCompact (cap A b) :=
  (compact_band A b).image_of_continuousOn (A.cont.mono hb)

omit [Nonempty Y] [CompactSpace Y] in
theorem interior_cap (hne : ∃ y, F (η y) < b) (hb : band F η b ⊆ A.U) :
    (interior (cap A b)).Nonempty := by
  let V := {p : Y × ℝ | 0 < p.2} ∩ {p : Y × ℝ | F (η p.1) + p.2 < b}
  have ho : IsOpen V := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (height A) continuous_const)
  have hi : V ⊆ band F η b := fun _ h => ⟨h.1.le,h.2.le⟩
  have hop := A.localOpen V ho (hi.trans hb)
  obtain ⟨y,hy⟩ := hne
  let p := (y,(b - F (η y)) / 2)
  have hp : p ∈ V := ⟨show 0 < (b-F (η y))/2 by linarith,
    show F (η y) + (b-F (η y))/2 < b by linarith⟩
  exact ⟨A.Ψ p,interior_maximal (image_mono hi) hop (mem_image_of_mem _ hp)⟩

end Divergence.CollarGeometry
