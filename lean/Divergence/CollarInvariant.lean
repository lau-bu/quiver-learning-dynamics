import Divergence.CollarGeometry

/-! Euclidean descent cannot exit the compact image: the omitted face
excludes its lower side, while the upper side is an objective sublevel.
We use the full closed cap, including its top level. -/
open Set Filter Topology
noncomputable section
namespace Divergence.CollarInvariant
open Divergence.CollarGeometry
variable {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M]
  {F : M → ℝ} {η : Y → M} {A : LocalChart F η} {b : ℝ}

def Descent (F : M → ℝ) (z : M) : Prop :=
  ∃ c : ℝ → M, c 0 = z ∧ ContinuousAt c 0 ∧ HasDerivAt (F ∘ c) (-1) 0 ∧
    ∀ᶠ t in 𝓝[>] 0, F (c t) < F z

/-- Reversing the normalized flow gives exact loss reduction t for
all sufficiently small t, including at points of the omitted face. -/
theorem descent {p : Y × ℝ} (hp : p ∈ A.U) :
    ContinuousAt (fun t => A.Ψ (p.1,p.2 - t)) 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), F (A.Ψ (p.1,p.2-t)) = F (A.Ψ p) - t := by
  let r : ℝ → Y × ℝ := fun t => (p.1,p.2-t)
  have hr : r 0 = p := by simp [r]
  have hc : ContinuousAt r 0 := continuousAt_const.prodMk (continuousAt_const.sub continuousAt_id)
  have hu : A.U ∈ 𝓝 (r 0) := A.domain.mem_nhds (hr.symm ▸ hp)
  refine ⟨(A.cont.continuousAt hu).comp hc,?_⟩
  filter_upwards [hc.eventually hu] with t ht
  change F (A.Ψ (r t)) = _
  rw [A.level _ ht,A.level _ hp]
  dsimp [r]
  ring

theorem along {E : Type*} (L : E → ℝ) (c : ℝ → E) (a : ℝ)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), L (c t) = a - t) :
    HasDerivAt (L ∘ c) (-1) 0 :=
  ((hasDerivAt_id' (0:ℝ)).const_sub a).congr_of_eventuallyEq h

theorem strict (hb : band F η b ⊆ A.U) {z : M} (hz : z ∈ cap A b) : Descent F z := by
  obtain ⟨p,hp,rfl⟩ := hz
  obtain ⟨hc,hl⟩ := descent (hb hp)
  refine ⟨_,by simp,hc,along F _ _ hl,?_⟩
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  rw [ht]
  exact sub_lt_self _ hp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {χ : E → M}

/-- Local chart properties used below. The lift is the inverse chart
applied to a short segment of the smooth normalized gradient curve. -/
structure Coordinates (A : LocalChart F η) (χ : E → M) : Prop where
  continuous : Continuous χ
  dense : DenseRange χ
  misses : ∀ x y, χ x ≠ η y
  lift : ∀ x p, p ∈ A.U → χ x = A.Ψ p →
    ∃ c : ℝ → E, c 0 = x ∧ DifferentiableAt ℝ c 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), χ (c t) = A.Ψ (p.1,p.2-t)

def region (A : LocalChart F η) (χ : E → M) (b : ℝ) : Set E := χ ⁻¹' cap A b

variable (C : Coordinates A χ)

include C in
theorem interior_region (hne : ∃ y, F (η y) < b) (hb : band F η b ⊆ A.U) :
    (interior (region A χ b)).Nonempty := by
  obtain ⟨x,hx⟩ := C.dense.exists_mem_open isOpen_interior (interior_cap A hne hb)
  exact ⟨x, interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage C.continuous) hx⟩

include C in
theorem positive {x : E} {p : Y × ℝ} (hp : p ∈ band F η b) (h : χ x = A.Ψ p) :
    0 < p.2 := by
  refine lt_of_le_of_ne hp.1 (fun h0 => C.misses x p.1 ?_)
  exact h.trans (by simpa only [h0,Prod.mk.eta] using A.base p.1)

include C in
theorem regular [CompleteSpace E] (hL : Differentiable ℝ (F ∘ χ))
    (hb : band F η b ⊆ A.U) {x : E} (hx : x ∈ region A χ b) :
    gradient (F ∘ χ) x ≠ 0 := by
  obtain ⟨p,hp,hpx⟩ := hx
  obtain ⟨c,hc,hd,hcurve⟩ := C.lift x p (hb hp) hpx.symm
  have ha : HasDerivAt ((F ∘ χ) ∘ c) (-1) 0 := by
    refine along _ _ (F (A.Ψ p)) ?_
    filter_upwards [hcurve,(descent (hb hp)).2] with t ht ht'
    exact (congrArg F ht).trans ht'
  intro hn
  have h := (hL (c 0)).hasGradientAt.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
  have heq := ha.unique h
  rw [hc,hn] at heq
  simp at heq

include C in
/-- In the Euclidean chart every point of the cap has positive height.
Consequently, nearby points below the upper energy level stay inside. -/
theorem nearby (hb : band F η b ⊆ A.U) {x : E} (hx : x ∈ region A χ b) :
    ∀ᶠ z in 𝓝 x, (F ∘ χ) z ≤ b → z ∈ region A χ b := by
  obtain ⟨p,hp,hpx⟩ := hx
  let V := A.U ∩ {p : Y × ℝ | 0 < p.2}
  have hop : IsOpen V := A.domain.inter (isOpen_lt continuous_const continuous_snd)
  have ho := A.localOpen V hop inter_subset_left
  have hx' : χ x ∈ A.Ψ '' V := ⟨p,⟨hb hp,positive C hp hpx.symm⟩,hpx⟩
  filter_upwards [C.continuous.continuousAt.eventually (ho.mem_nhds hx')] with z hz
  obtain ⟨q,hq,he⟩ := hz
  intro hl
  exact ⟨q,⟨hq.2.le,by rw [← A.level _ hq.1,he]; exact hl⟩,he⟩

variable [T2Space M] [CompactSpace Y] [Nonempty Y]

include C in
theorem closed (hb : band F η b ⊆ A.U) : IsClosed (region A χ b) :=
  (compact_cap A hb).isClosed.preimage C.continuous

include C in
theorem invariant [CompleteSpace E] (hL : Differentiable ℝ (F ∘ χ))
    (hb : band F η b ⊆ A.U) :
    Flow.ForwardInvariant (region A χ b) (fun x => -gradient (F ∘ χ) x) := by
  intro α T hT h0 ha
  have hstart : (F ∘ χ) (α 0) ≤ b := by
    obtain ⟨p,hp,he⟩ := h0
    rw [Function.comp_apply,← he,A.level _ (hb hp)]
    exact hp.2
  have hlevel : ∀ t ∈ Icc 0 T, (F ∘ χ) (α t) ≤ b := by
    intro t ht
    exact Flow.sublevel_forward_invariant hL b α t ht.1 hstart
      (fun r hr => ha r ⟨hr.1,hr.2.trans ht.2⟩)
  have hc : ContinuousOn α (Icc 0 T) := fun t ht =>
    (ha t ht).continuousAt.continuousWithinAt
  refine Inward.stay (P := fun t => α t ∈ region A χ b) h0
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (closed C hb)) ?_ T (right_mem_Icc.mpr hT)
  intro t ht h
  have hn := (ha t ⟨ht.1,ht.2.le⟩).continuousAt.eventually (nearby C hb h)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with u hu htu huT
  exact hu (hlevel u ⟨ht.1.trans htu,le_of_lt huT⟩)

end Divergence.CollarInvariant
