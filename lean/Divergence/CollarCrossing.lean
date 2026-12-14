import Divergence.CollarGeometry

/-! Finite-time crossing by the compact gradient flow.
The normalized positive flow uses height s as parameter. A local clock
changes s to physical time via dt/ds = 1/‖grad F‖². We concatenate
local identities along the segment down to the face, using uniqueness
in the form of the flow action law. -/
open Set Filter Topology
noncomputable section
namespace Divergence.CollarCrossing
open Divergence.CollarGeometry
variable {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M]
  {F : M → ℝ} {η : Y → M} {A : LocalChart F η} {φ : M → ℝ → M}

/-- Standard local reparametrization for the complete negative gradient
flow φ and the normalized positive flow Ψ. Only local agreement is
assumed. The rate is the squared gradient norm along Ψ. -/
structure Clock (A : LocalChart F η) (φ : M → ℝ → M) where
  time : Y → ℝ → ℝ
  rate : Y → ℝ → ℝ
  positive : ∀ y t, (y,t) ∈ A.U → 0 < rate y t
  derivative : ∀ y t, (y,t) ∈ A.U → HasDerivAt (time y) (rate y t)⁻¹ t
  identity : ∀ z, φ z 0 = z
  action : ∀ z t u, φ (φ z t) u = φ z (t + u)
  localTime : ∀ y t, (y,t) ∈ A.U →
    ∀ᶠ u in 𝓝 t, φ (A.Ψ (y,t)) (time y t - time y u) = A.Ψ (y,u)

variable (K : Clock A φ) {y : Y} {s b : ℝ}

/-- Agreement along each full segment in the chart domain. -/
theorem segment (hs : 0 ≤ s) (hu : ∀ t ∈ Icc 0 s, (y,t) ∈ A.U) :
    φ (A.Ψ (y,s)) (K.time y s - K.time y 0) = η y := by
  let R := fun t u => φ (A.Ψ (y,t)) (K.time y t - K.time y u) = A.Ψ (y,u)
  have h : R s 0 := by
    apply isPreconnected_Icc.induction₂ R _ _ _ (right_mem_Icc.mpr hs) (left_mem_Icc.mpr hs)
    · exact fun t ht => (K.localTime y t (hu t ht)).filter_mono nhdsWithin_le_nhds
    · intro t u v _ _ _ htu huv
      unfold R at *
      rw [← huv, ← htu, K.action]
      ring_nf
    · intro t u _ _ htu
      unfold R at *
      rw [← htu,K.action,show K.time y t - K.time y u + (K.time y u - K.time y t) = 0 by ring,
        K.identity]
  exact h.trans (A.base y)

/-- A positive hitting time T, with the physical time τ along the
transverse curve through the face decreasing strictly at zero. -/
def Crosses (A : LocalChart F η) (φ : M → ℝ → M) (z : M) : Prop :=
  ∃ (y : Y) (T : ℝ), 0 < T ∧ φ z T = η y ∧ (y,0) ∈ A.U ∧
    ∃ (τ : ℝ → ℝ) (v : ℝ), τ 0 = T ∧ v < 0 ∧ HasDerivAt τ v 0 ∧
      ∀ᶠ r in 𝓝 0, 0 < τ r ∧ φ z (τ r) = A.Ψ (y,r)

include K in
theorem crosses (hs : 0 < s) (hp : (y,s) ∈ band F η b)
    (hb : band F η b ⊆ A.U) : Crosses A φ (A.Ψ (y,s)) := by
  have hu : ∀ t ∈ Icc 0 s, (y,t) ∈ A.U := fun t ht =>
    hb ⟨ht.1,(add_le_add_right ht.2 (F (η y))).trans hp.2⟩
  have hh := hu 0 (left_mem_Icc.mpr hs.le)
  have hmono : StrictMonoOn (K.time y) (Icc 0 s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 s)
      (fun t ht => (K.derivative y t (hu t ht)).continuousAt.continuousWithinAt) ?_
    intro t ht
    have h := hu t (interior_subset ht)
    rw [(K.derivative y t h).deriv]
    exact inv_pos.mpr (K.positive y t h)
  let T := K.time y s - K.time y 0
  have ht : 0 < T := sub_pos.mpr
    (hmono (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs)
  let τ := fun r => K.time y s - K.time y r
  have hd : HasDerivAt τ (-(K.rate y 0)⁻¹) 0 :=
    (K.derivative y 0 hh).const_sub _
  have hseg := segment K hs.le hu
  refine ⟨y,T,ht,hseg,hh,τ,_,rfl,neg_neg_of_pos (inv_pos.mpr (K.positive y 0 hh)),hd,?_⟩
  filter_upwards [K.localTime y 0 hh,hd.continuousAt.eventually (lt_mem_nhds ht)]
    with r hr hr'
  refine ⟨hr',?_⟩
  change φ (A.Ψ (y,s)) (K.time y s - K.time y r) = _
  rw [← hr, A.base, ← hseg, K.action]
  ring_nf

end Divergence.CollarCrossing
