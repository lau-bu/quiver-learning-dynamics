import Divergence.ProjectionSlice

/-! Removing the conditioning on the first projected columns and scale.
The auxiliary variable X includes both P and the common variance c².
The two vector factors consist respectively of the independent face
covariances and the unused column. The joint law can couple all three. -/
open Set Filter Topology MeasureTheory
noncomputable section
namespace Divergence.ProjectionFamily
open Divergence.ProjectionEnvelope Divergence.ProjectionFace Divergence.ProjectionSlice

variable {I J D X : Type} [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
  [TopologicalSpace X] [TopologicalSpace D]

abbrev Sample (X I J : Type) [LinearOrder J] :=
  X × (Slot I J → ℝ) × (I ⊕ J → ℝ)

/-- The unit root path vector v=(u,γ) and the term b independent of
the free projected covariance coordinates. At γ=0, inserting a root
coordinate t rescales the child arrows by √(1−t²). -/
structure Family (X D I J : Type) [TopologicalSpace X] [TopologicalSpace D]
    [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J] where
  v : D → I ⊕ J → ℝ
  b : X → D → ℝ
  j : J
  hv : Continuous v
  hb : Continuous (fun p : X × D => b p.1 p.2)
  unit : ∀ s, ∑ i, v s i ^ 2 = 1
  insert : ∀ x s, (∀ k, v s (.inr k) = 0) →
    ∃ p : ℝ → D, p 0 = s ∧
      (∀ᶠ t in 𝓝 0, b x (p t) = (1 - t * t) * b x s) ∧
      (∀ i, ∀ᶠ t in 𝓝 0, v (p t) i =
        Real.sqrt (1 - t * t) * v s i + t * (if i = .inr j then 1 else 0))

variable (B : Family X D I J)

def gain (a : Sample X I J) (s : D) :=
  score (B.b a.1) (fun r => linear (B.v r)) a.2.1 s

def mixed (a : Sample X I J) (s : D) := B.v s ⬝ᵥ a.2.2

def Good : Set (Sample X I J) :=
  {a | ∀ s, (∀ t, gain B a t ≤ gain B a s) → 2 * mixed B a s ≠ 0}

theorem continuous_gain :
    Continuous (fun p : Sample X I J × D => gain B p.1 p.2) := by
  have h := continuous_linear.comp B.hv
  exact (B.hb.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add
    ((h.comp continuous_snd).clm_apply (continuous_fst.comp (continuous_snd.comp continuous_fst)))

variable [CompactSpace D]

/-- The bad event is a projection along a compact factor. Writing the
maximality condition as closed inequalities avoids selecting optimizers. -/
theorem open_good : IsOpen (Good B) := by
  let bad : Set (Sample X I J × D) := {p |
    (∀ t, gain B p.1 t ≤ gain B p.1 p.2) ∧ 2 * mixed B p.1 p.2 = 0}
  have cl : IsClosed bad := by
    have h0 : IsClosed {p : Sample X I J × D | ∀ t, gain B p.1 t ≤ gain B p.1 p.2} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun t => isClosed_le ((continuous_gain B).comp
        (continuous_fst.prodMk (continuous_const (y := t)))) (continuous_gain B))
    have hv := B.hv
    have hm : Continuous (fun p : Sample X I J × D => 2 * mixed B p.1 p.2) := by
      unfold mixed dotProduct
      fun_prop
    exact h0.inter (isClosed_eq hm continuous_const)
  have he : Good B = (Prod.fst '' bad)ᶜ := by
    ext a
    constructor
    · rintro ha ⟨⟨p,s⟩,⟨hs,hn⟩,rfl⟩
      exact ha s hs hn
    · intro ha s hs hn
      exact ha ⟨(a,s),⟨hs,hn⟩,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace bad cl).isOpen_compl

variable [Nonempty D] [MeasurableSpace X] [BorelSpace X]

/-- Simultaneous transversality without conditioning on the first
columns or on the scale. The reference measure on X is arbitrary. -/
theorem generic (ν : Measure X) (μ : Measure (Sample X I J))
    (hμ : μ ≪ ν.prod (volume.prod volume)) : ∀ᵐ a ∂μ, a ∈ Good B := by
  apply Eventually.filter_mono (Measure.ae_mono' hμ)
  apply (Measure.ae_prod_iff_ae_ae (open_good B).measurableSet).mpr
  apply Eventually.of_forall
  intro x
  have hb : Continuous (B.b x) := B.hb.comp (continuous_const.prodMk continuous_id)
  have hL : Continuous (fun s => linear (B.v s)) := continuous_linear.comp B.hv
  filter_upwards [transversality hb B.hv B.unit B.j (B.insert x) (volume.prod volume)
    Measure.AbsolutelyContinuous.rfl] with p hp
  intro s hs
  obtain ⟨⟨r,hr⟩,hh⟩ := maximum hb hL p.1
  have hmax := (hh s).antisymm (hr.ge.trans (hs r))
  have h := hp s hmax 0
  rw [(derivative _ _ _).deriv] at h
  exact h

end Divergence.ProjectionFamily
