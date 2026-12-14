import Divergence.GlobalODE

/-! Two applications of continuation. On an invariant set covered by
translates of a compact set, the lifted flow is defined for every real
time. For ordinary Euclidean descent, the loss lower bound gives the
finite-horizon bound directly through energy dissipation. -/

open Set Filter Topology
noncomputable section
namespace Divergence.PeriodicFlow
open GlobalODE

section Lift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K S : Set E} {v : E → E} {x : E}

/-- Invariance under the field and its negative lets us solve forward
from the initial state in either time direction. -/
def Invariant (v : E → E) (S : Set E) : Prop :=
  ∀ (b : ℝ) (x : E), x ∈ S → ∀ (t : ℝ), 0 ≤ t → ∀ α,
    Sol (fun y => b • v y) x t α → α t ∈ S

private theorem ray (hv : ContDiff ℝ 1 v) (hk : IsCompact K)
    (cover : ∀ y ∈ S, Covered v K y) (inv : Invariant v S)
    (hx : x ∈ S) (b : ℝ) :
    ∃ θ : ℝ → E, θ 0 = x ∧
      ∀ t ≥ (0:ℝ), θ t ∈ S ∧ HasDerivAt θ (b • v (θ t)) t := by
  have bd : BoundedModulo (fun y => b • v y) x := by
    intro T _
    refine ⟨K,hk,?_⟩
    intro s hs θ sol
    obtain ⟨p,hp,per⟩ := cover _ (inv b x hx s hs.1 θ sol)
    exact ⟨p,hp,fun y => congrArg (fun u => b • u) (per y)⟩
  obtain ⟨θ,h0,h,_⟩ := forward (contDiff_const.smul hv) bd
  exact ⟨θ,h0,fun t ht => ⟨inv b x hx t ht θ ⟨h0,fun s hs => h s hs.1⟩,h t ht⟩⟩

/-- A vector field periodic in the unbounded directions on S admits a
global lift through each point of S. No boundedness of the lifted angle
coordinates is assumed. -/
theorem complete (hv : ContDiff ℝ 1 v) (hk : IsCompact K)
    (cover : ∀ y ∈ S, Covered v K y) (inv : Invariant v S) (hx : x ∈ S) :
    ∃ θ : ℝ → E, θ 0 = x ∧ (∀ t, θ t ∈ S) ∧ ∀ t, HasDerivAt θ (v (θ t)) t := by
  obtain ⟨f,hf,df⟩ := ray hv hk cover inv hx 1
  obtain ⟨g,hg,dg⟩ := ray hv hk cover inv hx (-1)
  let θ := fun t : ℝ => if 0 ≤ t then f t else g (-t)
  have right : EqOn θ f (Ici 0) := fun _ ht => if_pos ht
  have left : EqOn θ (fun t => g (-t)) (Iic 0) := by
    intro t ht
    rcases (show t ≤ 0 from ht).eq_or_lt with rfl|h
    · simp [θ,hf,hg]
    · exact if_neg h.not_ge
  have dr (t) (ht : 0 ≤ t) : HasDerivAt f (v (θ t)) t := by
    rw [right ht]
    simpa only [one_smul] using (df t ht).2
  have dl (t) (ht : t ≤ 0) : HasDerivAt (fun u => g (-u)) (v (θ t)) t := by
    rw [left ht]
    simpa only [neg_one_smul,neg_neg,Function.comp_def] using!
      (dg (-t) (neg_nonneg.mpr ht)).2.scomp t (hasDerivAt_id' t).neg
  refine ⟨θ,(right self_mem_Ici).trans hf,?_,?_⟩
  · intro t
    rcases le_total 0 t with h|h
    · rw [right h]
      exact (df _ h).1
    · rw [left h]
      exact (dg _ (neg_nonneg.mpr h)).1
  · intro t
    rcases lt_trichotomy t 0 with h|h|h
    · exact (dl t h.le).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iic_mem_nhds h) left)
    · subst t
      have a : HasDerivWithinAt θ (v (θ 0)) (Iic 0) 0 :=
        (dl 0 le_rfl).hasDerivWithinAt.congr left (left self_mem_Iic)
      have b : HasDerivWithinAt θ (v (θ 0)) (Ici 0) 0 :=
        (dr 0 le_rfl).hasDerivWithinAt.congr right (right self_mem_Ici)
      simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using a.union b
    · exact (dr t h.le).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ici_mem_nhds h) right)

end Lift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [ProperSpace E]

/-- Every twice continuously differentiable bounded-below loss admits
a unique forward gradient flow. The endpoint bound is the square root
of the horizon times the available decrease in loss. -/
theorem gradient_global {L : E → ℝ} (hl : ContDiff ℝ 2 L)
    (hb : BddBelow (range L)) (x : E) :
    ∃ θ : ℝ → E, θ 0 = x ∧
      (∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient L (θ t)) t) ∧
      ∀ (α : ℝ → E) (T : ℝ), α 0 = x →
        (∀ r ∈ Icc 0 T, HasDerivAt α (-gradient L (α r)) r) → EqOn θ α (Icc 0 T) := by
  obtain ⟨b,hb⟩ := hb
  have hv : ContDiff ℝ 1 (gradient L) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hl.fderiv_right (by decide))
  have bound : BoundedModulo (fun y => -gradient L y) x := by
    intro T ht
    refine ⟨Metric.closedBall x (Real.sqrt (T*(L x-b))),isCompact_closedBall _ _,?_⟩
    rintro t ⟨ts,tt⟩ θ ⟨h0,hθ⟩
    refine ⟨0,?_,by simp⟩
    rw [sub_zero,Metric.mem_closedBall,dist_eq_norm]
    have le : ‖θ t - x‖^2 ≤ t * (L x - L (θ t)) := by
      simpa only [h0,sub_zero] using Flow.displacement_sq_le
        (fun u => (hl.differentiable (by decide) u).hasGradientAt) ts hθ
    apply Real.le_sqrt_of_sq_le
    exact le.trans ((mul_le_mul_of_nonneg_left
      (sub_le_sub_left (hb (mem_range_self (θ t))) _) ts).trans
      (mul_le_mul_of_nonneg_right tt (sub_nonneg.mpr (hb (mem_range_self x)))))
  obtain ⟨θ,h0,sol,unique⟩ := forward hv.neg bound
  exact ⟨θ,h0,sol,fun _ T a b => unique _ T ⟨a,b⟩⟩

end Divergence.PeriodicFlow
