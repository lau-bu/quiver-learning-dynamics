import Divergence.EnlargedRegion

/-! Invariance for the exact strict region, via one closed invariant
set for each initial point. No common unit margin is required. -/
open Set Filter Topology
noncomputable section
namespace Divergence.EnlargedInvariant
open Tube EnlargedGeometry EnlargedRegion
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {J ι : Type*} [Fintype J] [Fintype ι]
    {m : Model E U J ι} {d c K δ : ℝ} {g : J → E → ℝ} {x y : E}
    (e : EnlargedRegion.Estimates m d c K g) (h : Cut d c K δ)
    [Nonempty J]

include e h

theorem contained (hx : x ∈ V m d δ) (hy : y ∈ S m d x) :
    y ∈ V m d δ ∧ balance m y = balance m x ∧ ∀ j, unit m j x ≤ unit m j y := by
  obtain ⟨⟨hs,_⟩,hl,hb,hd⟩ := hy
  have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hb)
  have hup (j) : unit m j x ≤ unit m j y := by
    have h' := hd j
    unfold shifted at h'
    linarith
  have hw (j) : |m.z j y| < m.w j y := by
    have h' := hup j
    unfold unit at h'
    have hi := pow_lt_pow_left₀ (hx.2.2.2.2.1 j) (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
    rw [sq_abs] at hi
    nlinarith [sq_abs (m.z j y),(hs.2.2.2.2 j),abs_nonneg (m.z j y)]
  have hg : gap m y < δ/Real.sqrt (Fintype.card J) :=
    lt_of_le_of_lt (sub_le_sub (sub_nonpos.mp hl) le_rfl) hx.2.2.2.2.2
  obtain ⟨hz,_,_,ha⟩ := control e h hs (fun j => (hw j).le) hg
  refine ⟨⟨?_,?_,ha,hz,hw,hg⟩,heq,hup⟩
  · rw [heq]; exact hx.1
  · rw [heq]; exact hx.2.1

theorem self (hx : x ∈ V m d δ) : x ∈ S m d x := by
  have hs := (mem_shell e.width.2.1 e.width.1 hx).1
  obtain ⟨_,hr,_⟩ := control e h hs (fun j => (hx.2.2.2.2.1 j).le) hx.2.2.2.2.2
  exact ⟨⟨hs,hr.le⟩,by simp,by simp,fun j => by simp [shifted]⟩

theorem invariant (hx : x ∈ V m d δ) :
    Flow.ForwardInvariant (S m d x) (fun x => -gradient m.L x) := by
  have hu := e.cu
  have hz := e.cz
  have hw := e.cw
  have cb : Continuous (balance m) := by unfold balance; fun_prop
  have cd (j) : Continuous (shifted m x j) := by unfold shifted unit; fun_prop
  refine Barrier.invariant (cls e x) (e.loss.differentiable (by decide)) cb cd e.constant ?_
  intro y hy
  have hy' := (contained e h hx hy).1
  filter_upwards [(opened e δ).eventually_mem hy'] with p hp
  have hs := (mem_shell e.width.2.1 e.width.1 hp).1
  have hr := (control e h hs (fun j => (hp.2.2.2.2.1 j).le) hp.2.2.2.2.2).2.1.le
  refine ⟨⟨hs,hr⟩,fun j => ⟨g j p, (mul_nonneg e.lower.le
    (mul_nonneg (hs.2.2.2.2 j) (sq_nonneg _))).trans (e.positive p hs hr j),?_⟩⟩
  intro θ t ht hθ
  exact ((e.derivative p j θ t ht hθ).sub_const _).add_const _

theorem forward : Flow.ForwardInvariant (V m d δ) (fun x => -gradient m.L x) := by
  intro θ T hT hx sol
  exact (contained e h hx (invariant e h hx θ T hT (self e h hx) sol)).1

theorem err (hx : x ∈ V m d δ) :
    0 < error m x ∧ ‖m.β‖/4 ≤ total m x := by
  have hs := (mem_shell e.width.2.1 e.width.1 hx).1
  have ht := (control e h hs (fun j => (hx.2.2.2.2.1 j).le) hx.2.2.2.2.2).2.2.1
  have hne : ∃ j, m.z j x ≠ 0 := by
    by_contra! hn
    simp [total,hn] at ht
    linarith [e.width.1,e.width.2.2]
  obtain ⟨j,hj⟩ := hne
  have hp := (abs_nonneg _).trans_lt (hx.2.2.2.2.1 j)
  exact ⟨Finset.sum_pos' (fun i _ => mul_nonneg (hs.2.2.2.2 i) (sq_nonneg _))
    ⟨j,Finset.mem_univ _,mul_pos hp (sq_pos_of_ne_zero hj)⟩,ht⟩

theorem drift (hx : x ∈ V m d δ) :
    c * error m x ≤ ∑ j, g j x := by
  have hs := (mem_shell e.width.2.1 e.width.1 hx).1
  have hr := (control e h hs (fun j => (hx.2.2.2.2.1 j).le) hx.2.2.2.2.2).2.1.le
  rw [error, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => e.positive x hs hr j

theorem divergent [ProperSpace E] (hx : x ∈ V m d δ) :
    ∃ θ : ℝ → E, θ 0 = x ∧
      (∀ t, 0 ≤ t → HasDerivAt θ (-gradient m.L (θ t)) t) ∧
      (∀ t, 0 ≤ t → θ t ∈ S m d x) ∧
      Tendsto (fun t => ‖θ t‖) atTop atTop := by
  have hu := e.cu
  have hz := e.cz
  have hw := e.cw
  have cb : Continuous (balance m) := by unfold balance; fun_prop
  have cd (j) : Continuous (shifted m x j) := by unfold shifted unit; fun_prop
  have cl : IsClosed (S m d x) := Barrier.closed (cls e x) e.loss.continuous cb cd
  have lb : ∀ y ∈ S m d x, m.b ≤ m.L y := by
    intro y hy
    have hv := (contained e h hx hy).1
    exact sub_nonneg.mp ((mul_pos e.lower (err e h hv).1).le.trans
      (e.bounds y hy.1.1 ((small_gap h hv.2.2.2.2.2).le.trans h.one)).1)
  have nc : ∀ y ∈ S m d x, gradient m.L y ≠ 0 := by
    intro y hy hzero
    have hv := (contained e h hx hy).1
    have sol : HasDerivAt (fun _ : ℝ => y) (-gradient m.L y) 0 := by
      rw [hzero,neg_zero]
      exact hasDerivAt_const _ _
    have eq (j) : g j y = 0 :=
      (e.derivative y j _ 0 rfl sol).unique (hasDerivAt_const _ _)
    have p := (mul_pos e.lower (err e h hv).1).trans_le (drift e h hv)
    simp [eq] at p
  obtain ⟨θ,h0,sol,stay,div,_⟩ := Flow.global_divergence e.loss cl (invariant e h hx)
    ⟨m.b,lb⟩ nc (self e h hx)
  exact ⟨θ,h0,sol,stay,div⟩

end Divergence.EnlargedInvariant
