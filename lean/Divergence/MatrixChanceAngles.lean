import Divergence.Line
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Set Filter Topology Real
noncomputable section
namespace Divergence.MatrixChanceAngles

/-- The angle is measured relative to the chosen pivot. The second
pivot reverses the sign of the double-angle sine. -/
def speed (c τ : ℝ) (x : ℝ) := c * cos x ^ 4 * sin (2 * (τ+x))

def Solution (c τ : ℝ) (ψ : ℝ → ℝ) :=
  ∀ t ≥ 0, ψ t ∈ Ioo (-(π/2)) (π/2) ∧ HasDerivAt ψ (speed c τ (ψ t)) t

def Bounded (ψ : ℝ → ℝ) := ∃ B, ∀ t ≥ 0, |tan (ψ t)| ≤ B

variable {c τ : ℝ} {ψ : ℝ → ℝ}

theorem upper {v : ℝ → ℝ} {y : ℝ → ℝ}
    (dy : ∀ t ≥ 0, HasDerivAt y (v (y t)) t) {t s b : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hy : y s ≤ b) (hb : v b < 0) : y t ≤ b := by
  apply image_le_of_deriv_right_lt_deriv_boundary
      (f := y) (f' := fun q => v (y q)) (a := s) (b := t)
      (B := fun _ => b) (B' := fun _ => 0)
      (fun q hq => (dy q (hs.trans hq.1)).continuousAt.continuousWithinAt)
      (fun q hq => (dy q (hs.trans hq.1)).hasDerivWithinAt)
      hy (fun q => hasDerivAt_const q b) _ (show t ∈ Icc s t from ⟨hst,le_rfl⟩)
  intro q _ he
  exact he.symm ▸ hb

theorem controlled (sol : Solution c τ ψ) {a b : ℝ} (alo : -(π/2)<a) (bhi : b<π/2)
    (h0 : a ≤ ψ 0) (h1 : ψ 0 ≤ b) (pa : 0 < speed c τ a) (pb : speed c τ b < 0) :
    Bounded ψ := by
  refine ⟨max (-tan a) (tan b), fun t ht => ?_⟩
  have lo : a ≤ ψ t := by
    have hh : ∀ u ≥ 0, HasDerivAt (fun s => -ψ s)
        ((fun x => -speed c τ (-x)) (-ψ u)) u :=
      fun u hu => by simpa using (sol u hu).2.fun_neg
    have hu := upper (v:=fun x => -speed c τ (-x)) hh
      (le_refl 0) ht (neg_le_neg h0) (by simpa)
    exact neg_le_neg_iff.mp hu
  have hi := upper (fun t ht => (sol t ht).2) (le_refl 0) ht h1 pb
  have m := strictMonoOn_tan.monotoneOn
  exact abs_le.mpr ⟨(neg_le.mpr (le_max_left _ _)).trans
      (m ⟨alo,lt_of_le_of_lt lo (sol t ht).1.2⟩ (sol t ht).1 lo),
      (m (sol t ht).1 ⟨lt_of_lt_of_le (sol t ht).1.1 hi,bhi⟩ hi).trans (le_max_right _ _)⟩

theorem sign (hc : 0 < c) {x : ℝ} (hx : x ∈ Ioo (-(π/2)) (π/2))
    (h : τ+x ∈ Ioo (-(π/2)) 0) : speed c τ x < 0 := by
  exact mul_neg_of_pos_of_neg (mul_pos hc (pow_pos (cos_pos_of_mem_Ioo hx) 4))
    (sin_neg_of_neg_of_neg_pi_lt (by linarith [h.2]) (by linarith [h.1]))

theorem pos (hc : 0 < c) {x : ℝ} (hx : x ∈ Ioo (-(π/2)) (π/2))
    (h : τ+x ∈ Ioo 0 (π/2)) : 0 < speed c τ x := by
  exact mul_pos (mul_pos hc (pow_pos (cos_pos_of_mem_Ioo hx) 4))
    (sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2]))

theorem diverges (hc : 0 < c) (htau : 0 ≤ τ)
    (sol : Solution c τ ψ) (hs : ψ 0 < -τ) :
    Tendsto (fun t => |tan (ψ t)|) atTop atTop := by
  have below (x) (lo : -(π/2)<x) (hx : x ≤ ψ 0) : speed c τ x < 0 :=
    sign hc ⟨lo, by linarith [pi_pos]⟩ ⟨by linarith,by linarith⟩
  have drop (t s : ℝ) (hs' : 0 ≤ s) (hst : s ≤ t) (h : ψ s ≤ ψ 0) : ψ t ≤ ψ s :=
    upper (fun u hu => (sol u hu).2) hs' hst le_rfl (below _ (sol s hs').1.1 h)
  have hi (t) (ht : 0 ≤ t) := drop t 0 le_rfl ht le_rfl
  have lim : Tendsto ψ atTop (𝓝[>] (-(π/2))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩,?_⟩
    · exact (eventually_ge_atTop (0:ℝ)).mono fun t ht => ha.trans (sol t ht).1.1
    · suffices ∃ s ≥ 0, ψ s < b by
        obtain ⟨s,h0,hl⟩ := this
        exact (eventually_ge_atTop s).mono fun t ht => (drop t _ h0 ht (hi _ h0)).trans_lt hl
      by_contra! bad
      obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (bad 0 le_rfl))
        (show Continuous (speed c τ) by unfold speed; fun_prop).continuousOn
      have neg := below m (hb.trans_le hm.1) hm.2
      let u := (ψ 0 - b + 1) / (-speed c τ m)
      have hp : 0 < u := div_pos (by linarith [bad 0 le_rfl]) (neg_pos.mpr neg)
      obtain ⟨q,hq,eq⟩ := exists_hasDerivAt_eq_slope ψ (fun q => speed c τ (ψ q)) hp
        (fun s h => (sol s h.1).2.continuousAt.continuousWithinAt)
        (fun s h => (sol s h.1.le).2)
      rw [sub_zero,eq_div_iff hp.ne'] at eq
      have hh := hmax (show ψ q ∈ Icc b (ψ 0) from ⟨bad _ hq.1.le,hi _ hq.1.le⟩)
      have prod : u * -speed c τ m = ψ 0 - b + 1 := div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
      linarith [mul_le_mul_of_nonneg_right hh hp.le,bad u hp.le]
    · exact (eventually_ge_atTop (0:ℝ)).mono fun t ht => (sol t ht).1.1
  exact tendsto_abs_atBot_atTop.comp (tendsto_tan_neg_pi_div_two.comp lim)

def sector (τ : ℝ) := Ioo (π/4) (if τ = 0 then 3*π/4 else π/2-τ)

def start (u : ℝ) := if π/4 < u then u-π/2 else u
def coeff (c u : ℝ) := if π/4 < u then c else -c

/-- Except for the ties and the stationary line, membership in the
specified sector is equivalent to divergence. Angles u are measured
from the rotated first axis and taken modulo pi in (-pi/4,3pi/4). -/
theorem classify (hc : 0 < c) (ht : 0 ≤ τ) (ht' : τ < π/4)
    (u : ℝ) (hu : u ∈ Ioo (-(π/4)) (3*π/4)) (ne : u ≠ π/2-τ)
    (sol : Solution (coeff c u) τ ψ) (h0 : ψ 0 = start u) :
    (u ∈ sector τ → Tendsto (fun t => |tan (ψ t)|) atTop atTop) ∧
    (u ∉ sector τ → Bounded ψ) := by
  have hpi := pi_pos
  obtain ⟨hlo,hhi⟩ := hu
  unfold coeff at sol
  unfold start at h0
  by_cases p : π/4 < u
  · rw [if_pos p] at sol h0
    rcases lt_or_gt_of_ne ne with e|e
    · refine ⟨fun _ => diverges hc ht sol (by linarith),fun h => (h ?_).elim⟩
      exact ⟨p,by split_ifs <;> linarith⟩
    · by_cases hτ : τ = 0
      · subst τ
        have hs : Solution c 0 (fun t => -ψ t) := by
          intro t ht
          obtain ⟨⟨a,b⟩,d⟩ := sol t ht
          refine ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,?_⟩
          simpa [speed] using d.fun_neg
        refine ⟨?_,fun h => (h ⟨p,by simpa using hhi⟩).elim⟩
        intro _
        simpa using diverges hc le_rfl hs (by linarith)
      · refine ⟨fun h => (e.not_ge (by simpa [hτ] using h.2.le)).elim, fun _ => ?_⟩
        have tp := ht.lt_of_ne (Ne.symm hτ)
        apply controlled sol (a := (ψ 0 - τ)/2) (b:=π/2-τ/2)
          (by linarith) (by linarith) (by linarith) (by linarith)
        · exact pos hc ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
        · apply mul_neg_of_pos_of_neg (mul_pos hc (pow_pos (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩) 4))
          rw [show 2 * (τ+(π/2-τ/2)) = τ + π by ring, sin_add_pi]
          exact neg_lt_zero.mpr (sin_pos_of_pos_of_lt_pi tp (by linarith))
  · rw [if_neg p] at sol h0
    refine ⟨fun h => (p h.1).elim,fun _ => ?_⟩
    apply controlled sol (a:=-(π/4)) (b:=π/4) (by linarith) (by linarith)
      (by linarith) (by linarith)
    · have hh : speed c τ (-(π/4)) < 0 := sign hc
        ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
      simpa [speed] using hh
    · have hh : 0 < speed c τ (π/4) := pos hc
        ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
      simpa [speed] using hh
end Divergence.MatrixChanceAngles
