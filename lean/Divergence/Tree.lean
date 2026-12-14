import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Maximization on the missing face in Proposition 4(ii).
The variable A is the matrix of the nonpivot root data. The vector
x p is Xu at face point p and g p is the root vector γ there. The
nonnegative penalty is independent of the root data. -/

open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.Tree

variable {D G H : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Data (D G H : Type*) [TopologicalSpace D] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  x : D → H
  g : D → G
  penalty : D → ℝ
  cx : Continuous x
  cg : Continuous g
  cp : Continuous penalty
  nonneg : ∀ p, 0 ≤ penalty p
  unit : ∀ p, ‖g p‖ ≤ 1

variable (F : Data D G H)
def residual (A : G →L[ℝ] H) (p : D) := F.x p + A (F.g p)
def score (A : G →L[ℝ] H) (p : D) := ‖residual F A p‖^2 - F.penalty p
def best (A : G →L[ℝ] H) := sSup (range (score F A))
def wins (A : G →L[ℝ] H) (p : D) := score F A p = best F A

omit [CompactSpace D] [Nonempty D] in
theorem continuous_score : Continuous (fun p : (G →L[ℝ] H) × D => score F p.1 p.2) := by
  have cx := F.cx
  have cg := F.cg
  have cp := F.cp
  unfold score residual
  fun_prop

theorem maximum (A : G →L[ℝ] H) :
    (∃ p, wins F A p) ∧ ∀ p, score F A p ≤ best F A := by
  have h : Continuous (score F A) := (continuous_score F).comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h.continuousOn
  have mx : IsGreatest (range (score F A)) (score F A x) :=
    ⟨mem_range_self _,by rintro _ ⟨y,rfl⟩; exact hm (mem_univ y)⟩
  exact ⟨⟨x,mx.csSup_eq.symm⟩,fun p => le_csSup mx.bddAbove (mem_range_self _)⟩

/-- Adding a constant above all penalties and then taking a square root
produces a globally Lipschitz envelope. Its square has the same winners. -/
theorem envelope :
    ∃ C : ℝ, ∃ f : (G →L[ℝ] H) → ℝ, LipschitzWith 1 f ∧
      ∀ A, best F A = f A ^ 2 - C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn F.cp.continuousOn
  let f := fun A => Real.sqrt (best F A + C)
  have ge (A p) : ‖residual F A p‖^2 ≤ best F A + C := by
    have b := (maximum F A).2 p
    unfold score at b
    linarith [(le_abs_self _).trans (show |F.penalty p| ≤ C from hC p (mem_univ p))]
  have eq A : f A ^ 2 = best F A + C :=
    Real.sq_sqrt ((sq_nonneg _).trans (ge A (Classical.arbitrary D)))
  have bound (A p) : ‖residual F A p‖ ≤ f A := by
    have h : 0 ≤ f A := Real.sqrt_nonneg _
    nlinarith [ge A p,eq A]
  have one (A B) : f A - f B ≤ ‖A - B‖ := by
    obtain ⟨p,hp⟩ := (maximum F A).1
    have b := (maximum F B).2 p
    unfold wins score at hp
    unfold score at b
    have l : ‖residual F A p‖ - ‖residual F B p‖ ≤ ‖A - B‖ := by
      apply (norm_sub_norm_le _ _).trans
      rw [residual,residual,add_sub_add_left_eq_sub,← sub_apply]
      exact ((A - B).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (F.unit _))
    by_contra! ne
    have s : 0 < f A + f B := by
      linarith [norm_nonneg (A-B),show 0 ≤ f B from Real.sqrt_nonneg _]
    have h1 := mul_lt_mul_of_pos_right ne s
    have h2 := mul_le_mul_of_nonneg_right l (add_nonneg (norm_nonneg (residual F A p)) (norm_nonneg (residual F B p)))
    have h3 := mul_le_mul_of_nonneg_left (add_le_add (bound A p) (bound B p)) (norm_nonneg (A-B))
    linarith only [h1,h2,h3,eq A,eq B,hp,b]
  refine ⟨C,f,LipschitzWith.of_dist_le_mul ?_,fun A => by linarith [eq A]⟩
  intro A B
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,abs_le]
  exact ⟨by linarith [one B A,norm_sub_rev A B],one A B⟩

theorem continuous_best : Continuous (best F) := by
  obtain ⟨C,f,h,e⟩ := envelope F
  rw [funext e]
  exact (h.continuous.pow 2).sub continuous_const

omit [Nonempty D] [CompactSpace D] in
private theorem slope_formula (A W : G →L[ℝ] H) (p : D) :
    HasDerivAt (fun t : ℝ => score F (A + t • W) p)
      (2 * ⟪residual F A p,W (F.g p)⟫) 0 := by
  have h : HasDerivAt (fun t : ℝ => residual F (A + t • W) p) (W (F.g p)) 0 := by
    simpa only [residual,add_apply,smul_apply,
      one_smul] using ((((hasDerivAt_id' (0:ℝ)).smul_const (W (F.g p))).const_add
        (A (F.g p))).const_add (F.x p))
  have hh := (h.inner ℝ h).sub_const (F.penalty p)
  simp only [real_inner_self_eq_norm_sq,zero_smul,add_zero] at hh
  unfold score
  convert! hh using 1
  rw [real_inner_comm]
  ring

theorem common {A : G →L[ℝ] H} (h : DifferentiableAt ℝ (best F) A)
    {p q : D} (hp : wins F A p) (hq : wins F A q) (W : G →L[ℝ] H) :
    ⟪residual F A p,W (F.g p)⟫ = ⟪residual F A q,W (F.g q)⟫ := by
  have da : HasDerivAt (fun s : ℝ => A + s • W) W 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const W).const_add A
  have d := (show DifferentiableAt ℝ (best F) (A + (0:ℝ) • W) by simpa using h).hasFDerivAt.comp_hasDerivAt 0 da
  have val (u : D) (hu : wins F A u) :
      fderiv ℝ (best F) A W = 2 * ⟪residual F A u,W (F.g u)⟫ := by
    have mn : IsLocalMin (fun t : ℝ => best F (A + t • W) - score F (A + t • W) u) 0 := by
      apply Eventually.of_forall
      intro t
      change best F (A + (0:ℝ) • W) - score F (A + (0:ℝ) • W) u ≤ _
      rw [zero_smul,add_zero,show score F A u = _ from hu,sub_self]
      exact sub_nonneg.mpr ((maximum F _).2 _)
    have eq := mn.hasDerivAt_eq_zero (d.fun_sub (slope_formula F A W u))
    simpa only [zero_smul,add_zero] using sub_eq_zero.mp eq
  linarith [val p hp,val q hq]

end Divergence.Tree
