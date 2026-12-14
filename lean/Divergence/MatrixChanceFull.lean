import Divergence.MatrixChanceDiagonal

open Set Filter Topology Real MeasureTheory ProbabilityTheory
open Divergence.PairedChart Divergence.PairedBound Divergence.MatrixChanceAngles
open Divergence.MatrixChanceGradient Divergence.MatrixChanceDiagonal
open scoped Matrix.Norms.L2Operator ContDiff RealInnerProductSpace
noncomputable section
namespace Divergence.MatrixChanceFull

set_option maxHeartbeats 1200000
variable {r : ℕ} {a : Axes (Fin (2*r)) (Fin r)} {τ : ℝ} {u : Fin r → ℝ}
variable (rot : Rotated a τ u) (ev : Fin (2*r) → ℝ) (d : ℝ)

/-- Initial graph matrix in the larger-component pivot convention. -/
def initial (u : Fin r → ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i => tan (start (u i))

theorem larger {v : ℝ} (h : v ∈ Ioo (-(π/4)) (3*π/4)) :
    start v ∈ Ioo (-(π/2)) (π/2) ∧ |tan (start v)| ≤ 1 := by
  obtain ⟨ha,hb⟩ := h
  have small : -(π/4) ≤ start v ∧ start v ≤ π/4 := by
    unfold start; split <;> constructor <;> linarith
  have dom : start v ∈ Ioo (-(π/2)) (π/2) := by
    constructor <;> linarith [pi_pos,small.1,small.2]
  refine ⟨dom,abs_le.mpr ⟨?_,?_⟩⟩
  · have e := strictMonoOn_tan.monotoneOn
      ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ dom small.1
    simpa [tan_pi_div_four] using e
  · have e := strictMonoOn_tan.monotoneOn dom
      ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ small.2
    simpa [tan_pi_div_four] using e

def Outcome (a : Axes (Fin (2*r)) (Fin r)) (ev : Fin (2*r) → ℝ) (d : ℝ)
    (u : Fin r → ℝ) : Prop :=
  ∃ X : ℝ → Weights (Fin r), X 0 = lift (initial u) ∧ Saddle.Sol (loss a ev d) X ∧
      Tendsto (fun t => ‖X t‖) atTop atTop

include rot
theorem solve (hp : ∀ i, 0 ≤ ev i) (hd : 0 < d) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin r), z 0 = initial u ∧
      (∀ j, Solution (coeff (gap ev d j) (u j)) τ (fun t => arctan (z t j))) ∧
      Saddle.Sol (loss a ev d) (lift ∘ z) := by
  let L := loss a ev d
  have hl := loss_smooth a ev d
  have hh := hl.comp (lift (J:=Fin r)).contDiff
  obtain ⟨b,hb⟩ := loss_bounded a ev d hp hd
  have hbd : ∃ b, ∀ z ∈ univ, b ≤ (L ∘ lift) z :=
    ⟨b,fun z _ => hb (mem_range_self (lift z))⟩
  obtain ⟨z,hz,ds,_⟩ := Saddle.exists_flow hh (fun _ _ _ _ _ => mem_univ _)
    hbd (initial u) (mem_univ _)
  have full : Saddle.Sol (loss a ev d) (lift ∘ z) := by
    intro t ht
    have hh := lift.hasFDerivAt.comp_hasDerivAt t (ds t ht)
    rw [Function.comp_apply,tangent rot ev d]
    simpa only [map_neg] using hh
  refine ⟨z,hz,?_,full⟩
  intro j t ht
  have step := (EuclideanSpace.proj (𝕜:=ℝ) j).hasFDerivAt.comp_hasDerivAt t (ds t ht)
  have eq : HasDerivAt (fun t => z t j)
      (-(gradient (loss a ev d ∘ lift) (z t) j)) t := step
  rw [restrict_gradient _ hl,diag rot ev d] at eq
  refine ⟨arctan_mem_Ioo _,?_⟩
  have hh' := (hasDerivAt_arctan _).comp t eq
  rw [identity] at hh'
  exact hh'

omit rot in
theorem norm (z : EuclideanSpace ℝ (Fin r)) :
    ‖lift z‖^2 = ∑ i, tan (arctan (z i)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  simp [lift_entry,tan_arctan]

theorem iff_sector (he : StrictAnti ev) (hp : ∀ i, 0 ≤ ev i) (hd : 0 < d)
    (ht : 0 ≤ τ) (ht' : τ < π/4)
    (hu : ∀ i, u i ∈ Ioo (-(π/4)) (3*π/4) ∧ u i ≠ π/2-τ) :
    Outcome a ev d u ↔ ∃ i, u i ∈ sector τ := by
  obtain ⟨z,hz,sol,full⟩ := solve rot ev d hp hd
  have hgap (j : Fin r) : 0 < gap ev d j := div_pos (sub_pos.mpr
    (he (show first j < second j by simp [first,second,Fin.lt_def]))) hd
  have init (j : Fin r) : arctan (z 0 j) = start (u j) := by
    rw [hz]
    exact arctan_tan (larger (hu j).1).1.1 (larger (hu j).1).1.2
  rw [← MatrixChanceLaw.norm_limit (fun i t => arctan (z t i)) (gap ev d) u hgap ht ht' hu
    sol init (fun t => ‖lift (z t)‖) (fun _ _ => norm_nonneg _) (fun _ _ => norm _)]
  have h0 : (lift ∘ z) 0 = lift (initial u) := by rw [Function.comp_apply,hz]
  constructor
  · rintro ⟨X,hX,dX,hlim⟩
    obtain ⟨b,hb⟩ := loss_bounded a ev d hp hd
    have hbd : ∃ b, ∀ x ∈ univ, b ≤ loss a ev d x :=
      ⟨b,fun x _ => hb (mem_range_self x)⟩
    obtain ⟨Y,_,_,_,uniq⟩ := Saddle.exists_flow (loss_smooth a ev d)
      (fun _ _ _ _ _ => mem_univ _) hbd (lift (initial u)) (mem_univ _)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact congrArg (fun x => ‖x‖) ((uniq X hX dX _ ht).symm.trans
      (uniq _ h0 full _ ht))
  · exact fun h => ⟨_,h0,full,h⟩


/-- Divergence of one specified diagonal entry in the full matrix dynamics. -/
def SlopeOutcome (a : Axes (Fin (2*r)) (Fin r)) (ev : Fin (2*r) → ℝ) (d : ℝ)
    (u : Fin r → ℝ) (j : Fin r) : Prop :=
  ∃ X : ℝ → Weights (Fin r), X 0 = lift (initial u) ∧ Saddle.Sol (loss a ev d) X ∧
      Tendsto (fun t => |X t (j,j)|) atTop atTop

theorem slope_iff (he : StrictAnti ev) (hp : ∀ i, 0 ≤ ev i) (hd : 0 < d)
    (ht : 0 ≤ τ) (ht' : τ < π/4) (j : Fin r)
    (hu : u j ∈ Ioo (-(π/4)) (3*π/4) ∧ u j ≠ π/2-τ) :
    SlopeOutcome a ev d u j ↔ u j ∈ sector τ := by
  obtain ⟨z,hz,sol,full⟩ := solve rot ev d hp hd
  have hgap : 0 < gap ev d j := div_pos (sub_pos.mpr
    (he (show first j < second j by simp [first,second,Fin.lt_def]))) hd
  have h0 : (lift ∘ z) 0 = lift (initial u) := by rw [Function.comp_apply,hz]
  have init : arctan (z 0 j) = start (u j) := by
    rw [hz]
    exact arctan_tan (larger hu.1).1.1 (larger hu.1).1.2
  obtain ⟨yes,no⟩ := classify hgap ht ht' (u j) hu.1 hu.2 (sol j) init
  constructor
  · rintro ⟨X,hX,dX,hlim⟩
    by_contra bad
    obtain ⟨b,hb⟩ := loss_bounded a ev d hp hd
    have hbd : ∃ b, ∀ x ∈ univ, b ≤ loss a ev d x :=
      ⟨b,fun x _ => hb (mem_range_self x)⟩
    obtain ⟨Y,_,_,_,uniq⟩ := Saddle.exists_flow (loss_smooth a ev d)
      (fun _ _ _ _ _ => mem_univ _) hbd (lift (initial u)) (mem_univ _)
    obtain ⟨B,bound⟩ := no bad
    obtain ⟨t,ht0,big⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (hlim.eventually (eventually_gt_atTop B))).exists
    have eq := ((uniq X hX dX _ ht0).symm.trans (uniq _ h0 full _ ht0))
    rw [eq,Function.comp_apply,lift_entry,if_pos rfl] at big
    exact big.not_ge (by simpa [tan_arctan] using bound t ht0)
  · intro h
    exact ⟨_,h0,full,by simpa [Function.comp_def,lift_entry,tan_arctan] using yes h⟩

variable {Ω : Type*} [MeasurableSpace Ω]
omit rot in
theorem slope_probability (he : StrictAnti ev) (hp : ∀ i, 0 ≤ ev i) (hd : 0 < d)
    (ht : 0 ≤ τ) (ht' : τ < π/4)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Fin r → Ω → ℝ) (j : Fin r)
    (m : Measurable (U j)) (h : MatrixChanceLaw.Uniform μ (U j))
    (A : Ω → Axes (Fin (2*r)) (Fin r))
    (axes : ∀ ξ, Rotated (A ξ) τ (fun i => U i ξ)) :
    μ.real {ξ | SlopeOutcome (A ξ) ev d (fun i => U i ξ) j} = MatrixChanceLaw.rate τ := by
  rw [← MatrixChanceLaw.single μ h ht ht']
  apply measureReal_congr
  filter_upwards [MatrixChanceLaw.support μ h m ht ht'] with ξ hw
  exact propext (slope_iff (axes ξ) ev d he hp hd ht ht' j hw)


omit rot in
/-- Proposition 16 at the level of the full graph gradient equation.
No restriction to diagonal updates is imposed on the trajectory. -/
theorem probability (he : StrictAnti ev) (hp : ∀ i, 0 ≤ ev i) (hd : 0 < d)
    (ht : 0 ≤ τ) (ht' : τ < π/4)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Fin r → Ω → ℝ)
    (m : ∀ i, Measurable (U i))
    (h : ∀ i, MatrixChanceLaw.Uniform μ (U i)) (ind : iIndepFun U μ)
    (A : Ω → Axes (Fin (2*r)) (Fin r))
    (axes : ∀ ξ, Rotated (A ξ) τ (fun i => U i ξ)) :
    μ.real {ξ | Outcome (A ξ) ev d (fun i => U i ξ)} =
      1 - (1 - MatrixChanceLaw.rate τ)^r := by
  rw [← MatrixChanceLaw.independent μ U m h ind ht ht']
  apply measureReal_congr
  have aux : ∀ᵐ ξ ∂μ, ∀ i, U i ξ ∈ Ioo (-(π/4)) (3*π/4) ∧ U i ξ ≠ π/2-τ :=
    ae_all_iff.mpr fun i => MatrixChanceLaw.support μ (h i) (m i) ht ht'
  filter_upwards [aux] with ξ hw
  exact propext (iff_sector (axes ξ) ev d he hp hd ht ht' hw)

end Divergence.MatrixChanceFull
