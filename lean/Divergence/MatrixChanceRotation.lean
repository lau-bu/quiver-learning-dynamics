import Divergence.SaddleFlow
import Divergence.MatrixChanceRect
open Matrix Filter Set Topology Divergence.PairedMatrix Divergence.MatrixChanceRect
open scoped Matrix.Norms.L2Operator ContDiff RealInnerProductSpace
noncomputable section
namespace Divergence.MatrixChanceRotation
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable (a : Axes I J K) (ev : I → ℝ) (d : ℝ)
set_option maxHeartbeats 1200000

/-- At a critical point, replacing a retained principal axis j by a
higher-variance omitted axis i provides a negative Hessian direction. -/
theorem negative (x : Weights K J) (hc : gradient (loss a ev d) x = 0)
    {i j : I} (hij : i ≠ j) (hi : proj (graph a x) i i = 0)
    (hj : proj (graph a x) j j = 1) (hev : ev j < ev i) (hd : 0 < d) :
    ∃ v, ⟪fderiv ℝ (gradient (loss a ev d)) x v,v⟫ < (0:ℝ) := by
  let S := turn i j
  have hs : Sᵀ = -S := by simp [S,turn]
  let A := graph a x
  let R := fun t : ℝ => A + t • (S * A)
  let y := fun t => chart a (R t)
  let v := field a S x
  have hz : R 0 = graph a x := by simp [R,A]
  have h0 : y 0 = x := by unfold y;rw [hz,chart_graph]
  have hr : HasDerivAt R (S * A) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (S * A)).const_add A)
  have un : IsUnit (a.P * R 0).det := by rw [hz,pivot,Matrix.det_one]; exact isUnit_one
  have near : ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (a.P * R t).det := by
    have hm : Continuous (fun t => a.P * R t) := by
      unfold R
      exact continuous_const.matrix_mul
        (continuous_const.add (continuous_id.smul continuous_const))
    simpa only [isUnit_iff_ne_zero] using
      (hm.matrix_det.continuousAt.eventually_ne
        (show (a.P * R 0).det ≠ 0 from un.ne_zero))
  have hy : HasDerivAt y v 0 := by
    have df := ((chart_smooth a un).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hr
    simpa only [hz,Function.comp_def,y,v,field,A] using df
  have hg : ContDiff ℝ 1 (gradient (loss a ev d)) :=
    (InnerProductSpace.toDual ℝ (Weights K J)).symm.contDiff.comp
      ((loss_smooth a ev d).fderiv_right (by decide))
  have gg := ((hg.differentiable (by decide) (y 0)).hasFDerivAt.comp_hasDerivAt 0 hy).inner ℝ
    ((field_smooth a S (y 0)).hasFDerivAt.comp_hasDerivAt 0 hy)
  have hf : HasDerivAt (fun t => ⟪gradient (loss a ev d) (y t),field a S (y t)⟫)
      ⟪fderiv ℝ (gradient (loss a ev d)) x v,v⟫ 0 := by
    simpa only [Function.comp_apply,Function.comp_def,h0,hc,inner_zero_left,zero_add,v] using gg
  have rot := rotation (graph_gram a x) hs
  have diff : (S * proj (graph a x) - proj (graph a x) * S) i j = 1 := by
    unfold S turn
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply,
      single_mul_apply_same,single_mul_apply_of_ne _ _ _ _ _ hij,
      mul_single_apply_same,mul_single_apply_of_ne _ _ _ _ _ hij.symm,hi,hj]
    norm_num
  have di : HasDerivAt (fun t => proj (R t) i j) 1 0 := by
    rw [← diff]
    exact dentry rot i j
  have dv : HasDerivAt (fun t => ⟪gradient (loss a ev d) (y t),field a S (y t)⟫)
      ((-2 * (ev i - ev j) / d) * 1) 0 := by
    apply (di.const_mul _).congr_of_eventuallyEq
    filter_upwards [near] with t ht
    unfold S y
    rw [rotation_slope a ev d _ hij,graph_chart a ht,proj_change (R t) (isUnit_nonsing_inv_det _ ht)]
  refine ⟨v, ?_⟩
  rw [hf.unique dv,mul_one]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hev)) hd

theorem injective :
    Function.Injective (fun x : Weights K J => proj (graph a x)) := by
  intro x y h
  let X := graph a x
  let Y := graph a y
  have ap : X * a.P * proj X = proj X := by
    unfold proj
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc X a.P X,
      show a.P * X = 1 from pivot a x,Matrix.mul_one]
  change proj X = proj Y at h
  rw [h] at ap
  have eq := congrArg (fun T => T * Y) ap
  have qy : proj Y * Y = Y := proj_frame (graph_gram a y)
  simp only [Matrix.mul_assoc,qy,show a.P * Y = 1 from pivot a y,Matrix.mul_one] at eq
  simpa only [X,Y,chart_graph] using congrArg (chart a) eq

def axesSet (x : Weights K J) := Finset.univ.filter (fun i => proj (graph a x) i i = 1)

def plane (s : Finset I) := Matrix.diagonal (fun i => if i ∈ s then (1:ℝ) else 0)

theorem binary (he : Function.Injective ev) (hd : d ≠ 0) {x : Weights K J}
    (hc : gradient (loss a ev d) x = 0) :
    proj (graph a x) = plane (axesSet a x) := by
  let Q := proj (graph a x)
  ext i j
  by_cases hi : i = j
  · subst j
    have sq : Q i i * Q i i = Q i i := by
      have hh : (Q * Q) i i = Q i i :=
        congrArg (fun T => T i i) (proj_sq (graph_gram a x))
      rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hh
      · exact hh
      · intro j _ h
        rw [show Q j i = 0 from critical a ev d he hd hc h, mul_zero]
    have cases : Q i i = 0 ∨ Q i i = 1 := by
      rcases mul_eq_zero.mp (show Q i i * (Q i i - 1) = 0 by linarith) with h|h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    unfold Q at cases
    rcases cases with h|h <;> simp [plane,axesSet,h]
  · simp [plane,Matrix.diagonal_apply_ne _ hi,critical a ev d he hd hc hi]

theorem size (he : Function.Injective ev) (hd : d ≠ 0) {x : Weights K J}
    (hc : gradient (loss a ev d) x = 0) : (axesSet a x).card = Fintype.card J := by
  have tr : (proj (graph a x)).trace = (Fintype.card J : ℝ) := by
    unfold proj
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.nonsing_inv_mul _
      (graph_gram a x),Matrix.trace_one]
  rw [binary a ev d he hd hc] at tr
  simp [plane,Matrix.trace] at tr
  exact tr

theorem finite (he : Function.Injective ev) (hd : d ≠ 0) :
    {x | gradient (loss a ev d) x = 0}.Finite := by
  refine Set.Finite.of_injOn (f := axesSet a) (fun _ _ => mem_univ _) ?_ Set.finite_univ
  intro x hx y hy h
  exact injective a ((binary a ev d he hd hx).trans
    ((congrArg plane h).trans (binary a ev d he hd hy).symm))


/-- The chart excludes the leading eigenspace exactly when no graph
has the diagonal projector onto that set of principal coordinates. -/
theorem strict (he : Function.Injective ev) (hd : 0 < d)
    (top : Finset I) (card : top.card = Fintype.card J)
    (ordered : ∀ i ∈ top, ∀ j ∉ top, ev j < ev i)
    (outside : ∀ x, proj (graph a x) ≠ plane top)
    {x : Weights K J} (hc : gradient (loss a ev d) x = 0) :
    ∃ v, ⟪fderiv ℝ (gradient (loss a ev d)) x v,v⟫ < (0:ℝ) := by
  have eq := binary a ev d he hd.ne' hc
  have diff : axesSet a x ≠ top := fun hh => outside x (eq.trans (congrArg plane hh))
  have same := (size a ev d he hd.ne' hc).trans card.symm
  have h1 : ¬ (axesSet a x ⊆ top) :=
    fun hs => diff (Finset.eq_of_subset_of_card_le hs same.ge)
  have h2 : ¬ (top ⊆ axesSet a x) :=
    fun hs => diff ((Finset.eq_of_subset_of_card_le hs same.le).symm)
  obtain ⟨j,hj,nj⟩ := Finset.not_subset.mp h1
  obtain ⟨i,hi,ni⟩ := Finset.not_subset.mp h2
  exact negative a ev d x hc (i:=i) (j:=j) (fun h => nj (h ▸ hi))
    (by simp [eq,plane,ni]) (by simp [eq,plane,hj]) (ordered _ hi _ nj) hd

theorem isolated (he : Function.Injective ev) (hd : 0 < d) (p : Weights K J) :
    ∃ b > 0, ∀ x, gradient (loss a ev d) x = 0 → dist x p < b → x = p := by
  let s := {x | gradient (loss a ev d) x = 0} \ {p}
  have cl : IsClosed s := ((finite a ev d he hd.ne').sdiff (t := {p})).isClosed
  have nh : sᶜ ∈ 𝓝 p := cl.isOpen_compl.mem_nhds (by simp [s])
  obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp nh
  refine ⟨b,hb,fun x hc hx => ?_⟩
  by_contra ne
  exact sub (Metric.mem_ball.mpr hx) ⟨hc,ne⟩


open MeasureTheory
variable [MeasurableSpace (Weights K J)] [BorelSpace (Weights K J)]

/-- Proposition 15, first assertion on Gr(k,n), with arbitrary rectangular
graph coordinates. The normalizing constant can be any positive number,
in particular the ambient dimension. -/
theorem divergence (he : Function.Injective ev) (hp : ∀ i, 0 ≤ ev i)
    (hd : 0 < d) (top : Finset I) (card : top.card = Fintype.card J)
    (ordered : ∀ i ∈ top, ∀ j ∉ top, ev j < ev i)
    (outside : ∀ x, proj (graph a x) ≠ plane top)
    {ν : Measure (Weights K J)} [ν.IsAddHaarMeasure]
    (μ : Measure (Weights K J)) (ac : μ ≪ ν) :
    ∀ᵐ x ∂μ, (∃ θ, θ 0 = x ∧ Saddle.Sol (loss a ev d) θ) ∧
      ∀ θ : ℝ → Weights K J, θ 0 = x → Saddle.Sol (loss a ev d) θ →
      Tendsto (fun t => ‖θ t‖) atTop atTop := by
  have inv : Flow.ForwardInvariant univ (fun x => -gradient (loss a ev d) x) :=
    fun _ _ _ _ _ => mem_univ _
  obtain ⟨b,hb⟩ := loss_bounded a ev d hp hd
  have bounded : ∃ b, ∀ x ∈ univ, b ≤ loss a ev d x :=
    ⟨b,fun x _ => hb (mem_range_self x)⟩
  have iso : Saddle.Isolated (loss a ev d) univ := by
    intro p _ _
    obtain ⟨b,hb,hr⟩ := isolated a ev d he hd p
    exact ⟨b,hb,fun x _ => hr x⟩
  have lim := Saddle.flow_ae ν (loss_smooth a ev d) isClosed_univ inv bounded iso
    (fun x _ hx => strict a ev d he hd top card ordered outside hx)
  filter_upwards [lim.filter_mono ac.ae_le] with x hx
  obtain ⟨θ,h0,hs,_⟩ := Saddle.exists_flow (loss_smooth a ev d) inv bounded x (mem_univ _)
  exact ⟨⟨θ,h0,hs⟩,hx (mem_univ x)⟩

end Divergence.MatrixChanceRotation
