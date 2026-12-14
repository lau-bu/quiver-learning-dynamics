import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The infinite-dimensional family furnished by a single active
neuron in every hidden layer. Two different biases give a difference
that concentrates on one level set of the input coordinate. A finite
dimensional span would contain all these pointwise limits. -/

open Set Filter Topology Real Module
noncomputable section
namespace Divergence.ReferenceTanh

theorem analytic (x : ℝ) : AnalyticAt ℝ Real.tanh x := by
  have h : AnalyticAt ℝ (fun y : ℝ => exp (-y)) x := analyticAt_id.neg.rexp'
  have w : AnalyticAt ℝ exp x := analyticAt_rexp
  rw [show Real.tanh = fun y => (exp y-exp (-y))/(exp y+exp (-y)) from funext Real.tanh_eq]
  exact (w.sub h).div (w.add h) (ne_of_gt (add_pos (exp_pos x) (exp_pos (-x))))

private theorem top : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => exp (-x)^2) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).pow 2
  have hh := (h.const_sub 1).div (h.const_add 1) (by norm_num : (1:ℝ)+0 ≠ 0)
  rw [sub_zero,add_zero,div_one] at hh
  refine hh.congr' (Eventually.of_forall fun x => ?_)
  rw [Pi.div_apply,Real.tanh_eq,Real.exp_neg]
  have hx := exp_pos x
  field_simp

private theorem bot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  simpa [Function.comp_def] using (top.comp tendsto_neg_atBot_atTop).neg

private theorem iterate_pos (d : ℕ) : 0 < Real.tanh^[d] 1 := by
  induction d with
  | zero => exact zero_lt_one
  | succ d h =>
    rw [Function.iterate_succ_apply',Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)

private theorem step (d : ℕ) (x a : ℝ) :
    Tendsto (fun s : ℝ => Real.tanh^[d+1] (s*(x-a)+1) - Real.tanh^[d+1] (s*(x-a)+0))
      atTop (𝓝 (if x = a then Real.tanh^[d+1] 1 else 0)) := by
  have ct : Continuous (Real.tanh^[d]) :=
    (continuous_iff_continuousAt.mpr (fun y => (analytic y).continuousAt)).iterate d
  by_cases eq : x = a
  · have e : Real.tanh^[d+1] 0 = 0 := Function.iterate_fixed Real.tanh_zero _
    simpa only [eq,sub_self,mul_zero,zero_add,e,sub_zero,if_true] using
      (tendsto_const_nhds (x := Real.tanh^[d+1] 1) (f := atTop (α := ℝ)))
  rw [if_neg eq]
  rcases lt_or_gt_of_ne eq with h|h
  · have ht (b : ℝ) : Tendsto (fun s : ℝ => s*(x-a)+b) atTop atBot := by
      apply tendsto_atBot.mpr
      intro z
      filter_upwards [eventually_ge_atTop ((z-b)/(x-a))] with s hs
      linarith only [(div_le_iff_of_neg (sub_neg.mpr h)).mp hs]
    have e (b) := (ct.tendsto _).comp (bot.comp (ht b))
    simpa only [sub_self,Function.comp_def,Function.iterate_succ_apply] using (e 1).sub (e 0)
  · have ht (b : ℝ) : Tendsto (fun s : ℝ => s*(x-a)+b) atTop atTop := by
      apply tendsto_atTop.mpr
      intro z
      filter_upwards [eventually_ge_atTop ((z-b)/(x-a))] with s hs
      linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hs]
    have e (b) := (ct.tendsto _).comp (top.comp (ht b))
    simpa only [sub_self,Function.comp_def,Function.iterate_succ_apply] using (e 1).sub (e 0)

variable {X T : Type*}

/-- Any network that realizes an arbitrary first-layer slope and
bias on a path of d+1 neurons has infinite affine dimension. -/
theorem infinite_span (g : T → X → ℝ) (b : T) (u : X → ℝ) (d : ℕ)
    (hu : (range u).Infinite)
    (path : ∀ a s c : ℝ, ∃ t, ∀ x, g t x = Real.tanh^[d+1] (s*(u x-a)+c)) :
    ¬ Module.Finite ℝ (Submodule.span ℝ (range fun t => g t - g b)) := by
  classical
  let S := Submodule.span ℝ (range fun t => g t - g b)
  intro h
  have : FiniteDimensional ℝ S := h
  let spike := fun a x => if u x = a then Real.tanh^[d+1] 1 else 0
  have mem (a : ℝ) : spike a ∈ S := by
    let W := fun (s : ℝ) x => Real.tanh^[d+1] (s*(u x-a)+1) - Real.tanh^[d+1] (s*(u x-a)+0)
    have ht : Tendsto W atTop (𝓝 (spike a)) := tendsto_pi_nhds.mpr fun x => step d (u x) a
    apply S.closed_of_finiteDimensional.mem_of_tendsto ht
    refine Eventually.of_forall fun s => ?_
    obtain ⟨v,hv⟩ := path a s 1
    obtain ⟨w,hw⟩ := path a s 0
    have e : W s = (g v - g b) - (g w - g b) := by
      funext x
      simp only [W,Pi.sub_apply,hv,hw,sub_sub_sub_cancel_right]
    rw [e]
    exact S.sub_mem (Submodule.subset_span ⟨v,rfl⟩) (Submodule.subset_span ⟨w,rfl⟩)
  let n := finrank ℝ S + 1
  have : Infinite (range u) := hu.to_subtype
  let e := (Fin.valEmbedding (n := n)).trans (Infinite.natEmbedding (range u))
  let v := fun i => (⟨spike (e i).val,mem _⟩ : S)
  have li : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp S.subtype
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    obtain ⟨x,hx⟩ := (e i).property
    have h0 := congrFun h x
    simp only [Finset.sum_apply,Function.comp_apply,Submodule.subtype_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply,v,spike,hx] at h0
    rw [Finset.sum_eq_single i] at h0
    · rw [if_pos rfl] at h0
      exact (mul_eq_zero.mp h0).resolve_right (iterate_pos _).ne'
    · intro j _ hj
      rw [if_neg (fun h => hj (e.injective (Subtype.ext h.symm))),mul_zero]
    · simp
  have hn := li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hn
  exact Nat.not_succ_le_self _ hn

end Divergence.ReferenceTanh
