import Divergence.Saddle
open Filter Set MeasureTheory Topology
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
noncomputable section
namespace Divergence.Saddle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {L : E → ℝ} {p : E}


open Finset
variable {η : ℕ → ℝ} {M u : ℝ}
def step (L : E → ℝ) (t : ℝ) (x : E) := x - t • gradient L x

structure Schedule (M u : ℝ) (η : ℕ → ℝ) : Prop where
  pos : 0 < M
  small : u * M < 1
  steps : ∀ n, 0 < η n ∧ η n ≤ u
  total : Tendsto (fun n => ∑ i ∈ range n, η i) atTop atTop

def HessBound (L : E → ℝ) (M : ℝ) := ∀ x, ‖fderiv ℝ (gradient L) x‖ ≤ M

theorem lip (h : ContDiff ℝ 2 L) (b : HessBound L M) (x y : E) :
    ‖gradient L x - gradient L y‖ ≤ M * ‖x-y‖ :=
  (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((gradC h).differentiable (by decide)) z) (fun z _ => b z)
    (mem_univ y) (mem_univ x)

theorem drop_step (h : ContDiff ℝ 2 L) (b : HessBound L M)
    (sc : Schedule M u η) (n : ℕ) (x : E) :
    (1-u*M)*η n * ‖gradient L x‖ ^ 2 ≤ L x - L (step L (η n) x) := by
  let v := -gradient L x
  let f := fun t : ℝ => x + t • v
  let g := fun t => ⟪gradient L (f t),v⟫
  have hη := (sc.steps n).1
  have der (t : ℝ) : HasDerivAt (fun s => L (f s)) (g t) t := by
    have dh : HasDerivAt f v t := by
      simpa [f] using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (((h.differentiable (by decide)) (f t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t dh)
  obtain ⟨t,ht,hg⟩ := exists_hasDerivAt_eq_slope (fun s => L (f s)) g hη
    (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => der t)
  have he : f 0 = x := by simp [f]
  have hf : f (η n) = step L (η n) x := by simp [step,f,v,sub_eq_add_neg]
  rw [he,hf,sub_zero,eq_div_iff hη.ne'] at hg
  have hv : ‖v‖ = ‖gradient L x‖ := norm_neg _
  have hi := real_inner_le_norm (gradient L (f t) - gradient L x) v
  have hl := lip h b (f t) x
  rw [show f t - x = t • v by simp [f],norm_smul,Real.norm_of_nonneg ht.1.le,hv] at hl
  have hs : ⟪gradient L x,v⟫ = - ‖gradient L x‖ ^ 2 := by
    rw [show v = -gradient L x from rfl,inner_neg_right,real_inner_self_eq_norm_sq]
  rw [inner_sub_left,hs,hv] at hi
  have hu : g t - - ‖gradient L x‖ ^ 2 ≤ (M * (u * ‖gradient L x‖)) * ‖gradient L x‖ := by
    apply hi.trans
    have h₀ := sc.pos
    have ht' := ht.2.le.trans (sc.steps n).2
    exact mul_le_mul_of_nonneg_right (hl.trans (by gcongr)) (norm_nonneg _)
  nlinarith only [hg, mul_le_mul_of_nonneg_right hu hη.le]

theorem energy_step (h : ContDiff ℝ 2 L) (b : HessBound L M)
    (sc : Schedule M u η) (n : ℕ) (x : E) :
    ‖gradient L (step L (η n) x)‖ ^ 2 - ‖gradient L x‖ ^ 2 ≤
      3*M * (η n * ‖gradient L x‖ ^ 2) := by
  have hl := lip h b (step L (η n) x) x
  have hη := (sc.steps n).1
  have hp := sc.pos
  have hs := (mul_le_mul_of_nonneg_right (sc.steps n).2 hp.le).trans sc.small.le
  rw [show step L (η n) x - x = -(η n • gradient L x) by unfold step; abel,
      norm_neg,norm_smul,Real.norm_of_nonneg hη.le] at hl
  have hh := (norm_le_norm_sub_add (gradient L (step L (η n) x)) (gradient L x)).trans
    (add_le_add_left hl _)
  have hu := pow_le_pow_left₀ (norm_nonneg _) hh 2
  nlinarith only [hu, mul_le_mul_of_nonneg_right hs
    (show 0 ≤ η n * M * ‖gradient L x‖ ^ 2 by positivity)]

theorem inv_step (h : ContDiff ℝ 2 L) (b : HessBound L M)
    (sc : Schedule M u η) (n : ℕ) (x y : E) :
    dist x y ≤ (1-u*M)⁻¹ * dist (step L (η n) x) (step L (η n) y) := by
  rw [dist_eq_norm,dist_eq_norm,inv_mul_eq_div,le_div_iff₀ (sub_pos.mpr sc.small)]
  have hl := lip h b x y
  have hp := sc.pos
  have ht := (sc.steps n).1
  have hs := norm_le_norm_sub_add (x-y) (η n • (gradient L x - gradient L y))
  rw [norm_smul,Real.norm_of_nonneg ht.le] at hs
  rw [show step L (η n) x - step L (η n) y = (x-y) - η n • (gradient L x - gradient L y)
    by unfold step; rw [smul_sub]; abel]
  nlinarith only [hs,mul_le_mul_of_nonneg_left hl ht.le,
    mul_le_mul_of_nonneg_right (sc.steps n).2 (show 0 ≤ M * ‖x-y‖ by positivity)]

theorem iter_grad (h : ContDiff ℝ 2 L) (b : HessBound L M)
    (sc : Schedule M u η) {x : ℕ → E} (ht : ∀ n, x (n+1) = step L (η n) (x n))
    {v : ℝ} (hv : ∀ n, v ≤ L (x n)) :
    Tendsto (fun n => ‖gradient L (x n)‖) atTop (𝓝 0) := by
  let c := 1-u*M
  have hc : 0 < c := sub_pos.mpr sc.small
  let f := fun n => L (x n)
  let g := fun n => ‖gradient L (x n)‖ ^ 2
  have hd (n) : c*η n*g n ≤ f n - f (n+1) := by
    unfold f; rw [ht]; exact drop_step h b sc n _
  have hp := sc.pos
  have anti : Antitone f := antitone_nat_of_succ_le (fun n =>
    sub_nonneg.mp ((mul_nonneg (mul_nonneg hc.le (sc.steps n).1.le) (sq_nonneg _)).trans (hd n)))
  let a := fun n => c*g n + 3*M*f n
  have ha : Antitone a := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    have h₁ : g (n+1) - g n ≤ 3*M*(η n*g n) := by
      unfold g; rw [ht]; exact energy_step h b sc _ _
    unfold a
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hc.le, mul_le_mul_of_nonneg_left (hd n) hp.le]
  have la := tendsto_atTop_ciInf ha (show BddBelow (Set.range a) from by
    refine ⟨3*M*v,forall_mem_range.mpr fun n => ?_⟩
    have hh : v ≤ f n := hv n
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3*M)).trans
      (le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _))))
  have lf := tendsto_atTop_ciInf anti ⟨v,forall_mem_range.mpr hv⟩
  let d := (iInf a - 3*M*iInf f) / c
  have lim : Tendsto g atTop (𝓝 d) := by
    simpa only [a,add_sub_cancel_right,mul_div_cancel_left₀ _ hc.ne'] using
      (la.sub (lf.const_mul (3*M))).div_const c
  have dz : d = 0 := by
    have hn := ge_of_tendsto lim (.of_forall fun n => (show 0 ≤ g n from sq_nonneg _))
    by_contra he
    have hd₀ := lt_of_le_of_ne hn (Ne.symm he)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually (lt_mem_nhds (half_lt_self hd₀)))
    let A := fun n => ∑ i ∈ range n, η i
    have bound (n) (hNn : N ≤ n) : c*(d/2)*(A n - A N) ≤ f N - f n := by
      induction n,hNn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [show A (n+1) = A n + η n from sum_range_succ _ _]
        have h₁ : d/2 ≤ g n := (hN n hn : d/2 < g n).le
        nlinarith only [ih,hd n,mul_le_mul_of_nonneg_left h₁ (mul_nonneg hc.le (sc.steps n).1.le)]
    obtain ⟨n,h₁,h₂⟩ := ((eventually_ge_atTop N).and
      (sc.total.eventually (eventually_gt_atTop (A N + (f N-v)/(c*(d/2)))))).exists
    have hh : (f N-v)/(c*(d/2)) < A n - A N := by
      change _ < A n at h₂; linarith only [h₂]
    have he' := (div_lt_iff₀ (by positivity : 0 < c*(d/2))).mp hh
    have hn' : v ≤ f n := hv n
    nlinarith only [he',bound n h₁,hn']
  rw [dz] at lim
  simpa only [g,Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using lim.sqrt

theorem cone_step (C : Cone L p) (b : HessBound L M)
    (sc : Schedule M u η) (n : ℕ) {x y : E}
    (hx : x ∈ Metric.ball p C.r) (hy : y ∈ Metric.ball p C.r) (hq : 0 ≤ C.Q (x-y)) :
    C.Q (x-y) ≤ C.Q (step L (η n) x - step L (η n) y) := by
  let d := x-y
  let w := gradient L y - gradient L x - C.δ • d
  let t := η n
  let a := 1+t*C.δ
  have h₀ : 0 < t := (sc.steps n).1
  have h₁ := C.pos
  have h₂ : t*M < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (sc.steps n).2 sc.pos.le) sc.small
  have hu : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hn : -(M + C.δ) * ‖w‖ ^ 2 ≤ C.Q w := by
    rw [Cone.Q,C.shift,inner_sub_left,inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have hle := (real_inner_le_norm (fderiv ℝ (gradient L) p w) w).trans
      (mul_le_mul_of_nonneg_right (((fderiv ℝ (gradient L) p).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (b p) (norm_nonneg _))) (norm_nonneg w))
    linarith
  have exp : C.Q (step L t x - step L t y) =
      a^2 * C.Q d + t * (2*a*⟪C.B d,w⟫ + t*C.Q w) := by
    rw [show step L t x - step L t y = a • d + t • w by
      unfold w d a step
      simp only [add_smul, one_smul, mul_smul, smul_sub]; abel]
    simp only [Cone.Q,map_add,map_smul,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,C.sym w d]
    ring
  have hw : ‖w‖^2 ≤ 2 * ⟪C.B d,w⟫ := by
    have hh := C.bounds hx hy
    exact (by change 3 * ‖w‖^2 ≤ 5 * ⟪C.B d,w⟫ ∧ 0 ≤ ⟪C.B d,w⟫ at hh; linarith)
  have hh : t * (M+C.δ) ≤ a := by unfold a; linarith
  have hpos : 0 ≤ 2*a*⟪C.B d,w⟫ + t*C.Q w := by
    nlinarith only [mul_le_mul_of_nonneg_left hn h₀.le,
      mul_le_mul_of_nonneg_right hh (sq_nonneg ‖w‖),
      mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ a)]
  rw [exp]
  exact (le_mul_of_one_le_left hq (one_le_pow₀ hu)).trans
    (le_add_of_nonneg_right (mul_nonneg h₀.le hpos))
end Divergence.Saddle
