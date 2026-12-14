import Divergence.SaddleCluster
open Filter Set MeasureTheory Topology
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
noncomputable section
namespace Divergence.Saddle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {L : E → ℝ} {p : E}


def Sol (L : E → ℝ) (θ : ℝ → E) := ∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient L (θ t)) t

/-- Global existence requires no exclusion of saddles. -/
theorem exists_flow (h : ContDiff ℝ 2 L)
    (hinv : Flow.ForwardInvariant S (fun x => -gradient L x))
    (hb : ∃ b, ∀ x ∈ S, b ≤ L x) (x : E) (hx : x ∈ S) :
    ∃ θ, θ 0 = x ∧ Sol L θ ∧ (∀ t ≥ 0, θ t ∈ S) ∧
      ∀ β, β 0 = x → Sol L β → ∀ t ≥ 0, θ t = β t := by
  obtain ⟨b,hb⟩ := hb
  have hv : ContDiff ℝ 1 (fun y => -gradient L y) := (gradC h).neg
  have bound : GlobalODE.BoundedModulo (fun y => -gradient L y) x := by
    intro T hT
    refine ⟨Metric.closedBall x (T * (L x-b) + 1),isCompact_closedBall _ _,?_⟩
    intro s hs θ ht
    have hm := hinv θ s hs.1 (ht.1.symm ▸ hx) ht.2
    have hd := Flow.displacement_sq_le (fun y => (h.differentiable (by decide) y).hasGradientAt)
      hs.1 ht.2
    rw [ht.1,sub_zero] at hd
    have hu := hd.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_left (hb _ hm) _) hs.1).trans
      (mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr (hb _ hx))))
    refine ⟨0,?_,fun y => by simp⟩
    rw [sub_zero,Metric.mem_closedBall,dist_eq_norm]
    nlinarith only [hu,sq_nonneg (‖θ s-x‖-1)]
  obtain ⟨θ,h0,hθ,uniq⟩ := GlobalODE.forward hv bound
  refine ⟨θ,h0,hθ,fun t ht => hinv θ t ht (h0.symm ▸ hx) (fun r hr => hθ _ hr.1),?_⟩
  exact fun β hβ sol t ht => uniq β t ⟨hβ,fun s hs => sol s hs.1⟩ (right_mem_Icc.mpr ht)

def sample (θ : ℝ → E) (n : ℕ) := θ n

/-- Unit intervals have vanishing diameter and each contains a point
whose gradient norm squared equals the energy lost on that interval. -/
theorem samples (h : ContDiff ℝ 2 L) {θ : ℝ → E} (sol : Sol L θ)
    (hb : ∃ b, ∀ t ≥ (0:ℝ), b ≤ L (θ t)) :
    Stationary L (sample θ) ∧
    Tendsto (fun n => dist (sample θ (n+1)) (sample θ n)) atTop (𝓝 0) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (n:ℝ) (n+1), dist (θ t) (θ n) < ε) := by
  obtain ⟨b,hb⟩ := hb
  let f := fun n : ℕ => L (θ n)
  have dL := fun y => (h.differentiable (by decide) y).hasGradientAt
  have mono {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) : L (θ t) ≤ L (θ s) := by
    rcases ht.eq_or_lt with rfl|ht
    · exact le_rfl
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans
      (Flow.displacement_sq_le dL ht.le (fun r hr => sol r (hs.trans hr.1)))) (sub_pos.mpr ht))
  have hf := tendsto_atTop_ciInf (f := f) (fun i j hij => mono (Nat.cast_nonneg i)
    (Nat.cast_le.mpr hij)) ⟨b,forall_mem_range.mpr fun n => hb n (Nat.cast_nonneg _)⟩
  let d := fun n => f n - f (n+1)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [sub_self,d,Function.comp_def] using hf.sub (hf.comp (tendsto_add_atTop_nat 1))
  have hu (n : ℕ) (t) (ht : t ∈ Icc (n:ℝ) (n+1)) : dist (θ t) (θ n) ^ 2 ≤ d n := by
    rw [dist_eq_norm]
    refine (Flow.displacement_sq_le dL ht.1 (fun r hr => sol r
      ((Nat.cast_nonneg n).trans hr.1))).trans ?_
    refine (mul_le_of_le_one_left (sub_nonneg.mpr (mono (Nat.cast_nonneg n) ht.1))
      (by linarith [ht.2] : t-(n:ℝ) ≤ 1)).trans ?_
    exact sub_le_sub_left (mono ((Nat.cast_nonneg n).trans ht.1)
      (by simpa using ht.2 : t ≤ ((n+1:ℕ):ℝ))) _
  have close (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (n:ℝ) (n+1), dist (θ t) (θ n) < ε := by
    filter_upwards [hd.eventually (gt_mem_nhds (pow_pos he 2))] with n hn t ht
    exact lt_of_pow_lt_pow_left₀ 2 he.le ((hu n t ht).trans_lt hn)
  have hj (c : ℕ → ℝ) (hc : ∀ n : ℕ, c n ∈ Icc (n:ℝ) (n+1)) :
      Tendsto (fun n : ℕ => dist (θ (c n)) (θ n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [close ε he] with n hn
    simpa using hn (c n) (hc n)
  refine ⟨?_,hj (fun n => (↑(n+1:ℕ) : ℝ)) (by intro; simp),close⟩
  have sel (n : ℕ) : ∃ c ∈ Icc (n:ℝ) (n+1), ‖gradient L (θ c)‖^2 = d n := by
    have der (t) (ht : t ∈ Icc (n:ℝ) (n+1)) := Flow.energy_derivative (dL _)
      (sol t ((Nat.cast_nonneg n).trans ht.1))
    obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope (fun r => L (θ r))
      (fun r => -(‖gradient L (θ r)‖^2)) (lt_add_one (n:ℝ))
      (fun r hr => (der r hr).continuousAt.continuousWithinAt)
      (fun r hr => der r (Ioo_subset_Icc_self hr))
    refine ⟨c,Ioo_subset_Icc_self hc,?_⟩
    rw [add_sub_cancel_left,div_one] at hc'
    simp only [d,f,Nat.cast_add,Nat.cast_one]
    linarith
  choose c hc he using sel
  intro a φ hφ ha
  have ht : Tendsto (fun i => θ (c (φ i))) atTop (𝓝 a) := by
    apply ha.congr_dist
    simpa only [Function.comp_def, sample, dist_comm] using (hj c hc).comp hφ.tendsto_atTop
  have hg := (((gradC h).continuous.tendsto a).comp ht).norm.pow 2
  have hz : ‖gradient L a‖^2 = 0 :=
    tendsto_nhds_unique hg ((hd.comp hφ.tendsto_atTop).congr fun i => (he _).symm)
  simpa using hz

def Close (θ : ℝ → E) :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (n:ℝ) (n+1), dist (θ t) (θ n) < ε

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem full_limit {θ : ℝ → E} (h : Close θ) (ht : Tendsto (sample θ) atTop (𝓝 p)) :
    Tendsto θ atTop (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h (ε/2) (half_pos he)).and
    (Metric.tendsto_nhds.mp ht (ε/2) (half_pos he)))
  refine eventually_atTop.mpr ⟨N,fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := hN _ (Nat.le_floor ht)
  let n := ⌊t⌋₊
  have ha := h₁ t ⟨Nat.floor_le ((Nat.cast_nonneg N).trans ht),(Nat.lt_floor_add_one _).le⟩
  change dist (θ (n:ℝ)) p < _ at h₂
  linarith only [ha,h₂,dist_triangle (θ t) (θ (n:ℝ)) p]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem full_div {θ : ℝ → E} (h : Close θ)
    (ht : Tendsto (fun n => ‖sample θ n‖) atTop atTop) :
    Tendsto (fun t => ‖θ t‖) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h 1 one_pos).and
    (ht.eventually (eventually_ge_atTop (b+1))))
  refine eventually_atTop.mpr ⟨N,fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := hN _ (Nat.le_floor ht)
  have ha := h₁ t ⟨Nat.floor_le ((Nat.cast_nonneg N).trans ht),(Nat.lt_floor_add_one _).le⟩
  rw [dist_comm,dist_eq_norm] at ha
  change b+1 ≤ ‖θ (⌊t⌋₊:ℝ)‖ at h₂
  linarith only [ha,h₂,norm_le_norm_sub_add (θ (⌊t⌋₊:ℝ)) (θ t)]

/-- Compare two solutions running backwards on a bounded piece of a finite interval. -/
theorem backward (h : ContDiff ℝ 2 L) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    ∃ K : ℝ, ∀ θ β : ℝ → E, Sol L θ → Sol L β →
      (∀ t ∈ Icc 0 T, ‖θ t‖ ≤ k) → (∀ t ∈ Icc 0 T, ‖β t‖ ≤ k) →
      dist (θ 0) (β 0) ≤ K * dist (θ T) (β T) := by
  let Z := Metric.closedBall (0:E) (k:ℝ)
  obtain ⟨A,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact Z from isCompact_closedBall _ _) (gradC h).locallyLipschitz.locallyLipschitzOn
  refine ⟨Real.exp (A*T),?_⟩
  intro θ β hθ hβ mθ mβ
  have der (f : ℝ → E) (sol : Sol L f) (t) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun r => f (T-r)) (gradient L (f (T-t))) t := by
    simpa only [neg_neg] using HasDerivAt.comp_const_sub T t (sol (T-t) (sub_nonneg.mpr ht.2))
  have sub (f : ℝ → E) (hf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ k) (t) (ht : t ∈ Ico 0 T) :
      f (T-t) ∈ Z := by
    unfold Z; rw [Metric.mem_closedBall,dist_zero_right]
    exact hf _ ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1⟩
  have hd := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := T)
    (f := fun t => θ (T-t)) (g := fun t => β (T-t))
    (v := fun _ => gradient L) (s := fun _ => Z) (fun _ _ => lip)
    (fun t ht => (der θ hθ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (der θ hθ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (sub θ mθ)
    (fun t ht => (der β hβ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (der β hβ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (sub β mβ) le_rfl T (right_mem_Icc.mpr hT)
  simpa only [sub_self,sub_zero,mul_comm] using hd

/-- A positive difference in the shifted Hessian form cannot decay along
two trajectories which both stay in the local ball and converge to p. -/
theorem cone_flow (C : Cone L p) {θ β : ℝ → E} (hθ : Sol L θ) (hβ : Sol L β)
    {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ≥ t, θ s ∈ Metric.ball p C.r) (hy : ∀ s ≥ t, β s ∈ Metric.ball p C.r)
    (lx : Tendsto θ atTop (𝓝 p)) (ly : Tendsto β atTop (𝓝 p)) :
    C.Q (θ t - β t) ≤ 0 := by
  let d := fun s => θ s - β s
  let F := fun s => Real.exp (-(2*C.δ*s)) * C.Q (d s)
  have der (s) (hs : t ≤ s) : ∃ v ≥ 0, HasDerivAt F v s := by
    let w := gradient L (β s) - gradient L (θ s)
    have hd : HasDerivAt d w s := by
      have q := (hθ s (ht.trans hs)).sub (hβ s (ht.trans hs))
      rw [neg_sub_neg] at q
      exact q
    have hq := (C.B.hasFDerivAt.comp_hasDerivAt s hd).inner ℝ hd
    have he := (((hasDerivAt_id' s).const_mul (2*C.δ)).neg).exp
    refine ⟨_,?_,he.mul hq⟩
    have hb : 0 ≤ ⟪C.B (d s),w - C.δ • d s⟫ := (C.bounds (hx _ hs) (hy _ hs)).2
    rw [inner_sub_right,real_inner_smul_right] at hb
    simp only [Function.comp_apply,Pi.neg_apply,Cone.Q,C.sym w (d s)]
    nlinarith only [mul_nonneg (Real.exp_pos (-(2*C.δ*s))).le hb]
  have hm : MonotoneOn F (Ici t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro s hs
      obtain ⟨_,_,dh⟩ := der s hs
      exact dh.continuousAt.continuousWithinAt
    · intro s hs
      obtain ⟨_,_,dh⟩ := der s (interior_subset hs)
      exact dh.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨v,hv,dh⟩ := der s (interior_subset hs)
      rwa [dh.deriv]
  have hc : Continuous C.Q := C.B.continuous.inner continuous_id
  have hl : Tendsto F atTop (𝓝 0) := by
    have hp := C.pos
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2*C.δ)))
    simpa only [zero_mul, Function.comp_def, id_eq, F, d] using he.mul ((hc.tendsto (p-p)).comp (lx.sub ly))
  have hn : F t ≤ 0 := ge_of_tendsto hl (eventually_atTop.mpr
    ⟨t,fun s hs => hm self_mem_Ici hs hs⟩)
  exact nonpos_of_mul_nonpos_right hn (Real.exp_pos _)


variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Nullity at each saddle. Split the finite prefix by integer bounds on
the path. Gronwall on reversed paths supplies the Lipschitz inverse. -/
theorem flow_null (h : ContDiff ℝ 2 L) (C : Cone L p) (θ : E → ℝ → E)
    (sol : ∀ x ∈ S, Sol L (θ x)) (init : ∀ x ∈ S, θ x 0 = x)
    (close : ∀ x ∈ S, Close (θ x)) :
    μ {x ∈ S | Tendsto (sample (θ x)) atTop (𝓝 p)} = 0 := by
  let D := {x ∈ S | Tendsto (sample (θ x)) atTop (𝓝 p)}
  let P := fun x (n : ℕ) => ∀ t ≥ (n:ℝ), θ x t ∈ Metric.ball p C.r
  have lim (x) (hx : x ∈ D) := full_limit (close x hx.1) hx.2
  apply measure_mono_null (t := {x ∈ D | ∀ᶠ n : ℕ in atTop, P x n})
  · intro x hx
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((lim x hx).eventually (Metric.ball_mem_nhds p C.rad))
    exact ⟨hx,(tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)).mono
      fun n hn t ht => hT _ (hn.trans ht)⟩
  refine tails_null μ C (fun x => sample (θ x)) P ?_ ?_
  · intro n
    let A := fun k : ℕ => {x ∈ S | ∀ t ∈ Icc (0:ℝ) n, ‖θ x t‖ ≤ k}
    refine ⟨A,?_,?_⟩
    · intro x hx
      have hc : ContinuousOn (fun t => ‖θ x t‖) (Icc (0:ℝ) n) :=
        fun t ht => (sol x hx.1 t ht.1).continuousAt.norm.continuousWithinAt
      obtain ⟨T,hT,hm⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (Nat.cast_nonneg n)) hc
      obtain ⟨k,hk⟩ := exists_nat_gt ‖θ x T‖
      exact mem_iUnion.mpr ⟨k,hx.1,fun t ht => (hm ht).trans hk.le⟩
    · intro k
      obtain ⟨K,hK⟩ := backward h (Nat.cast_nonneg n) k
      refine ⟨K,?_⟩
      intro x hx y hy
      have hd := hK (θ x) (θ y) (sol x hx.1) (sol y hy.1) hx.2 hy.2
      rwa [init x hx.1,init y hy.1] at hd
  · exact fun n x hx y hy ax ay =>
      cone_flow C (sol x hx.1) (sol y hy.1) (Nat.cast_nonneg n)
        (ax n le_rfl) (ay n le_rfl) (lim x hx) (lim y hy)

/-- Theorem 1(iii), continuous time. The null set is independent of any
choice or parametrization of the solution. -/
theorem flow_ae (h : ContDiff ℝ 2 L) (hs : IsClosed S)
    (hinv : Flow.ForwardInvariant S (fun x => -gradient L x))
    (hb : ∃ b, ∀ x ∈ S, b ≤ L x) (iso : Isolated L S)
    (neg : ∀ a ∈ S, gradient L a = 0 → ∃ v, ⟪fderiv ℝ (gradient L) a v,v⟫ < (0:ℝ)) :
    ∀ᵐ x ∂μ, x ∈ S → ∀ θ : ℝ → E, θ 0 = x →
    (∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient L (θ t)) t) → Tendsto (fun t => ‖θ t‖) atTop atTop := by
  classical
  choose! θ h0 sol inside uniq using exists_flow h hinv hb
  obtain ⟨b,hb⟩ := hb
  have props (x) (hx : x ∈ S) := samples h (sol x hx)
    ⟨b,fun t ht => hb _ (inside x hx t ht)⟩
  have bad := avoid μ h hs iso neg (fun x => sample (θ x))
    (fun x hx n => inside x hx n (Nat.cast_nonneg _)) (fun x hx => (props x hx).1)
    (fun x hx => (props x hx).2.1)
    (fun _ _ _ C => flow_null μ h C θ sol h0 (fun x hx => (props x hx).2.2))
  filter_upwards [ae_iff.mpr (show μ {x | ¬ (x ∈ S →
      Tendsto (fun n => ‖sample (θ x) n‖) atTop atTop)} = 0 from by
    simpa only [Classical.not_imp] using bad)] with x hx hxS β hβ hβ'
  exact (full_div (props x hxS).2.2 (hx hxS)).congr'
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => congrArg norm (uniq x hxS β hβ hβ' t ht))

theorem flow_probability (h : ContDiff ℝ 2 L) (hs : IsClosed S)
    (hinv : Flow.ForwardInvariant S (fun x => -gradient L x))
    (hb : ∃ b, ∀ x ∈ S, b ≤ L x) (iso : Isolated L S)
    (neg : ∀ a ∈ S, gradient L a = 0 → ∃ v, ⟪fderiv ℝ (gradient L) a v,v⟫ < (0:ℝ))
    (ν : Measure E) (ac : ν ≪ μ) :
    ν S ≤ ν {x | ∃ θ, θ 0 = x ∧ Sol L θ ∧ Tendsto (fun t => ‖θ t‖) atTop atTop} := by
  apply measure_mono_ae
  filter_upwards [(flow_ae μ h hs hinv hb iso neg).filter_mono ac.ae_le] with x hx hxS
  obtain ⟨θ,h0,hθ,_⟩ := exists_flow h hinv hb x hxS
  exact ⟨θ,h0,hθ,hx hxS θ h0 hθ⟩

end Divergence.Saddle
