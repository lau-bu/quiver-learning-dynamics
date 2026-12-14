import Divergence.SaddleNull
open Filter Set MeasureTheory Topology
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
noncomputable section
namespace Divergence.Saddle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {L : E → ℝ} {p : E}

/-- A common accumulation criterion for sampled flow and discrete descent. -/
def Stationary (L : E → ℝ) (x : ℕ → E) : Prop :=
  ∀ (a : E) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 a) → gradient L a = 0

theorem cluster {x : ℕ → E} (hs : IsClosed S) (hx : ∀ n, x n ∈ S)
    (h : Stationary L x) (bad : ¬ Tendsto (fun n => ‖x n‖) atTop atTop) :
    ∃ a ∈ S, gradient L a = 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  rw [tendsto_atTop] at bad
  push Not at bad
  obtain ⟨b,hb⟩ := bad
  have hf : ∃ᶠ n in atTop, x n ∈ Metric.closedBall (0:E) b :=
    hb.mono fun n hn => Metric.mem_closedBall.mpr (by simpa using hn.le)
  obtain ⟨a,_,φ,hφ,ha⟩ := (isCompact_closedBall _ _).tendsto_subseq' hf
  exact ⟨a,hs.mem_of_tendsto ha (.of_forall fun n => hx _),h a φ hφ ha,φ,hφ,ha⟩

def Isolated (L : E → ℝ) (S : Set E) : Prop :=
  ∀ a ∈ S, gradient L a = 0 → ∃ r > 0, ∀ x ∈ S, gradient L x = 0 → dist x a < r → x = a

theorem trapped {x : ℕ → E} (hs : IsClosed S) (hx : ∀ n, x n ∈ S)
    (h : Stationary L x) (hj : Tendsto (fun n => dist (x (n+1)) (x n)) atTop (𝓝 0))
    (iso : Isolated L S) (bad : ¬ Tendsto (fun n => ‖x n‖) atTop atTop) :
    ∃ a ∈ S, gradient L a = 0 ∧ Tendsto x atTop (𝓝 a) := by
  obtain ⟨a,ha,ga,φ,hφ,ht⟩ := cluster hs hx h bad
  obtain ⟨r,hr,uniq⟩ := iso a ha ga
  refine ⟨a,ha,ga,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  let d := min ε r / 3
  have hd : 0 < d := by unfold d; positivity
  have dr : 2*d < r := by unfold d; linarith [min_le_right ε r]
  have de : d ≤ ε := by unfold d; linarith [min_le_left ε r]
  let K := (Metric.closedBall a (2*d) ∩ S) ∩ (Metric.ball a d)ᶜ
  have hk : IsCompact K := ((isCompact_closedBall _ _).inter_right hs).inter_right
    Metric.isOpen_ball.isClosed_compl
  have hn : ∀ᶠ n in atTop, x n ∉ K := by
    by_contra! hfreq
    obtain ⟨y,hy,ψ,hψ,lim⟩ := hk.tendsto_subseq' hfreq
    have heq := uniq y hy.1.2 (h y ψ hψ lim) ((Metric.mem_closedBall.mp hy.1.1).trans_lt dr)
    exact hy.2 (heq.symm ▸ Metric.mem_ball_self hd)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hn.and (hj.eventually (gt_mem_nhds hd)))
  obtain ⟨k,hk₁,hk₂⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (ht.eventually (Metric.ball_mem_nhds a hd))).exists
  refine eventually_atTop.mpr ⟨φ k, fun n hn => lt_of_lt_of_le ?_ de⟩
  induction n,hn using Nat.le_induction with
  | base => exact hk₂
  | succ n hkn ih =>
    by_contra hh
    exact (hN (n+1) (by omega)).1 ⟨⟨Metric.mem_closedBall.mpr (by
      have h₁ : dist (x (n+1)) (x n) < d := (hN n (by omega)).2
      linarith [dist_triangle (x (n+1)) (x n) a]), hx _⟩,hh⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem avoid (h : ContDiff ℝ 2 L) (hs : IsClosed S)
    (iso : Isolated L S)
    (neg : ∀ a ∈ S, gradient L a = 0 → ∃ v, ⟪fderiv ℝ (gradient L) a v,v⟫ < (0:ℝ))
    (X : E → ℕ → E) (inside : ∀ x ∈ S, ∀ n, X x n ∈ S)
    (stat : ∀ x ∈ S, Stationary L (X x))
    (jump : ∀ x ∈ S, Tendsto (fun n => dist (X x (n+1)) (X x n)) atTop (𝓝 0))
    (null : ∀ a ∈ S, gradient L a = 0 → ∀ _C : Cone L a,
      μ {x ∈ S | Tendsto (X x) atTop (𝓝 a)} = 0) :
    μ {x ∈ S | ¬ Tendsto (fun n => ‖X x n‖) atTop atTop} = 0 := by
  let Z := {a ∈ S | gradient L a = 0}
  have count : Z.Countable := by
    apply (IsLindelof.of_coe (s := Z)).countable_of_isDiscrete
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
    rintro a ⟨ha,ga⟩
    obtain ⟨r,hr,hb⟩ := iso a ha ga
    refine ⟨Metric.ball a r,Metric.isOpen_ball,Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨Metric.mem_ball_self hr,ha,ga⟩,?_⟩⟩
    exact fun y hy => hb y hy.2.1 hy.2.2 hy.1
  apply measure_mono_null (t := ⋃ a ∈ Z, {x ∈ S | Tendsto (X x) atTop (𝓝 a)})
  · rintro x ⟨hx,hn⟩
    obtain ⟨a,ha,ga,lim⟩ := trapped hs (inside x hx) (stat x hx) (jump x hx) iso hn
    exact mem_biUnion ⟨ha,ga⟩ ⟨hx,lim⟩
  · exact measure_biUnion_null_iff count |>.mpr fun a ha =>
      null a ha.1 ha.2 (cone_exists h a (neg a ha.1 ha.2)).some

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem probability (ν : Measure E) (ac : ν ≪ μ) {D : Set E}
    (h : μ {x ∈ S | x ∉ D} = 0) : ν S ≤ ν D := by
  apply measure_mono_ae
  apply ae_iff.mpr
  apply measure_mono_null _ (ac h)
  intro x hx
  change ¬ (x ∈ S → x ∈ D) at hx
  exact ⟨Classical.byContradiction fun hn => hx (fun hx => False.elim (hn hx)),fun hD => hx (fun _ => hD)⟩

end Divergence.Saddle
