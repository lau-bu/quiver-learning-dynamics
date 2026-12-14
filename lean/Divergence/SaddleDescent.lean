import Divergence.SaddleSteps
import Divergence.SaddleCluster
open Filter Set MeasureTheory Topology
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
noncomputable section
namespace Divergence.Saddle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {L : E → ℝ} {p : E}


variable {η : ℕ → ℝ} {M u : ℝ}

def iterate (L : E → ℝ) (η : ℕ → ℝ) (x : E) : ℕ → E
  | 0 => x
  | n+1 => step L (η n) (iterate L η x n)

def StepInvariant (S : Set E) (L : E → ℝ) (η : ℕ → ℝ) :=
  ∀ n, ∀ x ∈ S, step L (η n) x ∈ S

theorem stays (hi : StepInvariant S L η) (x : E) (hx : x ∈ S) :
    ∀ n, iterate L η x n ∈ S := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih => exact hi n _ ih

theorem gd_limits (h : ContDiff ℝ 2 L) (b : HessBound L M) (sc : Schedule M u η)
    (hi : StepInvariant S L η) (hb : ∃ b, ∀ x ∈ S, b ≤ L x) (x : E) (hx : x ∈ S) :
    Stationary L (iterate L η x) ∧
    Tendsto (fun n => dist (iterate L η x (n+1)) (iterate L η x n)) atTop (𝓝 0) := by
  obtain ⟨v,hv⟩ := hb
  have hg := iter_grad h b sc (x := iterate L η x) (fun _ => rfl) (fun n => hv _ (stays hi x hx n))
  constructor
  · intro a φ hφ ha
    exact norm_eq_zero.mp (tendsto_nhds_unique (((gradC h).continuous.tendsto a).comp ha).norm
      (hg.comp hφ.tendsto_atTop))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => u * ‖gradient L (iterate L η x n)‖) atTop (𝓝 0) by
        simpa using hg.const_mul u) (fun _ => dist_nonneg)
    intro n
    dsimp only
    rw [dist_eq_norm,iterate,step,sub_right_comm,sub_self,zero_sub,norm_neg,
      norm_smul,Real.norm_of_nonneg (sc.steps n).1.le]
    exact mul_le_mul_of_nonneg_right (sc.steps n).2 (norm_nonneg _)

/-- Full-batch form of the pointwise criterion in part (i). -/
theorem gd_all (h : ContDiff ℝ 2 L) (b : HessBound L M) (sc : Schedule M u η)
    (hs : IsClosed S) (hi : StepInvariant S L η) (hb : ∃ b, ∀ x ∈ S, b ≤ L x)
    (hn : ∀ a ∈ S, gradient L a ≠ 0) (x : E) (hx : x ∈ S) :
    Tendsto (fun n => ‖iterate L η x n‖) atTop atTop := by
  by_contra hn'
  obtain ⟨a,ha,hg,_⟩ := cluster hs (stays hi x hx) (gd_limits h b sc hi hb x hx).1 hn'
  exact hn a ha hg

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The exceptional set for a single saddle is null, with no lower bound on
the step size and no requirement that it be constant. -/
theorem gd_null (h : ContDiff ℝ 2 L) (b : HessBound L M) (sc : Schedule M u η)
    (C : Cone L p) :
    μ {x ∈ S | Tendsto (iterate L η x) atTop (𝓝 p)} = 0 := by
  let X := iterate L η
  let s := {x ∈ S | Tendsto (X x) atTop (𝓝 p)}
  apply measure_mono_null (t := {x ∈ s | ∀ᶠ n in atTop, X x n ∈ Metric.ball p C.r})
    (fun x hx => ⟨hx,hx.2.eventually (Metric.ball_mem_nhds _ C.rad)⟩)
  refine tails_null μ C X _ ?_ ?_
  · intro n
    refine ⟨fun _ => univ,fun x _ => mem_iUnion.mpr ⟨0,mem_univ _⟩,fun k =>
      ⟨((1-u*M)⁻¹)^n,?_⟩⟩
    intro x _ y _
    induction n with
    | zero => simp [X,iterate]
    | succ n ih =>
      rw [pow_succ,mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (inv_step h b sc n _ _)
        (pow_nonneg (inv_nonneg.mpr (sub_pos.mpr sc.small).le) _))
  · intro n x hx y hy ax ay
    by_contra! hpos
    have lower : ∀ m ≥ n, C.Q (X x n-X y n) ≤ C.Q (X x m-X y m) := by
      intro m hm
      induction m,hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact ih.trans (cone_step C b sc m (ax m hm) (ay m hm) (hpos.le.trans ih))
    have hc : Continuous C.Q := C.B.continuous.inner continuous_id
    have ht : Tendsto (fun m => C.Q (X x m-X y m)) atTop (𝓝 0) := by
      simpa [Cone.Q,Function.comp_def] using (hc.tendsto (p-p)).comp (hx.2.sub hy.2)
    exact hpos.not_ge (ge_of_tendsto ht (eventually_atTop.mpr ⟨n,lower⟩))

/-- Part (iii) for deterministic variable-step gradient descent. -/
theorem gd_ae (h : ContDiff ℝ 2 L) (b : HessBound L M) (sc : Schedule M u η)
    (hs : IsClosed S) (hi : StepInvariant S L η) (hb : ∃ b, ∀ x ∈ S, b ≤ L x)
    (iso : Isolated L S)
    (neg : ∀ a ∈ S, gradient L a = 0 → ∃ v, ⟪fderiv ℝ (gradient L) a v,v⟫ < (0:ℝ)) :
    μ {x ∈ S | ¬ Tendsto (fun n => ‖iterate L η x n‖) atTop atTop} = 0 :=
  avoid μ h hs iso neg (iterate L η) (stays hi)
    (fun x hx => (gd_limits h b sc hi hb x hx).1)
    (fun x hx => (gd_limits h b sc hi hb x hx).2)
    (fun _ _ _ C => gd_null μ h b sc C)

theorem gd_probability (h : ContDiff ℝ 2 L) (b : HessBound L M) (sc : Schedule M u η)
    (hs : IsClosed S) (hi : StepInvariant S L η) (hb : ∃ b, ∀ x ∈ S, b ≤ L x)
    (iso : Isolated L S)
    (neg : ∀ a ∈ S, gradient L a = 0 → ∃ v, ⟪fderiv ℝ (gradient L) a v,v⟫ < (0:ℝ))
    (ν : Measure E) (ac : ν ≪ μ) :
    ν S ≤ ν {x | Tendsto (fun n => ‖iterate L η x n‖) atTop atTop} :=
  probability μ ν ac (gd_ae μ h b sc hs hi hb iso neg)
end Divergence.Saddle
