import Divergence.ReferenceTanhNetwork
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The full-measure subsets obtained in the fixed-reference proof are
relatively dense in the indicated open domains. Smoothness also gives
uniqueness of the trajectory on every forward interval, hence the same
asymptotic conclusions for every solution from a certified start. -/

open Set Filter MeasureTheory Topology Module
noncomputable section
namespace Divergence.ReferenceFlows

open ReferenceAnalytic ReferenceRank ReferenceNetwork ReferenceOriginal ReferenceField
  ReferenceGeneric ReferenceOrthogonal

section Density

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

def Typical (μ : Measure E) (S : Set E) (p : E → Prop) :=
  ∃ U : Set E, IsOpen U ∧ S ⊆ closure U ∧ μ (S \ U) = 0 ∧ ∀ x ∈ U, x ∈ S ∧ p x

theorem dense {μ : Measure E} [μ.IsOpenPosMeasure] {S : Set E} {p q : E → Prop}
    (ho : IsOpen S) (h : Generic μ S p) (imp : ∀ x ∈ S, p x → q x) :
    Typical μ S q := by
  obtain ⟨U,op,full,hU⟩ := h
  have hz : μ (S \ U) = 0 := by
    rw [ae_iff] at full
    simp only [Classical.not_imp] at full
    exact full
  refine ⟨U,op,?_,hz,fun x hx => ⟨(hU x hx).1,imp x (hU x hx).1 (hU x hx).2⟩⟩
  intro x hx
  by_contra hc
  have pos := (ho.inter isClosed_closure.isOpen_compl).measure_pos μ
    (show (S ∩ (closure U)ᶜ).Nonempty from ⟨x,hx,hc⟩)
  have sub : S ∩ (closure U)ᶜ ⊆ S \ U := fun _ h => ⟨h.1,fun m => h.2 (subset_closure m)⟩
  exact pos.ne' (measure_mono_null sub hz)

end Density

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def Solution (L : E → ℝ) (x : E) (α : ℝ → E) :=
  α 0 = x ∧ ∀ t, 0 ≤ t → HasDerivAt α (-_root_.gradient L (α t)) t

/-- A C² objective determines a unique trajectory at nonnegative times. -/
theorem unique {L : E → ℝ} (hl : ContDiff ℝ 2 L) {α β : ℝ → E} {x : E}
    (ha : Solution L x α) (hb : Solution L x β) : EqOn α β (Ici 0) := by
  let v := fun p => -_root_.gradient L p
  have hg : ContDiff ℝ 1 (_root_.gradient L) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hl.fderiv_right (by decide))
  have hv : ContDiff ℝ 1 v := hg.neg
  intro t ht
  have ca : ContinuousOn α (Icc 0 t) := fun r hr => (ha.2 r hr.1).continuousAt.continuousWithinAt
  have cb : ContinuousOn β (Icc 0 t) := fun r hr => (hb.2 r hr.1).continuousAt.continuousWithinAt
  let K := (α '' Icc 0 t) ∪ (β '' Icc 0 t)
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn ca).union
    (isCompact_Icc.image_of_continuousOn cb)
  obtain ⟨k, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    hv.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => v) (s := fun _ => K)
    (fun _ _ => hLip) ca
    (fun r hr => (ha.2 r hr.1).hasDerivWithinAt)
    (fun r hr => Or.inl ⟨r, Ico_subset_Icc_self hr, rfl⟩) cb
    (fun r hr => (hb.2 r hr.1).hasDerivWithinAt)
    (fun r hr => Or.inr ⟨r, Ico_subset_Icc_self hr, rfl⟩)
    (ha.1.trans hb.1.symm) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)

end Flow

variable {T X : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {N : ℕ} {g : T → X → ℝ} {D : Set X} {x : Inputs X N} {t : T} {y : V N}

/-- The cube-root law implies divergence of the coefficient itself. -/
theorem explosion {u : ℝ → ℝ} {κ : ℝ} (hk : 0 < κ)
    (hr : Tendsto (fun s => |u s| / (3*κ*s)^((1:ℝ)/3)) atTop (𝓝 1)) :
    Tendsto (fun s => |u s|) atTop atTop := by
  have hx : Tendsto (fun s : ℝ => 3*κ*s) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (by positivity) tendsto_id
  have hh : Tendsto (fun s : ℝ => (3*κ*s)^((1:ℝ)/3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hx
  apply (hr.pos_mul_atTop zero_lt_one hh).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  exact div_mul_cancel₀ _ (by positivity)

/-- The coefficient, the original sample predictions and the empirical
loss along every forward gradient flow from an open set of starts. -/
def Asymptotics [CompleteSpace T] (g : T → X → ℝ) (x : Inputs X N) (t : T) (y : V N) :=
  let L := empirical g x t y
  let p := fit g x t y
  let m := ‖p - embed N y‖^2/2
  (∃ q, L q < m) ∧
  ∃ κ > (0:ℝ), ∃ U : Set (State T), IsOpen U ∧ U.Nonempty ∧
    ∀ b ∈ U, (∃ α, Solution L b α) ∧ ∀ α, Solution L b α →
      Tendsto (fun s => L (α s)) atTop (𝓝 m) ∧
      Tendsto (fun s => prediction g x t (α s)) atTop (𝓝 p) ∧
      Tendsto (fun s => |coeff (α s)|) atTop atTop ∧
      Tendsto (fun s => |coeff (α s)| / (3*κ*s)^((1:ℝ)/3)) atTop (𝓝 1)

theorem all_solutions [CompleteSpace T]
    (hs : ContDiff ℝ 2 (empirical g x t y)) (h : Conclusion g x t y) :
    Asymptotics g x t y := by
  obtain ⟨hq,κ,hκ,U,ho,hn,hU⟩ := h
  refine ⟨hq,κ,hκ,U,ho,hn,?_⟩
  intro b hb
  obtain ⟨α,hb,sol,hL,hp,ha⟩ := hU b hb
  have hα : Solution (empirical g x t y) b α := ⟨hb,sol⟩
  refine ⟨⟨α,hα⟩,?_⟩
  intro β hβ
  have e : α =ᶠ[atTop] β := (eventually_ge_atTop (0:ℝ)).mono fun _ h => unique hs hα hβ h
  exact ⟨hL.congr' (e.mono fun _ r => by rw [r]),hp.congr' (e.mono fun _ r => by rw [r]),
    (explosion (u := fun s => coeff (α s)) hκ ha).congr' (e.mono fun _ r => by rw [r]),
    ha.congr' (e.mono fun _ r => by rw [r])⟩

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 500000 in
theorem empirical_smooth
    (ha : ∀ b u, u ∈ D → AnalyticAt ℝ (Function.uncurry g) (b,u))
    (hx : x ∈ domain D N) : ContDiff ℝ 2 (empirical g x t y) := by
  have hg (i : Fin N) : ContDiff ℝ 2 (fun w : State T => g (theta w) (x i)) := by
    have hc : AnalyticOnNhd ℝ (fun b => g b (x i)) univ :=
      fun b _ => (ha b _ (hx i)).comp (f := fun a => (a, x i)) (analyticAt_id.prod analyticAt_const)
    exact hc.contDiff.comp (theta (T := T)).contDiff
  unfold empirical
  refine ContDiff.div_const ?_ 2
  refine ContDiff.sum (f := fun i w => (coeff w * (g (theta w) (x i) - g t (x i)) - y i)^2) ?_
  intro i _
  exact (((coeff (T := T)).contDiff.mul ((hg i).sub contDiff_const)).sub contDiff_const).pow 2

variable [FiniteDimensional ℝ T] [FiniteDimensional ℝ X]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSpace X] [BorelSpace X]

/-- The fixed-reference proposition with both relative density and
full measure, in the original prediction and parameter coordinates.
For each start in the open region, a global solution exists and every
such solution has the stated limits. -/
theorem fixed_network
    (μ : Measure (Inputs X N)) [μ.IsAddHaarMeasure]
    (ν : Measure T) [ν.IsAddHaarMeasure] (ρ : Measure (V N)) [ρ.IsAddHaarMeasure]
    (ho : IsOpen D) (hc : IsPreconnected D)
    (g : T → X → ℝ) (ha : ∀ t x, x ∈ D → AnalyticAt ℝ (Function.uncurry g) (t,x))
    (b : T) (hinf : ¬ Module.Finite ℝ
      (Submodule.span ℝ (range fun t (x : D) => g t x.val - g b x.val)))
    (dim : finrank ℝ T < N) :
    Typical ν univ (fun t => Typical (μ.prod ρ) (domain D N ×ˢ univ)
      (fun p => Asymptotics g p.1 t p.2)) := by
  have gen := ReferenceComplete.fixed_network μ ν ρ ho hc g ha b hinf dim
  have op : IsOpen (domain D N) := by
    rw [show domain D N = Set.pi univ (fun _ => D) by ext; simp [domain,Set.mem_pi]]
    exact isOpen_set_pi finite_univ (fun _ _ => ho)
  refine dense isOpen_univ gen fun t _ h => dense (op.prod isOpen_univ) h ?_
  exact fun p hp c => all_solutions (empirical_smooth ha hp.1) c

open ReferenceDense

/-- Specialization to positive-depth fully connected tanh networks
with a linear output and a bias in every hidden neuron. -/
theorem fully_connected {n m : ℕ} {D : Set (ReferenceDense.Vector n)} (layers : List ℕ)
    [MeasurableSpace (Weights n (m::layers))] [BorelSpace (Weights n (m::layers))]
    (μ : Measure (Inputs (ReferenceDense.Vector n) N)) [μ.IsAddHaarMeasure]
    (ν : Measure (Weights n (m::layers))) [ν.IsAddHaarMeasure]
    (ρ : Measure (V N)) [ρ.IsAddHaarMeasure] (ho : IsOpen D) (hc : IsConnected D)
    (dim : Fintype.card (ReferenceDense.Index n (m::layers)) < N) :
    Typical ν univ (fun t => Typical (μ.prod ρ) (domain D N ×ˢ univ)
      (fun p => Asymptotics (network n (m::layers)) p.1 t p.2)) := by
  exact fixed_network μ ν ρ ho hc.isPreconnected
    (network n (m::layers)) (fun t x _ => analytic _ _ t x)
    0 (ReferenceTanhNetwork.infinite ho hc.nonempty layers 0) (by rwa [finrank_euclideanSpace])

end Divergence.ReferenceFlows