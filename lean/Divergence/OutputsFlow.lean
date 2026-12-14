import Divergence.OutputsGrowth
import Divergence.Barrier

/-! The invariant region for two outputs can be described simply by
a low loss and a nonpositive scalar pairing. Near the matrix optimum
the separation estimate keeps this pairing strictly negative. -/
open Filter Set Topology
noncomputable section
namespace Divergence.OutputsFlow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A single finite choice of feature scale improves strictly on the
limiting loss. Reversing its sign and shrinking it gives an interior start. -/
theorem scales {F : Type*} (L p gap h ρ : F → ℝ) (m C b δ : ℝ)
    (hb : 0 < b) (hd : 0 < δ)
    (id : ∀ x, L x = m + gap x + h x ^ 2 / 2 - p x)
    (near : ∀ x, gap x ≤ δ → b < |ρ x * p x| ∧ |ρ x * h x| ≤ C)
    (approx : ∀ e > 0, ∃ x, gap x < e)
    (scale : ∀ x, ρ x * p x ≠ 0 → ∀ s : ℝ, s ≠ 0 →
      ∃ u, gap u = gap x ∧ h u ^ 2 = (s * (ρ x * h x)) ^ 2 ∧ p u = s * |ρ x * p x|) :
    (∃ a, L a < m + δ ∧ p a < 0) ∧ ∃ v, L v < m := by
  let s := b / (1 + C ^ 2)
  have hs : 0 < s := by unfold s; positivity
  have hc : s * C ^ 2 < b := by
    have := div_mul_cancel₀ b (by positivity : 1 + C ^ 2 ≠ 0)
    change s * (1 + C ^ 2) = b at this
    linarith
  obtain ⟨x,hx⟩ := approx (min δ (s * b / 2)) (by positivity)
  obtain ⟨he,hf⟩ := lt_min_iff.mp hx
  obtain ⟨hp,hn⟩ := near x he.le
  have nz := abs_pos.mp (hb.trans hp)
  constructor
  · have lim : Tendsto (fun t => gap x + (t * (ρ x * h x))^2 / 2 - t * |ρ x * p x|)
        (𝓝[<] (0:ℝ)) (𝓝 (gap x)) := by
      have co : Continuous (fun t : ℝ => gap x + (t * (ρ x * h x))^2 / 2 - t * |ρ x * p x|) := by
        fun_prop
      simpa only [zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,sub_zero] using
        (co.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    have ht0 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    obtain ⟨t,ht,lt⟩ := (ht0.and (lim.eventually (gt_mem_nhds he))).exists
    obtain ⟨a,ha,ha',ha''⟩ := scale x nz t (ne_of_lt ht)
    refine ⟨a,?_,ha''.trans_lt (mul_neg_of_neg_of_pos ht (hb.trans hp))⟩
    rw [id,ha,ha',ha'']
    linarith
  · obtain ⟨a,ha,ha',ha''⟩ := scale x nz s hs.ne'
    refine ⟨a,?_⟩
    rw [id,ha,ha',ha'',mul_pow]
    have hq := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [sq_abs] at hq
    linarith only [hf,mul_lt_mul_of_pos_left hp hs,mul_lt_mul_of_pos_left hc hs,
      mul_le_mul_of_nonneg_left hq (sq_nonneg s)]

set_option maxHeartbeats 800000 in
/-- Separation and the balance identity imply the two-output conclusion. -/
theorem dynamics [ProperSpace E] (L p gap h ρ D : E → ℝ) (m C b δ : ℝ)
    (hb : 0 < b) (hd : 0 < δ)
    (hL : ContDiff ℝ 2 L) (hp : Continuous p)
    (id : ∀ x, L x = m + gap x + h x ^ 2 / 2 - p x)
    (low : ∀ x, 0 ≤ gap x) (pos : 0 ≤ m)
    (hr : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ ‖x‖ ∧ D x ≤ ρ x ^ 2)
    (near : ∀ x, gap x ≤ δ → b < |ρ x * p x| ∧ |ρ x * h x| ≤ C)
    (drift : ∀ x, Barrier.along L D x (h x ^ 2 - p x))
    (start : ∃ a, L a < m + δ ∧ p a < 0) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ ∀ a ∈ V,
      ∃ θ : ℝ → E, θ 0 = a ∧ (∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t) ∧
        Tendsto (fun t => ρ (θ t)) atTop atTop ∧ Tendsto (fun t => h (θ t)) atTop (𝓝 0) ∧
        ∃ l ≥ m, Tendsto (fun t => L (θ t)) atTop (𝓝 l) := by
  let S := Barrier.region {x | p x ≤ 0} L (fun _ => 0) (fun _ : Empty => fun _ => 0) 0 m δ
  have sub (x : E) (hx : x ∈ S) : m ≤ L x ∧ gap x ≤ δ ∧ 0 < ρ x ∧ p x < 0 ∧
      b ≤ (h x ^ 2 - p x) * ρ x := by
    have p0 : p x ≤ 0 := hx.1
    have el := hx.2.1
    have eg : gap x ≤ δ := by linarith [id x,sq_nonneg (h x)]
    have he := (near x eg).1
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hr x).1 p0)] at he
    have pr : 0 < ρ x := (hr x).1.lt_of_ne (by intro z; rw [← z,zero_mul,neg_zero] at he; linarith)
    have pn : p x < 0 := p0.lt_of_ne (by intro z; rw [z,mul_zero,neg_zero] at he; linarith)
    exact ⟨by linarith [id x,low x,sq_nonneg (h x)],eg,pr,pn,
      by linarith [mul_nonneg (sq_nonneg (h x)) pr.le]⟩
  have cl : IsClosed S := Barrier.closed (isClosed_le hp continuous_const)
    hL.continuous continuous_const (fun _ => continuous_const)
  have inv : Flow.ForwardInvariant S (fun x => -gradient L x) := by
    refine Barrier.invariant (isClosed_le hp continuous_const) (hL.differentiable (by decide))
      continuous_const (fun _ => continuous_const) ?_ ?_
    · intro _ _ t _ _
      exact hasDerivAt_const t _
    · intro x hx
      filter_upwards [hp.continuousAt.eventually (gt_mem_nhds (sub x hx).2.2.2.1)] with y hy
      exact ⟨le_of_lt hy,fun j => nomatch j⟩
  have nc (x : E) (hx : x ∈ S) : gradient L x ≠ 0 := by
    intro hz
    have d := drift x (fun _ => x) 0 rfl
      (by rw [hz, neg_zero]; exact hasDerivAt_const _ _)
    have z := d.unique (hasDerivAt_const _ _)
    linarith [sq_nonneg (h x),(sub x hx).2.2.2.1]
  obtain ⟨a,h1,h2⟩ := start
  refine ⟨interior S, isOpen_interior,⟨a,Barrier.inside hL.continuous continuous_const
    (fun _ => continuous_const) (mem_interior_iff_mem_nhds.mpr
      (hp.continuousAt.preimage_mem_nhds (Iic_mem_nhds h2))) (by linarith) (by simpa using hd)
        (fun j => nomatch j)⟩,?_⟩
  intro x hx
  obtain ⟨θ,h0,sol,stay,_,_⟩ := Flow.global_divergence hL cl inv
    ⟨m,fun x hx => (sub x hx).1⟩ nc (interior_subset hx)
  have div := OutputsGrowth.diverges (hL.differentiable (by decide)) sol
    (fun t ht => pos.trans (sub _ (stay t ht)).1) (fun t => ρ (θ t))
    (fun t => D (θ t)) (fun t => h (θ t)^2 - p (θ t)) b hb
    (fun t ht => ⟨(sub _ (stay t ht)).2.2.1,(hr _).2.1⟩)
    (fun t ht => ⟨drift _ θ t rfl (sol t ht),(sub _ (stay t ht)).2.2.2.2,(hr _).2.2⟩)
  refine ⟨θ,h0,sol,div,?_,?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [eventually_ge_atTop (0:ℝ),div.eventually (eventually_gt_atTop (C / ε))]
      with t ht hh
    rw [Real.dist_eq,sub_zero]
    have hb' := (near _ (sub _ (stay t ht)).2.1).2
    rw [abs_mul,abs_of_nonneg (hr _).1] at hb'
    exact lt_of_mul_lt_mul_left (hb'.trans_lt ((div_lt_iff₀ he).mp hh)) (hr _).1
  · let f := fun t => L (θ (max t 0))
    have mono : Antitone f := by
      intro a b hab
      have hab' := max_le_max hab (le_refl (0:ℝ))
      have ha : 0 ≤ max a 0 := le_max_right _ _
      rcases hab'.eq_or_lt with hall|hlt
      · simp only [f,hall,le_refl]
      · have d := Flow.displacement_sq_le
          (fun x => ((hL.differentiable (by decide)) x).hasGradientAt)
          hlt.le (fun t ht => sol t (ha.trans ht.1))
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans d)
          (sub_pos.mpr hlt))
    have lo (t : ℝ) : m ≤ f t := (sub _ (stay _ (le_max_right t 0))).1
    refine ⟨iInf f,le_ciInf lo,(tendsto_atTop_ciInf mono
      ⟨m,forall_mem_range.mpr lo⟩).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [f,max_eq_left ht]

end Divergence.OutputsFlow
