import Divergence.Inward
import Divergence.Prediction
import Divergence.Geometry

/-! Root drift with a variable non-root block. The compact space K
can be the closure of the normalized lifts. The functions D and B
on it are the negative gradient components in the pivot and signed
framing directions. -/
open Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.Root

section
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Vary only the root, with all descendant weights fixed. The
derivative of d disappears on pairing with a tangent gradient. -/
theorem normalization (A : V →L[ℝ] W) (v u : V) (G : W) (D : ℝ)
    (f : W → ℝ → ℝ) (d : ℝ → ℝ) (δ : ℝ)
    (hd : HasDerivAt d δ 0)
    (tangent : ⟪d 0 • A v,G⟫ + d 0 * D = 0) (pos : 0 < d 0)
    (pairing : ∀ (r : ℝ → W) (y : W), r 0 = d 0 • A v → HasDerivAt r y 0 →
      HasDerivAt (fun t => f (r t) (d t)) (-(⟪y,G⟫ + δ * D)) 0) :
    HasDerivAt (fun t => f (d t • A (v + t • u)) (d t)) (-(d 0 * ⟪A u,G⟫)) 0 := by
  have lin : HasDerivAt (fun t : ℝ => A (v + t • u)) (A u) 0 := by
    simpa only [Function.comp_def,one_smul] using (A.hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add v))
  have eq := pairing _ _ (by simp) (hd.smul lin)
  rw [real_inner_smul_left] at tangent
  have ht : ⟪A v,G⟫ + D = 0 :=
    (mul_eq_zero.mp (by rw [mul_add]; exact tangent : d 0 * (⟪A v,G⟫ + D) = 0)).resolve_left pos.ne'
  simp only [zero_smul,add_zero,inner_add_left,real_inner_smul_left] at eq
  convert! eq using 1
  linarith [congrArg (fun z => δ * z) ht]
end

section
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {p : ℝ → K} {d D β B : K → ℝ} {V w : ℝ → ℝ}

/-- Convert the time lower bound for d and compact negativity into
unbounded root norm and convergence to the missing face. -/
theorem face {k : ℝ} (hk : 0 < k) (hD : Continuous D) (hneg : ∀ x, D x < 0)
    (h : ∀ᶠ t in atTop, k / t ≤ d (p t) ∧ d (p t) ^ 2 * V t ≤ 1 ∧
      HasDerivAt V (-2 * d (p t) * D (p t)) t) :
    Tendsto V atTop atTop ∧ Tendsto (fun t => d (p t)) atTop (𝓝 0) := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn ⟨p 0,mem_univ _⟩ hD.continuousOn
  have q : 0 < -2 * D a := by linarith [hneg a]
  have hv : Tendsto V atTop atTop := by
    refine Inward.log_growth (d := fun t => -2 * d (p t) * D (p t)) fun _ _ =>
      ⟨_,mul_pos q hk,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with t ht ht0
    refine ⟨ht.2.2, fun _ => ?_⟩
    rw [mul_div_assoc]
    have m := ha (mem_univ (p t))
    change D (p t) ≤ D a at m
    linarith only [mul_le_mul_of_nonneg_left ht.1 q.le,
      mul_le_mul_of_nonneg_left m ((div_pos hk ht0).le.trans ht.1)]
  refine ⟨hv,Metric.tendsto_nhds.mpr ?_⟩
  intro e he
  filter_upwards [h,hv.eventually (eventually_gt_atTop (1/e^2))] with t ht hh
  rw [Real.dist_eq,sub_zero]
  by_contra! hbad
  have l : e^2 ≤ d (p t)^2 := by simpa using pow_le_pow_left₀ he.le hbad 2
  have a := (div_lt_iff₀ (sq_pos_of_pos he)).mp hh
  linarith [mul_le_mul_of_nonneg_right l ((by positivity : 0 ≤ 1/e^2).trans hh.le),ht.2.1]

/-- The signed framing component diverges. At late times with bounded
w the lifted state must have both d and β near zero. -/
theorem signed {k : ℝ} (hk : 0 < k)
    (hd : Continuous d) (hb : Continuous β) (hB : Continuous B)
    (pos : ∀ x, d x = 0 → β x = 0 → 0 < B x)
    (lim : Tendsto (fun t => d (p t)) atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, k / t ≤ d (p t) ∧ 0 ≤ w t ∧ β (p t) = d (p t) * w t ∧
      HasDerivAt w (d (p t) * B (p t)) t) :
    Tendsto w atTop atTop := by
  let f := fun x => max (|d x| + |β x|) (B x)
  have cf : Continuous f := (hd.abs.add hb.abs).max hB
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn ⟨p 0,mem_univ _⟩ cf.continuousOn
  have hp : 0 < f a := by
    unfold f
    by_cases hx : d a = 0
    · by_cases hy : β a = 0
      · exact lt_max_of_lt_right (pos a hx hy)
      · exact lt_max_of_lt_left (add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hy))
    · exact lt_max_of_lt_left (add_pos_of_pos_of_nonneg (abs_pos.mpr hx) (abs_nonneg _))
  refine Inward.log_growth (d := fun t => d (p t) * B (p t)) fun M hM =>
    ⟨_,mul_pos hp hk,?_⟩
  have small : Tendsto (fun t => d (p t) * (1 + M)) atTop (𝓝 0) := by
    simpa using lim.mul_const (1 + M)
  filter_upwards [h,small.eventually (gt_mem_nhds hp),eventually_gt_atTop 0] with t ht hs ht0
  obtain ⟨l,hw,hb',der⟩ := ht
  have dn := (div_pos hk ht0).le.trans l
  refine ⟨der, fun hm => ?_⟩
  have b : f a ≤ B (p t) := by
    rcases le_max_iff.mp (show f a ≤ max (|d (p t)| + |β (p t)|) (B (p t)) from
      ha (mem_univ _)) with m|m
    · rw [hb',abs_of_nonneg dn,abs_of_nonneg (mul_nonneg dn hw)] at m
      linarith [mul_le_mul_of_nonneg_left hm dn]
    · exact m
  rw [mul_div_assoc,mul_comm (d (p t))]
  exact mul_le_mul b l (div_pos hk ht0).le (hp.le.trans b)
end

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [ProperSpace E] [TopologicalSpace K] [CompactSpace K]

/-- Proposition 4(i) with the root equations written as directional
derivatives. The model lift P is used only on S, with values in K. -/
theorem divergence {L : E → ℝ} {S : Set E} (P : E → K) (d D : K → ℝ) (V : E → ℝ)
    (hL : ContDiff ℝ 2 L) (cl : IsClosed S)
    (inv : Flow.ForwardInvariant S (fun x => -gradient L x))
    (hb : ∃ b, ∀ x ∈ S, b ≤ L x)
    (hd : Continuous d) (hD : Continuous D) (neg : ∀ a, D a < 0)
    (C : ℝ) (hp : 0 < C)
    (norm : ∀ x ∈ S, 0 < d (P x) ∧ 1 ≤ C * (1 + ‖x‖^2) * d (P x) ∧
      d (P x)^2 * V x ≤ 1)
    (vel : ∀ x ∈ S, Barrier.along L V x (-2 * d (P x) * D (P x)))
    {x : E} (hx : x ∈ S) :
    ∃ θ : ℝ → E, θ 0 = x ∧ (∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t) ∧
      (∀ t, 0 ≤ t → θ t ∈ S) ∧ Tendsto (fun t => ‖θ t‖) atTop atTop ∧
      Tendsto (fun t => V (θ t)) atTop atTop ∧
      Tendsto (fun t => d (P (θ t))) atTop (𝓝 0) ∧
      ∀ (w : E → ℝ) (β B : K → ℝ), Continuous β → Continuous B →
        (∀ a, d a = 0 → β a = 0 → 0 < B a) →
        (∀ y ∈ S, 0 ≤ w y ∧ β (P y) = d (P y) * w y ∧
          Barrier.along L w y (d (P y) * B (P y))) →
        Tendsto (fun t => w (θ t)) atTop atTop := by
  have nc (y) (hy : y ∈ S) : gradient L y ≠ 0 := by
    intro hz
    have der := vel y hy (fun _ => y) 0 rfl (by rw [hz,neg_zero]; exact hasDerivAt_const _ _)
    have hzero := der.unique (hasDerivAt_const _ _)
    exact (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num : (-2:ℝ) < 0)
      (norm y hy).1) (neg _)).ne' hzero
  obtain ⟨θ,h0,sol,stay,div,_⟩ := Flow.global_divergence hL cl inv hb nc hx
  obtain ⟨b,hb⟩ := hb
  have sub := Prediction.norm_sq_sublinear
    (fun y => (hL.differentiable (by decide) y).hasGradientAt) sol
      (fun t ht => hb _ (stay t ht))
  have low : ∀ᶠ t in atTop, 0 ≤ t ∧ (1 / (2*C)) / t ≤ d (P (θ t)) := by
    filter_upwards [eventually_gt_atTop (1:ℝ),sub.eventually (gt_mem_nhds zero_lt_one)]
      with t ht h
    have ht0 : 0 < t := by linarith
    obtain ⟨a,b,_⟩ := norm _ (stay t ht0.le)
    have l := (div_lt_iff₀ ht0).mp h
    refine ⟨ht0.le,?_⟩
    rw [div_le_iff₀ ht0,div_le_iff₀ (by positivity)]
    have e : C * (1 + ‖θ t‖^2) ≤ 2*C*t := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : 1 + ‖θ t‖^2 ≤ 2*t) hp.le]
    linarith [mul_le_mul_of_nonneg_right e a.le]
  obtain ⟨hv,hf⟩ := face (p := fun t => P (θ t)) (V := fun t => V (θ t)) (d := d)
    (by positivity : 0 < 1 / (2*C)) hD neg (low.mono fun t ht =>
      ⟨ht.2,(norm _ (stay t ht.1)).2.2,vel _ (stay t ht.1) θ t rfl (sol t ht.1)⟩)
  refine ⟨θ,h0,sol,stay,div,hv,hf,?_⟩
  intro w β B hβ hB ha hw
  refine signed (by positivity : 0 < 1 / (2*C)) hd hβ hB ha hf ?_
  filter_upwards [low] with t ht
  obtain ⟨nw,eq,ds⟩ := hw _ (stay t ht.1)
  exact ⟨ht.2,nw,eq,ds θ t rfl (sol t ht.1)⟩

end Divergence.Root
