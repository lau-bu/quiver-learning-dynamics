import Divergence.Root
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Root velocities for the pullback of a sphere loss. R selects the
root weights and I inserts a root direction in the full parameter space.
A is held fixed only when those weights vary. At other states it may
depend on every non-root parameter. -/

open Filter Topology Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.RootVelocity

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The differential of f agrees on tangent vectors with the negative
of the pairing with (G,D). No radial derivative is prescribed. -/
structure SphereGradient (f : W → ℝ → ℝ) (r : W) (d : ℝ) (G : W) (D : ℝ) : Prop where
  unit : ‖r‖^2 + d^2 = 1
  tangent : ⟪r,G⟫ + d*D = 0
  pairing : ∀ (y : ℝ → W) (z : ℝ → ℝ) (u : W) (δ : ℝ), y 0 = r → z 0 = d →
    HasDerivAt y u 0 → HasDerivAt z δ 0 → (∀ᶠ t in 𝓝 0, ‖y t‖^2 + z t^2 = 1) →
    HasDerivAt (fun t => f (y t) (z t)) (-(⟪u,G⟫ + δ*D)) 0

/-- Reciprocal length of an unnormalized root. -/
def scale (r : W) (d : ℝ) := (√(‖r‖^2 + d^2))⁻¹

/-- The pivot coordinate in the positive chart. -/
def pivot (A : V →L[ℝ] W) (v : V) := scale (A v) 1

/-- Radially constant extension of a function on the unit sphere. -/
def radial (f : W → ℝ → ℝ) (y : W) (z : ℝ) :=
  f (scale y z • y) (scale y z * z)

variable {r G : W} {d D : ℝ} {f : W → ℝ → ℝ}

theorem unit (y : W) (z : ℝ) (h : 0 < ‖y‖^2 + z^2) :
    ‖scale y z • y‖^2 + (scale y z * z)^2 = 1 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,← mul_add]
  unfold scale
  rw [inv_pow,sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem radial_unit (h : ‖r‖^2 + d^2 = 1) : radial f r d = f r d := by
  simp [radial,scale,h]

theorem positive (A : V →L[ℝ] W) (v : V) : 0 < pivot A v := by
  unfold pivot scale
  positivity

theorem norm_bound (A : V →L[ℝ] W) (v : V) (h : ‖v‖ ≤ ‖A v‖) :
    pivot A v ^ 2 * ‖v‖ ^ 2 ≤ 1 := by
  unfold pivot scale
  rw [inv_pow,sq_sqrt (by positivity),inv_mul_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg v]

/-- In the radial extension only the tangential part of an arbitrary
velocity contributes to the differential. -/
theorem radial_pairing (h : SphereGradient f r d G D)
    {y : ℝ → W} {z : ℝ → ℝ} {u : W} {δ : ℝ}
    (e : y 0 = r) (a : z 0 = d) (hy : HasDerivAt y u 0) (hz : HasDerivAt z δ 0) :
    HasDerivAt (fun t => radial f (y t) (z t)) (-(⟪u,G⟫ + δ*D)) 0 := by
  let ρ := fun t => scale (y t) (z t)
  have e0 : ‖y 0‖^2 + z 0^2 = 1 := by rw [e,a,h.unit]
  have h0 : ρ 0 = 1 := by simp [ρ,scale,e0]
  have p := hy.norm_sq.fun_add (hz.pow 2)
  have pp : 0 < ‖y 0‖^2 + z 0^2 := by rw [e0]; norm_num
  obtain ⟨b,db⟩ : ∃ b, HasDerivAt ρ b 0 :=
    ⟨_,(p.sqrt pp.ne').inv (sqrt_pos.mpr pp).ne'⟩
  have sphere : ∀ᶠ t in 𝓝 0, ‖ρ t • y t‖^2 + (ρ t * z t)^2 = 1 := by
    filter_upwards [p.continuousAt.eventually (lt_mem_nhds pp)] with t ht
    exact unit (y t) (z t) ht
  have q := h.pairing _ _ _ _ (by simp [h0,e]) (by simp [h0,a])
    (db.smul hy) (db.fun_mul hz) sphere
  simp only [e,a,h0,one_smul,one_mul,inner_add_left,real_inner_smul_left] at q
  convert! q using 1
  linarith [congrArg (fun z => b*z) h.tangent]

/-- The actual fixed-chart pivot is differentiable in every root direction. -/
theorem pivot_deriv (A : V →L[ℝ] W) (v u : V) :
    ∃ δ, HasDerivAt (fun t : ℝ => pivot A (v + t • u)) δ 0 := by
  have p := A.hasFDerivAt.comp_hasDerivAt 0 (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add v)
  have r := p.norm_sq.add_const ((1:ℝ)^2)
  exact ⟨_,(r.sqrt (by dsimp; positivity)).inv (by dsimp; positivity)⟩

/-- The negative sphere gradient gives a strictly decreasing normalized
variation even when the pivot is zero and no fixed coordinates exist. -/
theorem descent (h : SphereGradient f r d G D) (hD : D ≠ 0) :
    ∃ (q : ℝ → W) (z : ℝ → ℝ), q 0 = r ∧ z 0 = d ∧
      HasDerivAt q G 0 ∧ HasDerivAt z D 0 ∧
      (∀ t, ‖q t‖^2 + z t^2 = 1) ∧
      HasDerivAt (fun t => f (q t) (z t)) (-(‖G‖^2 + D^2)) 0 ∧
      ∀ᶠ t in 𝓝[>] 0, f (q t) (z t) < f r d := by
  let y := fun t : ℝ => r + t • G
  let a := fun t : ℝ => d + t * D
  let ρ := fun t => scale (y t) (a t)
  have h0 : ρ 0 = 1 := by simp [ρ,scale,y,a,h.unit]
  have dy : HasDerivAt y G 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const G).const_add r
  have da : HasDerivAt a D 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const D).const_add d
  have der := radial_pairing h (by simp [y]) (by simp [a]) dy da
  rw [real_inner_self_eq_norm_sq,← sq] at der
  have length (t) : ‖y t‖^2 + a t^2 = 1 + t^2 * (‖G‖^2 + D^2) := by
    unfold y a
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith [h.unit,congrArg (fun x => t*x) h.tangent]
  have dρ : HasDerivAt ρ 0 0 := by
    have p := (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (‖G‖^2 + D^2)).const_add 1
    have u := (p.sqrt (by simp)).inv (by simp)
    unfold ρ scale
    simp_rw [length]
    simpa [Pi.inv_def,Pi.pow_apply] using! u
  refine ⟨fun t => ρ t • y t,fun t => ρ t * a t,by simp [h0,y],by simp [h0,a],
    ?_,?_,fun t => unit (y t) (a t) ?_,der,?_⟩
  · simpa only [zero_smul,h0,one_smul,add_zero] using! dρ.smul dy
  · simpa only [zero_mul,h0,one_mul,zero_add] using dρ.fun_mul da
  · rw [length]
    positivity
  · have dec := Inward.increase der.neg (by
      rw [neg_neg]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hD))
    filter_upwards [dec] with t ht
    have eq : radial f (y 0) (a 0) = f r d := by simp [radial,y,a,scale,h.unit]
    change -(radial f (y 0) (a 0)) < -radial f (y t) (a t) at ht
    rw [eq] at ht
    exact neg_lt_neg_iff.mp ht

/-- Pullback of a root loss under positive-pivot normalization. -/
def rootLoss (A : V →L[ℝ] W) (f : W → ℝ → ℝ) (v : V) :=
  f (pivot A v • A v) (pivot A v)

theorem derivative {A : V →L[ℝ] W} {v : V}
    (h : SphereGradient f (pivot A v • A v) (pivot A v) G D) (u : V) :
    HasDerivAt (fun t : ℝ => rootLoss A f (v + t • u)) (-(pivot A v * ⟪A u,G⟫)) 0 := by
  let z := fun t : ℝ => pivot A (v + t • u)
  have h0 : z 0 = pivot A v := by simp [z]
  obtain ⟨δ,hδ⟩ := pivot_deriv A v u
  have hδ' : HasDerivAt z δ 0 := hδ
  have hr := Root.normalization A v u G D (radial f) z δ hδ'
    (by rw [h0]; exact h.tangent) (by rw [h0]; exact positive A v)
    (fun y _ he hy => radial_pairing h (he.trans (by rw [h0])) h0 hy hδ')
  rw [h0] at hr
  apply hr.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  apply Eq.symm
  apply radial_unit
  simpa only [mul_one] using! unit (A (v + t • u)) 1 (by positivity)

variable [CompleteSpace E]
    {L : E → ℝ} {x : E} {R : E →L[ℝ] V} {I : V →L[ℝ] E} {A : V →L[ℝ] W}

/-- With the non-root parameters fixed, varying the full parameter by
I u changes the model only through the root normalization. -/
def Represents (R : E →L[ℝ] V) (I : V →L[ℝ] E) (L : E → ℝ) (x : E)
    (A : V →L[ℝ] W) (f : W → ℝ → ℝ) : Prop :=
  ∀ u : V, ∀ᶠ t in 𝓝 (0 : ℝ), L (x + t • I u) = rootLoss A f (R x + t • u)

/-- The root block of the Euclidean velocity is the scaled adjoint
of A applied to the free sphere gradient. -/
theorem block (proj : ∀ u y, ⟪I u,y⟫ = ⟪u,R y⟫)
    (hL : DifferentiableAt ℝ L x) (rep : Represents R I L x A f)
    (h : SphereGradient f (pivot A (R x) • A (R x)) (pivot A (R x)) G D) (u : V) :
    ⟪u,R (-gradient L x)⟫ = pivot A (R x) * ⟪A u,G⟫ := by
  let z := fun t : ℝ => x + t • I u
  have dz : HasDerivAt z (I u) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (I u)).const_add x
  have hg := hL.hasGradientAt.hasFDerivAt
  have eq : z 0 = x := by simp [z]
  rw [← eq] at hg
  have d := hg.comp_hasDerivAt 0 dz
  rw [eq,InnerProductSpace.toDual_apply_apply,real_inner_comm,proj] at d
  have ds := d.unique ((derivative h u).congr_of_eventuallyEq (rep u))
  rw [map_neg,inner_neg_right,ds,neg_neg]

/-- Both velocity hypotheses of Root.divergence follow from the pullback
identity and sphere differential. The signed vector e selects a framing entry. -/
theorem velocities (proj : ∀ u y, ⟪I u,y⟫ = ⟪u,R y⟫)
    (hL : DifferentiableAt ℝ L x) (rep : Represents R I L x A f)
    (h : SphereGradient f (pivot A (R x) • A (R x)) (pivot A (R x)) G D) (neg : D < 0) :
    Barrier.along L (fun y => ‖R y‖^2) x (-2 * pivot A (R x) * D) ∧
    ∀ e : V, Barrier.along L (fun y => ⟪e,R y⟫) x (pivot A (R x) * ⟪A e,G⟫) := by
  have update := block proj hL rep h
  constructor
  · intro θ t ht der
    exact (Geometry.root_drift (R ∘ θ) A.toLinearMap G _ t _ D (positive A (R x)) neg
      (R.hasFDerivAt.comp_hasDerivAt t der) update (by rw [Function.comp_apply,ht]; exact h.tangent)).1
  · intro e θ t _ der
    have v := (hasDerivAt_const t e).inner ℝ (R.hasFDerivAt.comp_hasDerivAt t der)
    simpa only [inner_zero_left,add_zero,update] using! v

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [ProperSpace E]

set_option maxHeartbeats 800000 in
/-- Fixed-data divergence for normalized roots. The chart expansion A
can vary with the descendants. On a signed framing axis e the corresponding
axis b is unchanged by A and its adjoint. Every point of K, hence every model
accumulation point, admits a strictly improving unit root variation. -/
theorem divergence {S : Set E} (P : E → K) (A : E → V →L[ℝ] W)
    (r G : K → W) (d D : K → ℝ) (f : K → W → ℝ → ℝ)
    (proj : ∀ u y, ⟪I u,y⟫ = ⟪u,R y⟫)
    (hL : ContDiff ℝ 2 L) (cl : IsClosed S)
    (inv : Flow.ForwardInvariant S (fun z => -gradient L z))
    (hf : Continuous (fun a => f a (r a) (d a)))
    (hr : Continuous r) (hd : Continuous d) (hG : Continuous G) (hD : Continuous D)
    (neg : ∀ a, D a < 0)
    (grad : ∀ a, SphereGradient (f a) (r a) (d a) (G a) (D a))
    (rep : ∀ y ∈ S, Represents R I L y (A y) (f (P y)))
    (lift : ∀ y ∈ S, d (P y) = pivot (A y) (R y) ∧ r (P y) = d (P y) • A y (R y))
    (expand : ∀ y ∈ S, ‖R y‖ ≤ ‖A y (R y)‖)
    (C : ℝ) (hp : 0 < C) (growth : ∀ y ∈ S, 1 ≤ C * (1 + ‖y‖^2) * d (P y))
    (hx : x ∈ S) :
    (∀ a, ∃ (q : ℝ → W) (z : ℝ → ℝ), q 0 = r a ∧ z 0 = d a ∧
      HasDerivAt q (G a) 0 ∧ HasDerivAt z (D a) 0 ∧
      (∀ t, ‖q t‖^2 + z t^2 = 1) ∧
      HasDerivAt (fun t => f a (q t) (z t)) (-(‖G a‖^2 + D a^2)) 0 ∧
      ∀ᶠ t in 𝓝[>] 0, f a (q t) (z t) < f a (r a) (d a)) ∧
    ∃ θ : ℝ → E, θ 0 = x ∧ (∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t) ∧
      (∀ (β : ℝ → E) (T : ℝ), β 0 = x →
        (∀ t ∈ Icc 0 T, HasDerivAt β (-gradient L (β t)) t) → EqOn θ β (Icc 0 T)) ∧
      (∀ t, 0 ≤ t → θ t ∈ S) ∧ Tendsto (fun t => ‖θ t‖) atTop atTop ∧
      Tendsto (fun t => ‖R (θ t)‖^2) atTop atTop ∧
      Tendsto (fun t => d (P (θ t))) atTop (𝓝 0) ∧
      ∀ (e : V) (b : W),
        (∀ y ∈ S, 0 ≤ ⟪e,R y⟫ ∧ A y e = b ∧ ∀ v, ⟪b,A y v⟫ = ⟪e,v⟫) →
        (∀ a, d a = 0 → ⟪b,r a⟫ = 0 → 0 < ⟪b,G a⟫) →
        Tendsto (fun t => ⟪e,R (θ t)⟫) atTop atTop := by
  refine ⟨fun a => descent (grad a) (neg a).ne,?_⟩
  have lb : ∃ m, ∀ y ∈ S, m ≤ L y := by
    obtain ⟨m,hm⟩ := (isCompact_univ.image hf).bddBelow
    refine ⟨m,fun y hy => hm ⟨P y,mem_univ _,?_⟩⟩
    have eq := (rep y hy 0).self_of_nhds
    change f (P y) (r (P y)) (d (P y)) = L y
    rw [(lift y hy).2,(lift y hy).1]
    simpa only [rootLoss,zero_smul,add_zero] using eq.symm
  have hnorm (y) (hy : y ∈ S) : 0 < d (P y) ∧ 1 ≤ C * (1 + ‖y‖^2) * d (P y) ∧
      d (P y)^2 * ‖R y‖^2 ≤ 1 := by
    refine ⟨?_,growth y hy,?_⟩
    · rw [(lift y hy).1]
      exact positive _ _
    · rw [(lift y hy).1]
      exact norm_bound _ _ (expand y hy)
  have hv (y) (hy : y ∈ S) :
      Barrier.along L (fun z => ‖R z‖^2) y (-2 * d (P y) * D (P y)) ∧
      ∀ e : V, Barrier.along L (fun z => ⟪e,R z⟫) y (d (P y) * ⟪A y e,G (P y)⟫) := by
    have hg := grad (P y)
    rw [(lift y hy).2,(lift y hy).1] at hg
    rw [(lift y hy).1]
    exact velocities proj (hL.differentiable (by decide) y) (rep y hy) hg (neg _)
  obtain ⟨θ,h0,sol,stay,div,inf,lim,signed⟩ :=
    Root.divergence P d D (fun z => ‖R z‖^2) hL cl inv lb hd hD neg C hp hnorm
      (fun y hy => (hv y hy).1) hx
  have nc (y) (hy : y ∈ S) : gradient L y ≠ 0 := by
    intro hz
    have der := (hv y hy).1 (fun _ => y) 0 rfl
      (by rw [hz,neg_zero]; exact hasDerivAt_const _ _)
    exact (mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (by norm_num : (-2:ℝ) < 0) (hnorm y hy).1) (neg _)).ne' (der.unique (hasDerivAt_const _ _))
  obtain ⟨ψ,_,_,_,_,unique⟩ := Flow.global_divergence hL cl inv lb nc hx
  refine ⟨θ,h0,sol,?_,stay,div,inf,lim,fun e b axis hpos => ?_⟩
  · intro β T init der
    exact (unique θ T h0 (fun t ht => sol t ht.1)).symm.trans (unique β T init der)
  refine signed (fun y => ⟪e,R y⟫) (fun a => ⟪b,r a⟫) (fun a => ⟪b,G a⟫)
    (continuous_const.inner hr) (continuous_const.inner hG) hpos ?_
  intro y hy
  obtain ⟨hn,he,hb⟩ := axis y hy
  refine ⟨hn,?_,?_⟩
  · rw [(lift y hy).2,real_inner_smul_right,hb]
  · rw [← he]
    exact (hv y hy).2 e

end Divergence.RootVelocity
