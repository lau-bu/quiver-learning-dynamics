import Divergence.Tube
import Divergence.Asymptotics
import Divergence.Regression
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Linking the scalar unit equations to the gradient-flow theorem.
All estimates below the level of a trajectory are local in parameter space. -/
open Filter Set Topology
noncomputable section
namespace Divergence.RegressionFlow
open Tube

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {J ι : Type*} [Fintype J] [Fintype ι]
    {m : Model E U J ι} {X : U →L[ℝ] EuclideanSpace ℝ ι}
    {σ : ℝ → ℝ} {Γ ε : ℝ}

def value (m : Model E U J ι) (X : U →L[ℝ] EuclideanSpace ℝ ι) (ε : ℝ)
    (σ : ℝ → ℝ) (p : E) (j : J) :=
  ∑ i, m.R p i * (ε * σ (ε * m.z j p * X (m.u p) i))

def slope (m : Model E U J ι) (X : U →L[ℝ] EuclideanSpace ℝ ι) (ε : ℝ)
    (σ : ℝ → ℝ) (p : E) (j : J) :=
  ∑ i, m.R p i * (deriv σ (ε * m.z j p * X (m.u p) i) * X (m.u p) i)

def Equations (m : Model E U J ι) (X : U →L[ℝ] EuclideanSpace ℝ ι) (ε : ℝ)
    (σ : ℝ → ℝ) : Prop :=
  ∀ p j, Barrier.along m.L (m.w j) p (-value m X ε σ p j) ∧
    Barrier.along m.L (m.z j) p (-m.w j p * slope m X ε σ p j) ∧
    (-m.w j p * slope m X ε σ p j) ^ 2 ≤ ‖gradient m.L p‖ ^ 2

def growth (m : Model E U J ι) (X : U →L[ℝ] EuclideanSpace ℝ ι) (ε : ℝ)
    (σ : ℝ → ℝ) (j : J) (p : E) :=
  m.w j p * (m.z j p * slope m X ε σ p j - value m X ε σ p j)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E] in
/-- A single tube width gives both scalar Taylor inequalities, with
the derivative in the growth identity taken at fixed residual. -/
theorem width (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    (he : ε ^ 2 = 1) (hΓ : 0 < ε * deriv (deriv σ) 0 * ∑ i, m.r i * X m.β i ^ 2)
    (ho : ∀ u, ∑ i, m.r i * X u i = 0) :
    ∃ d c : ℝ, (0 < d ∧ d ≤ 1/2) ∧ 0 < c ∧ ∀ p ∈ tube m d, ∀ j,
      c * m.z j p ^ 2 ≤ ∑ i, m.r i * (ε * σ (ε * m.z j p * X (m.u p) i)) ∧
      c * (m.w j p * m.z j p ^ 2) ≤ growth m X ε σ j p := by
  obtain ⟨c,hc,hne⟩ := Jet.positive_near hσ h0 ε (X m.β) m.r hΓ
  let P : U × (ι → ℝ) × ℝ → (ι → ℝ) × (ι → ℝ) × ℝ :=
    fun p => ((X p.1).ofLp,p.2)
  have hp : Continuous P := by unfold P; fun_prop
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp
    ((hp.continuousAt (x := (m.β,m.r,0))).tendsto.eventually hne)
  let d := min (δ/2) (1/2)
  have dδ : d < δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨d,c,⟨by unfold d; positivity,min_le_right _ _⟩,hc,?_⟩
  intro p hp' j
  have hmem : (m.u p,m.R p,m.z j p) ∈ Metric.ball (m.β,m.r,(0:ℝ)) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,
      dist_eq_norm,dist_eq_norm,Real.dist_eq,sub_zero]
    exact ⟨hp'.1.trans_lt dδ,hp'.2.2.1.trans_lt dδ,(hp'.2.2.2 j).1.trans_lt dδ⟩
  obtain ⟨a,b⟩ := ball hmem
  have eq := (Jet.pair_expansion h0 he (X (m.u p)) m.r (m.z j p)).1
  rw [ho,mul_zero,zero_mul,zero_add] at eq
  constructor
  · rw [eq]
    exact mul_le_mul_of_nonneg_right (le_of_lt a) (sq_nonneg _)
  · unfold growth slope value
    rw [(Jet.pair_expansion h0 he (X (m.u p)) (m.R p) (m.z j p)).2.2, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_of_lt b) (sq_nonneg _))
      (hp'.2.2.2 j).2

omit [Fintype J] in
theorem along_unit (eq : Equations m X ε σ) (p : E) (j : J) :
    Barrier.along m.L (unit m j) p (growth m X ε σ j p) := by
  intro θ t ht hd
  have hw := (eq p j).1 θ t ht hd
  have hz := (eq p j).2.1 θ t ht hd
  unfold unit growth
  convert! ((hw.fun_pow 2).fun_sub (hz.fun_pow 2)).div_const 2 using 1
  norm_num [ht]
  ring

/-- Conclusions for the oriented weights. Products and rates are written
in the original sign convention. -/
def Behavior (m : Model E U J ι) (Γ ε : ℝ) (x : E) : Prop :=
  ∃ θ : ℝ → E, θ 0 = x ∧
    (∀ t, 0 ≤ t → HasDerivAt θ (-gradient m.L (θ t)) t) ∧
    Tendsto (fun t => ‖θ t‖) atTop atTop ∧
    Tendsto (fun t => m.R (θ t)) atTop (𝓝 m.r) ∧
    ∃ T : ℝ, 0 < T ∧ ∀ j,
      Tendsto (fun t => ε * m.w j (θ t) /
        (Real.sign Γ * (3 * |Γ| * t / (2 * (Fintype.card J : ℝ) ^ 2)) ^ ((1:ℝ)/3)))
        atTop (𝓝 1) ∧
      Tendsto (fun t => ε * m.z j (θ t)) atTop (𝓝 0) ∧
      Tendsto (fun t => ε * m.w j (θ t) * (ε * m.z j (θ t)))
        atTop (𝓝 (T / Fintype.card J))

theorem open_starts [ProperSpace E]
    (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = 0)
    (hΓ : Γ = deriv (deriv σ) 0 * ∑ i, m.r i * X m.β i ^ 2)
    (hn : Γ ≠ 0) (he : ε = Real.sign Γ) (eq : Equations m X ε σ)
    {d c K : ℝ} (e : Estimates m d c K (growth m X ε σ))
    (ray : ∀ δ > 0, (interior (admissible m d δ)).Nonempty) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, Behavior m Γ ε x := by
  obtain ⟨δ,hδ,h1,hm⟩ := margin e
  refine ⟨_,isOpen_interior,ray δ hδ,?_⟩
  intro x hx
  obtain ⟨θ,hinit,hs,hstay,hdiv⟩ := divergent e hm h1 (interior_subset hx)
  obtain ⟨hR,hz,T,hT,ht,hu⟩ := limits e h1 hs hstay (hm _ (hstay 0 le_rfl)).2
  have hX : Tendsto (fun t i => X (m.u (θ t)) i) atTop (𝓝 (fun i => X m.β i / T)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ch : Continuous (fun u => X u i) := by fun_prop
    simpa only [Function.comp_def,map_smul,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (ch.tendsto _).comp hu
  refine ⟨θ,hinit,hs,hdiv,hR,T,hT,?_⟩
  intro j
  refine Asymptotics.individual_rates (L := fun t => gap m (θ t))
    (Ld := fun t => -(‖gradient m.L (θ t)‖^2)) hσ h0 hT hΓ hn he ?_ hz hX hR ht j
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
  have hx' := hstay t h
  have nonneg := (mul_pos e.lower (error_pos hx' e.width.2)).le.trans
    (e.bounds _ hx'.1 (fun i => (weights hx' i).1) (hx'.2.1.trans h1)).1
  refine ⟨nonneg,(Flow.energy_derivative
    (e.loss.differentiable (by decide) _).hasGradientAt (hs t h)).sub_const m.b,?_⟩
  intro i
  obtain ⟨hw,hz',hd⟩ := eq (θ t) i
  exact ⟨(weights hx' i).1,(weights hx' i).2,hw θ t rfl (hs t h),
    hz' θ t rfl (hs t h),by rw [neg_neg]; exact hd⟩

end Divergence.RegressionFlow
