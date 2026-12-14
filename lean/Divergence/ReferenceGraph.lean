import Divergence.ReferencePoint

/-! Euclidean gradient flow for the actual fixed-reference objective.
The original output coefficient is trained in parallel with all parameters
in T. The predictions are expressed in the orthogonal splitting at the
reference, in which the projected target is (z₀,0). -/

open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceGraph
open ReferenceData ReferenceField ReferenceVelocity ReferenceRectangle ReferenceDynamics
  ReferencePoint

variable {T P Y : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {u : T → P} {h : T → Y} {t₀ : T} {z₀ : P} {y : Y} {Q : P → Y}
    (a : Data u h t₀ z₀ y Q)

theorem p_cont {s z} (hs : s ∈ Icc 0 a.W⁻¹) (hz : ‖z-z₀‖ ≤ a.δ) :
    ContinuousAt a.p (s,z) := by
  obtain ⟨j,_⟩ := a.jets s z hs hz
  exact j.pl.continuousAt

def chart : Chart (loss u h z₀ y) (scale a.ε) (prediction u h) (z₀,0)
    (‖y‖^2/2) |coefficient Q z₀ y| P where
  D := distSq t₀
  z := loc u
  z₀ := z₀
  p := a.p ∘ coord a.ε u
  g := a.g
  pred := fun r => (r.2,normal a.ε Q r)
  R := a.R
  W := a.W
  δ := a.δ
  c := a.c
  C := bound a.K
  hR := a.hR
  hW := zero_lt_one.trans_le a.hW
  hδ := a.hδ
  hc := a.hc
  hC := by
    have hk := zero_lt_one.trans_le a.hK
    unfold bound
    positivity
  hm := by positivity
  hκ := abs_pos.mpr a.curved
  loss := smooth a.su a.sh
  cw := (scale a.ε).continuous
  cD := ((theta.continuous.sub continuous_const).norm.pow 2)
  cz := coeff.continuous.smul (a.su.continuous.comp theta.continuous)
  cp := by
    intro x hx
    obtain ⟨hw,hs,_⟩ := small a hx
    have cz : Continuous (loc u) := coeff.continuous.smul (a.su.continuous.comp theta.continuous)
    have hcoord : ContinuousAt (coord a.ε u) x :=
      ((scale a.ε).continuous.continuousAt.inv₀ hw.ne').prodMk_nhds cz.continuousAt
    have hp : ContinuousAt a.p (coord a.ε u x) := p_cont a hs hx.2.2
    exact (hp.comp hcoord).continuousWithinAt
  cg := a.cg
  cf := continuous_snd.continuousAt.prodMk_nhds a.cn
  g0 := (center a).1
  f0 := by simp [normal]
  visible := fun _ hx => Prod.ext rfl (visible a hx).eq_of_nhds
  bounded := fun _ hx => (magnitude a hx).2
  gap := fun _ hx => (estimates a hx).1
  control := fun _ hx => (estimates a hx).2.1
  dissipation := fun _ hx => (estimates a hx).2.2.1
  cubic := fun _ hx => (estimates a hx).2.2.2

def seed (t : ℝ) : State T := pack (a.ε/t) (a.lift ((a.ε*t) • z₀))

theorem seed_eq :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), scale a.ε (seed a t) = t⁻¹ ∧ loc u (seed a t) = z₀ ∧
      loss u h z₀ y (seed a t) = ‖(a.ε/t) • Q ((a.ε*t) • z₀) - y‖^2/2 := by
  have v : Tendsto (fun t => (a.ε*t) • z₀) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).const_mul a.ε).smul_const z₀
  have hg := a.graph t₀ (by simp [a.hR.le])
  have hl := a.liftC.tendsto.comp v
  rw [a.lift0] at hl
  filter_upwards [self_mem_nhdsWithin, (v.eventually a.liftU).filter_mono nhdsWithin_le_nhds,
    (hl.eventually hg).filter_mono nhdsWithin_le_nhds] with t ht h1 h2
  have hn : t ≠ 0 := ht
  have eq : (a.ε/t)*(a.ε*t) = 1 := by field_simp; exact a.sign
  have e : loc u (seed a t) = z₀ := by
    change (a.ε/t) • u (a.lift ((a.ε*t) • z₀)) = z₀
    rw [h1,smul_smul,eq,one_smul]
  refine ⟨?_,e,?_⟩
  · change a.ε*(a.ε/t) = t⁻¹
    rw [← mul_div_assoc,← sq,a.sign,one_div]
  · change h (a.lift ((a.ε*t) • z₀)) = Q (u (a.lift ((a.ε*t) • z₀))) at h2
    unfold loss
    rw [e]
    rw [h1] at h2
    change ‖z₀-z₀‖^2/2 + ‖(a.ε/t) • h (a.lift ((a.ε*t) • z₀)) - y‖^2/2 = _
    simp [h2]

def ray : Reference.Ray (chart a) where
  x := seed a
  f := fun t => ‖(a.ε/t) • Q ((a.ε*t) • z₀) - y‖^2/2
  base := by simp
  slope := by
    have hh := ReferenceTaylor.slope Q z₀ y a.ε a.sign a.sQ a.hQ a.dQ
    rw [← a.oriented]
    exact hh
  equal := (seed_eq a).mono fun _ h => ⟨h.1,h.2.2⟩
  hD := by
    have v : Tendsto (fun t => (a.ε*t) • z₀) (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa using ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).const_mul a.ε).smul_const z₀
    have hl := a.liftC.tendsto.comp v
    rw [a.lift0] at hl
    have ht := (hl.sub_const t₀).norm.pow 2
    simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  hz := by
    change Tendsto (fun t => loc u (seed a t)) (𝓝[>] 0) (𝓝 z₀)
    exact tendsto_const_nhds.congr' (((seed_eq a).filter_mono (nhdsGT_le_nhdsNE _)).mono
      fun _ h => h.2.1.symm)
  hp := by
    have hpair : Tendsto (fun t => coord a.ε u (seed a t)) (𝓝[>] 0) (𝓝 (0,z₀)) := by
      have h1 : Tendsto (fun t : ℝ => (t,z₀)) (𝓝[>] 0) (𝓝 (0,z₀)) :=
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [(seed_eq a).filter_mono (nhdsGT_le_nhdsNE _)] with t ht
      simp only [coord,ht.1,inv_inv,ht.2.1]
    have hp := (p_cont a (left_mem_Icc.mpr (inv_nonneg.mpr (zero_le_one.trans a.hW)))
      (show ‖z₀-z₀‖ ≤ a.δ by simpa using a.hδ.le)).tendsto.comp hpair
    rw [(center a).2] at hp
    exact hp

/- Every parameter, including the output coefficient, follows the
Euclidean gradient. The normal limit is zero whereas the tangent limit
is precisely the orthogonal projection of the target. -/
include a in
theorem fixed_reference [ProperSpace (State T)] :
    (∃ x, loss u h z₀ y x < ‖y‖^2/2) ∧
    ∃ V : Set (State T), IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, ∃ α : ℝ → State T,
      α 0 = x ∧ (∀ t, 0 ≤ t → HasDerivAt α (-_root_.gradient (loss u h z₀ y) (α t)) t) ∧
      Tendsto (fun t => loss u h z₀ y (α t)) atTop (𝓝 (‖y‖^2/2)) ∧
      Tendsto (fun t => prediction u h (α t)) atTop (𝓝 (z₀,0)) ∧
      Tendsto (fun t => |coeff (α t)| / (3 * |coefficient Q z₀ y| *t)^((1:ℝ)/3))
        atTop (𝓝 1) := by
  obtain ⟨better,V,op,ne,h⟩ := Reference.reference (chart a) (ray a)
  refine ⟨better,V,op,ne,?_⟩
  intro x hx
  obtain ⟨α,init,sol,hl,hf,hr⟩ := h _ hx
  refine ⟨α,init,sol,hl,hf,hr.congr' (Eventually.of_forall fun t => ?_)⟩
  have he : |a.ε| = 1 := by
    nlinarith only [sq_abs a.ε,a.sign,abs_nonneg a.ε]
  have eq : |scale a.ε (α t)| = |coeff (α t)| := by
    change |a.ε * coeff (α t)| = _
    rw [abs_mul,he,one_mul]
  rw [eq]

end Divergence.ReferenceGraph
