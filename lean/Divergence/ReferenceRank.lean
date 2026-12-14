import Divergence.ReferenceAnalytic

/-! Generic nonzero second fundamental form of an analytic family. J and
B denote the first and second parameter derivatives of the sampled map H.
The geometric input is local flatness of a constant-rank immersion whose
second fundamental form vanishes. -/

open MeasureTheory Filter Set Matrix Module Topology
noncomputable section
namespace Divergence.ReferenceRank
open ReferenceAnalytic ReferenceEvaluation

variable {N r : ℕ}
abbrev V (n : ℕ) := Fin n → ℝ

def minor (i : Fin r → Fin N) (v : Fin r → V N) :=
  (Matrix.of fun a b => v b (i a)).det

theorem independent (i : Fin r → Fin N) {v : Fin r → V N} (hn : minor i v ≠ 0) :
    LinearIndependent ℝ v := by
  let l : V N →ₗ[ℝ] V r :=
    { toFun := fun x a => x (i a)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact LinearIndependent.of_comp l (Matrix.linearIndependent_cols_of_det_ne_zero
    (A := Matrix.of fun a b => v b (i a)) hn)

variable {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasurableSpace T]
    {S : Set X} {H : X → T → V N}

omit [MeasurableSpace X] in
theorem analytic_minor (i : Fin r → Fin N) (v : X → Fin r → V N)
    {x} (hv : ∀ a b, AnalyticAt ℝ (fun y => v y a b) x) :
    AnalyticAt ℝ (fun y => minor i (v y)) x :=
  ReferenceAnalytic.det (A := fun y => Matrix.of fun a b => v y b (i a)) fun _ _ => hv _ _

/- A full-span sample cannot map any nonempty open patch of parameter
space into a proper affine hyperplane. -/
omit [MeasurableSpace T] in
theorem no_plane {f : T → V N} (ha : AnalyticOnNhd ℝ f univ)
    (v : Fin N → T) (b : T)
    (full : (Matrix.of fun i j => f (v j) i - f b i).det ≠ 0)
    (t : T) (l : V N →L[ℝ] ℝ) (hn : l ≠ 0)
    (hl : ∀ᶠ u in 𝓝 t, l (f u) = l (f t)) : False := by
  have he : EqOn (fun u => l (f u)) (fun _ => l (f t)) univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun u hu => (l.analyticAt _).comp (ha u hu)) analyticOnNhd_const
      isPreconnected_univ (mem_univ t) hl
  have li : LinearIndependent ℝ (fun j => f (v j) - f b) :=
    Matrix.linearIndependent_cols_of_det_ne_zero
      (A := Matrix.of fun i j => f (v j) i - f b i) full
  have sp := li.span_eq_top_of_card_eq_finrank' (finrank_pi ℝ).symm
  apply hn
  ext x
  have mx : x ∈ Submodule.span ℝ (range fun j => f (v j) - f b) := by rw [sp]; trivial
  have hs : Submodule.span ℝ (range fun j => f (v j) - f b) ≤ LinearMap.ker l.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change l (f (v j) - f b) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr ((he (mem_univ (v j))).trans (he (mem_univ b)).symm)
  exact hs mx

/-- Flatness input on maximal-rank neighborhoods, the usual local
affine-plane criterion for vanishing second fundamental form. -/
def FlatRule (S : Set X) (H : X → T → V N)
    (J : X → T → T → V N) (B : X → T → T → T → V N) (r : ℕ) :=
  ∀ x ∈ S, ∀ (t : T) (d : Fin r → T),
    (∀ᶠ u in 𝓝 t, LinearIndependent ℝ (J x u ∘ d) ∧
      ∀ v w, B x u v w ∈ Submodule.span ℝ (range (J x u ∘ d))) →
    ∃ l : V N →L[ℝ] ℝ, l ≠ 0 ∧ ∀ᶠ u in 𝓝 t, l (H x u) = l (H x t)

def Curved (J : T → V N) (B : T → T → V N) (r : ℕ) :=
  ∃ (d : Fin r → T) (v w : T), LinearIndependent ℝ (J ∘ d) ∧
    B v w ∉ Submodule.span ℝ (range (J ∘ d))

omit [MeasurableSpace X] in
private theorem both {x₀ x₁ : X} {f g : X → ℝ} (hs : IsPreconnected S) (ho : IsOpen S)
    (h0 : x₀ ∈ S) (h1 : x₁ ∈ S) (hf : AnalyticOnNhd ℝ f S) (hg : AnalyticOnNhd ℝ g S)
    (h : f x₀ ≠ 0) (k : g x₁ ≠ 0) :
    ∃ x ∈ S, f x ≠ 0 ∧ g x ≠ 0 := by
  by_contra! bad
  have z : g =ᶠ[𝓝 x₀] fun _ => 0 := by
    filter_upwards [ho.mem_nhds h0, (hf _ h0).continuousAt.eventually
      (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℝ))) |>.mem_nhds h)] with y hy hh
    exact bad y hy hh
  exact k (hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hs h0 z h1)

omit [MeasurableSpace X] [MeasurableSpace T] in
theorem second_witness (hs : IsPreconnected S) (ho : IsOpen S)
    (ha : ∀ x ∈ S, AnalyticOnNhd ℝ (H x) univ)
    (hb : ∀ t i, AnalyticOnNhd ℝ (fun x => H x t i) S)
    (J : X → T → T → V N) (B : X → T → T → T → V N)
    (jt : ∀ x ∈ S, ∀ v i, AnalyticOnNhd ℝ (fun t => J x t v i) univ)
    (jx : ∀ t v i, AnalyticOnNhd ℝ (fun x => J x t v i) S)
    (flat : FlatRule S H J B r)
    (v : Fin N → T) (b : T) {x₀ x₁ : X} (h0 : x₀ ∈ S) (h1 : x₁ ∈ S)
    (full : (Matrix.of fun i j => H x₀ (v j) i - H x₀ b i).det ≠ 0)
    (t : T) (d : Fin r → T) (li : LinearIndependent ℝ (J x₁ t ∘ d)) :
    ∃ x ∈ S, ∃ u, Curved (J x u) (B x u) r := by
  obtain ⟨i,hj⟩ := evaluation _ li
  let f := fun x => (Matrix.of fun i j => H x (v j) i - H x b i).det
  let g := fun x u => minor i (J x u ∘ d)
  have a1 : AnalyticOnNhd ℝ f S := fun x hx => ReferenceAnalytic.det
    (A := fun y => Matrix.of fun i j => H y (v j) i - H y b i)
    fun i j => (hb (v j) i x hx).sub (hb b i x hx)
  have a2 : AnalyticOnNhd ℝ (fun x => g x t) S := fun x hx =>
    analytic_minor i (fun y => J y t ∘ d) fun _ _ => jx _ _ _ _ hx
  obtain ⟨x,hx,hf,hg⟩ := both hs ho h0 h1 a1 a2 full hj
  refine ⟨x,hx,?_⟩
  by_contra! bad
  have h3 : AnalyticAt ℝ (g x) t := analytic_minor i (fun u => J x u ∘ d)
    fun _ _ => jt _ hx _ _ _ (mem_univ t)
  have near : ∀ᶠ u in 𝓝 t, LinearIndependent ℝ (J x u ∘ d) ∧
      ∀ v w, B x u v w ∈ Submodule.span ℝ (range (J x u ∘ d)) := by
    filter_upwards [h3.continuousAt.eventually
      (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℝ))) |>.mem_nhds hg)] with u hu
    have hi := independent i (v := J x u ∘ d) hu
    exact ⟨hi,fun v w => Classical.byContradiction fun h => bad u ⟨d,v,w,hi,h⟩⟩
  obtain ⟨l,hn,hl⟩ := flat x hx t d near
  exact no_plane (ha _ hx) v b hf t l hn hl

/-- A single augmented sample minor suffices, since its nonvanishing
also forces independence of the first r columns. -/
theorem propagate {μ : Measure X} {ν : Measure T} (ho : IsOpen S)
    (hμ : ZeroLaw μ S) (hν : ZeroLaw ν univ)
    (J : X → T → T → V N) (B : X → T → T → T → V N)
    (jt : ∀ x ∈ S, ∀ v i, AnalyticOnNhd ℝ (fun t => J x t v i) univ)
    (jx : ∀ t v i, AnalyticOnNhd ℝ (fun x => J x t v i) S)
    (bt : ∀ x ∈ S, ∀ v w i, AnalyticOnNhd ℝ (fun t => B x t v w i) univ)
    (bx : ∀ t v w i, AnalyticOnNhd ℝ (fun x => B x t v w i) S)
    (h : ∃ x ∈ S, ∃ t, Curved (J x t) (B x t) r) :
    Generic ν univ (fun t => Generic μ S (fun x => Curved (J x t) (B x t) r)) := by
  obtain ⟨x,hx,t,d,v,w,hi,hn⟩ := h
  let A : X → T → Fin (r+1) → V N := fun x t => Fin.cons (B x t v w) (J x t ∘ d)
  obtain ⟨i,hj⟩ := evaluation _ (hi.finCons hn)
  refine nested ho hμ hν (fun x t => minor i (A x t)) ?_ ?_ hx (t := t) hj ?_
  · intro y hy u hu
    apply analytic_minor i (A y)
    intro a b
    cases a using Fin.cases with
    | zero => exact bt y hy v w b u hu
    | succ a => exact jt y hy (d a) b u hu
  · intro u y hy
    apply analytic_minor i (fun x => A x u)
    intro a b
    cases a using Fin.cases with
    | zero => exact bx u v w b y hy
    | succ a => exact jx u (d a) b y hy
  · intro u y _ h
    exact ⟨d,v,w,linearIndependent_finCons.mp (independent i (v := A y u) h)⟩

end Divergence.ReferenceRank
