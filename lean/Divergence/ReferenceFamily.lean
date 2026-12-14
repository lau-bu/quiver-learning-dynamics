import Divergence.ReferenceRank

/-! Putting the analytic tests together for a scalar network sampled
at N inputs. All derivatives here are taken in parameter directions. -/

open MeasureTheory Filter Set Matrix Module Topology
noncomputable section
namespace Divergence.ReferenceFamily
open ReferenceEvaluation ReferenceAnalytic ReferenceRank

variable {X T D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasurableSpace T]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {N r : ℕ}

def first (H : X × T → V N) (x : X) (t v : T) :=
  fderiv ℝ H (x,t) (0,v)

def second (H : X × T → V N) (x : X) (t v w : T) :=
  fderiv ℝ (fderiv ℝ H) (x,t) (0,v) (0,w)

def MaxRank (S : Set X) (H : X × T → V N) (r : ℕ) :=
  (∃ x ∈ S, ∃ (t : T) (d : Fin r → T), LinearIndependent ℝ (first H x t ∘ d)) ∧
    ∀ x ∈ S, ∀ (t : T) (n : ℕ) (d : Fin n → T),
      LinearIndependent ℝ (first H x t ∘ d) → n ≤ r

omit [MeasurableSpace X] [MeasurableSpace T] in
theorem rank [FiniteDimensional ℝ T] {S : Set X} (H : X × T → V N) (hne : S.Nonempty)
    (dim : finrank ℝ T < N) : ∃ r < N, MaxRank S H r := by
  classical
  let P := fun n => ∃ x ∈ S, ∃ (t : T) (d : Fin n → T), LinearIndependent ℝ (first H x t ∘ d)
  have h0 : P 0 := ⟨hne.choose,hne.choose_spec,0,fun _ => 0,linearIndependent_empty_type⟩
  refine ⟨Nat.findGreatest P (finrank ℝ T),
    lt_of_le_of_lt (Nat.findGreatest_le _) dim,Nat.findGreatest_spec (Nat.zero_le _) h0,?_⟩
  intro x hx t n d hi
  let l := (fderiv ℝ H (x,t)).toLinearMap.comp (LinearMap.inr ℝ X T)
  have hl : LinearIndependent ℝ d := LinearIndependent.of_comp l hi
  exact Nat.le_findGreatest (by simpa using hl.fintype_card_le_finrank) ⟨x,hx,t,d,hi⟩

omit [MeasurableSpace X] [MeasurableSpace T] in
theorem columns {H : X × T → V N} {x : X} {t : T} (h : AnalyticAt ℝ H (x,t))
    (v w : T) (i : Fin N) :
    AnalyticAt ℝ (fun y : X × T => first H y.1 y.2 v i) (x,t) ∧
    AnalyticAt ℝ (fun y : X × T => second H y.1 y.2 v w i) (x,t) := by
  let l : V N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let u := ContinuousLinearMap.apply ℝ (V N) ((0:X),v)
  let q := ContinuousLinearMap.apply ℝ (V N) ((0:X),w)
  let a := ContinuousLinearMap.apply ℝ ((X × T) →L[ℝ] V N) ((0:X),v)
  have h1 := (u.analyticAt _).comp h.fderiv
  have h2 := (a.analyticAt _).comp h.fderiv.fderiv
  have h3 := (q.analyticAt _).comp h2
  exact ⟨(l.analyticAt _).comp h1,(l.analyticAt _).comp h3⟩

theorem family [FiniteDimensional ℝ T] {μ : Measure X} {ν : Measure T} {S : Set X}
    (ho : IsOpen S) (hc : IsPreconnected S) (hμ : ZeroLaw μ S) (hν : ZeroLaw ν univ)
    (H : X × T → V N) (ha : ∀ x ∈ S, ∀ t, AnalyticAt ℝ H (x,t))
    (dim : finrank ℝ T < N)
    (flat : ∀ r < N, MaxRank S H r →
      FlatRule S (fun x t => H (x,t)) (first H) (second H) r)
    (v : Fin N → T) (b : T) {x₀ : X} (h0 : x₀ ∈ S)
    (full : (Matrix.of fun i j => H (x₀,v j) i - H (x₀,b) i).det ≠ 0) :
    ∃ r < N, MaxRank S H r ∧ Generic ν univ (fun t => Generic μ S
      (fun x => Curved (first H x t) (second H x t) r)) := by
  obtain ⟨r,hr,hm⟩ := rank H ⟨x₀,h0⟩ dim
  obtain ⟨x,hx,t,d,hi⟩ := hm.1
  have jt : ∀ x ∈ S, ∀ v i, AnalyticOnNhd ℝ (fun t => first H x t v i) univ :=
    fun x hx v i t _ => (columns (ha x hx t) v v i).1.comp (analyticAt_const.prod analyticAt_id)
  have jx : ∀ t v i, AnalyticOnNhd ℝ (fun x => first H x t v i) S :=
    fun t v i x hx => (columns (ha x hx t) v v i).1.comp (f := fun y => (y,t)) (analyticAt_id.prod analyticAt_const)
  refine ⟨r,hr,hm,propagate ho hμ hν _ _ jt jx ?_ ?_ ?_⟩
  · exact fun x hx v w i t _ => (columns (ha x hx t) v w i).2.comp
      (analyticAt_const.prod analyticAt_id)
  · exact fun t v w i x hx => (columns (ha x hx t) v w i).2.comp
      (f := fun y => (y,t)) (analyticAt_id.prod analyticAt_const)
  · refine second_witness hc ho ?_ ?_ _ _ jt jx (flat r hr hm) v b h0 hx full t d hi
    · exact fun x hx t _ => (ha x hx t).comp (analyticAt_const.prod analyticAt_id)
    · intro t i y hy
      let l : V N →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have hh := (ha y hy t).comp (f := fun y => (y,t)) (analyticAt_id.prod analyticAt_const)
      exact (l.analyticAt _).comp hh

end Divergence.ReferenceFamily
