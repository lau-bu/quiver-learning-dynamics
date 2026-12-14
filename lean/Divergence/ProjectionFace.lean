import Divergence.ProjectionNormal

/-! The independent face variables are the mixed covariance entries
and the upper triangle of the root covariance on the face. The two
parts of v are u and γ. The unused column has exactly the same
index set as v. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Divergence.ProjectionFace
open Divergence.ProjectionEnvelope Divergence.ProjectionNormal

variable {I J D : Type} [Fintype I] [Fintype J] [LinearOrder J]

abbrev Slot (I J : Type) [LinearOrder J] := (I × J) ⊕ {p : J × J // p.1 ≤ p.2}

def row : Slot I J → I ⊕ J
  | .inl p => .inl p.1
  | .inr p => .inr p.val.1

def col : Slot I J → J
  | .inl p => p.2
  | .inr p => p.val.2

def count : Slot I J → ℝ
  | .inl _ => 2
  | .inr p => if p.val.1 = p.val.2 then 1 else 2

omit [Fintype I] [Fintype J] in
theorem count_pos (k : Slot I J) : 0 < count k := by
  cases k with
  | inl p => norm_num [count]
  | inr p => simp only [count]; split <;> norm_num

/-- Encode the mixed block and symmetric block in a single linear form,
counting diagonal terms once and all other terms twice. -/
def form (v : I ⊕ J → ℝ) (w : J → ℝ) : (Slot I J → ℝ) →L[ℝ] ℝ :=
  ∑ k, (count k * v (row k) * w (col k)) • ContinuousLinearMap.proj k

theorem evaluate (v : I ⊕ J → ℝ) (w : J → ℝ) (z : Slot I J → ℝ) :
    form v w z = ∑ k, count k * v (row k) * w (col k) * z k := by
  simp [form]

/-- One coefficient direction extracts any one product vᵢγⱼ. -/
theorem extract (k : Slot I J) :
    ∃ z, ∀ (v : I ⊕ J → ℝ) (w : J → ℝ), form v w z = v (row k) * w (col k) := by
  classical
  refine ⟨Pi.single k (count k)⁻¹, fun v w => ?_⟩
  rw [evaluate, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [Pi.single_eq_same]
    have hn := (count_pos k).ne'
    field_simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,mul_zero]

def linear (v : I ⊕ J → ℝ) := form v (fun j => v (.inr j))

theorem coordinates (i : I ⊕ J) (j : J) :
    ∃ z, ∀ v : I ⊕ J → ℝ, linear v z = v i * v (.inr j) := by
  cases i with
  | inl i =>
    obtain ⟨z,hz⟩ := extract (I := I) (J := J) (.inl (i,j))
    exact ⟨z,fun v => hz _ _⟩
  | inr i =>
    rcases le_total i j with hij|hji
    · obtain ⟨z,hz⟩ := extract (I := I) (J := J) (.inr ⟨(i,j),hij⟩)
      exact ⟨z,fun v => hz _ _⟩
    · obtain ⟨z,hz⟩ := extract (I := I) (J := J) (.inr ⟨(j,i),hji⟩)
      exact ⟨z,fun v => (hz v (fun k => v (.inr k))).trans (mul_comm _ _)⟩

theorem continuous_linear : Continuous (linear (I := I) (J := J)) := by
  unfold linear form
  apply continuous_finsetSum
  intro i _
  fun_prop

variable [TopologicalSpace D] [CompactSpace D] [Nonempty D]
  {v : D → I ⊕ J → ℝ} {b : D → ℝ}

omit [TopologicalSpace D] [CompactSpace D] [Nonempty D] in
theorem face_derivative {s : D} (hs : ∀ j, v s (.inr j) = 0)
    {p : ℝ → D} (hp : p 0 = s) (hb : HasDerivAt (fun t => b (p t)) 0 0)
    {w : I ⊕ J → ℝ} (hv : ∀ i, HasDerivAt (fun t => v (p t) i) (w i) 0)
    (z : Slot I J → ℝ) :
    HasDerivAt (fun t => score b (fun s => linear (v s)) z (p t))
      (form (v s) (fun j => w (.inr j)) z) 0 := by
  simp only [score,linear,evaluate]
  rw [← zero_add (∑ k, count k * v s (row k) * w (.inr (col k)) * z k)]
  apply hb.fun_add
  apply HasDerivAt.fun_sum
  intro k _
  have h := (((hv (row k)).const_mul (count k)).fun_mul (hv (.inr (col k)))).mul_const (z k)
  simpa only [hp,hs,mul_zero,zero_add] using h

/-- Conditioned on the nonroot block and normalization, any joint law
of the remaining coefficients with a density gives a nonzero normal
derivative at every maximizer, almost surely. The curve hypothesis
describes varying one root coordinate at γ = 0. -/
theorem normal_ae (hb : Continuous b) (hv : Continuous v)
    (hn : ∀ s, ∃ i, v s i ≠ 0)
    (curve : ∀ s, (∀ j, v s (.inr j) = 0) →
      ∃ (p : ℝ → D) (w : I ⊕ J → ℝ), p 0 = s ∧ HasDerivAt (fun t => b (p t)) 0 0 ∧
        (∀ i, HasDerivAt (fun t => v (p t) i) (w i) 0) ∧ ∃ j, w (.inr j) ≠ 0)
    (μ : Measure ((Slot I J → ℝ) × (I ⊕ J → ℝ))) (hμ : μ ≪ volume.prod volume) :
    ∀ᵐ p ∂μ, ∀ s, score b (fun s => linear (v s)) p.1 s =
      best b (fun s => linear (v s)) p.1 → 2 * (v s ⬝ᵥ p.2) ≠ 0 := by
  let L : D → (Slot I J → ℝ) →L[ℝ] ℝ := fun s => linear (v s)
  have hL : Continuous L := continuous_linear.comp hv
  let q := fun s (j : J) => v s (.inr j)
  refine simultaneous (q := q) hb hL hv hn volume volume μ hμ ?_ ?_
  · apply no_zero hb hL
    · intro s hs
      ext z
      change linear (v s) z = 0
      unfold q at hs
      simp [linear,evaluate,hs]
    · intro s hs
      obtain ⟨p,w,hp,hb',hv',j,hj⟩ := curve s hs
      refine ⟨form (v s) (fun k => w (.inr k)),?_,fun z =>
        ⟨p,hp,face_derivative hs hp hb' hv' z⟩⟩
      obtain ⟨i,hi⟩ := hn s
      cases i with
      | inl i =>
        obtain ⟨z,hz⟩ := extract (I := I) (J := J) (.inl (i,j))
        exact ⟨z,by rw [hz]; exact mul_ne_zero hi hj⟩
      | inr i => exact (hi (hs i)).elim
  · intro i j
    obtain ⟨z,hz⟩ := coordinates i j
    exact ⟨z,fun s => hz (v s)⟩

end Divergence.ProjectionFace
