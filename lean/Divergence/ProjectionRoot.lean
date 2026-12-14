import Divergence.ProjectionFormula
import Divergence.ProjectionLoss

/-! The root reduction with a distinguished last column. Start with
the complete mixed and root covariance blocks, substitute the normalized
root variation, and separate the face value and the normal term. -/
open Set Filter Topology Matrix
noncomputable section
namespace Divergence.ProjectionRoot
open Divergence.ProjectionDraw Divergence.ProjectionFormula Divergence.ProjectionFamily

variable {I J : Type} [Fintype I] [Fintype J]

def insert (v : J → ℝ) (k t : ℝ) : Option J → ℝ
  | none => t
  | some j => k * v j

def cross (u : I → ℝ) (b : Option J → ℝ) (C : I → Option J → ℝ) :=
  ∑ i, ∑ j, 2 * u i * b j * C i j

def block (b : Option J → ℝ) (G : Option J → Option J → ℝ) :=
  ∑ i, ∑ j, b i * b j * G i j

theorem split_cross (u : I → ℝ) (v : J → ℝ) (k t : ℝ) (C : I → Option J → ℝ) :
    cross (fun i => k * u i) (insert v k t) C =
      2 * t * k * (∑ i, u i * C i none) +
      k^2 * (∑ i, ∑ j, 2 * u i * v j * C i (some j)) := by
  simp only [cross,Fintype.sum_option,insert,Finset.sum_add_distrib,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem split_block (v : J → ℝ) (k t : ℝ) (G : Option J → Option J → ℝ)
    (hg : ∀ i, G none (some i) = G (some i) none) :
    block (insert v k t) G =
      t * t * G none none + 2 * t * k * (∑ i, v i * G (some i) none) +
        k^2 * (∑ i, ∑ j, v i * v j * G (some i) (some j)) := by
  simp only [block,Fintype.sum_option,insert,Finset.sum_add_distrib,Finset.mul_sum,hg]
  rw [← add_assoc,add_assoc (t * t * G none none),← Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply congrArg (t * t * G none none + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

variable {V D : Type} [Fintype V] [DecidableEq I] [LinearOrder J] [TopologicalSpace D]

def full (S : Matrix V V ℝ) (A : Frame V I J)
    (B : Family (Base V I) D I J) (s : D) (t : ℝ) :=
  let k := Real.sqrt (1 - t * t)
  let b := insert (fun j => B.v s (.inr j)) k t
  k ^ 2 * B.b (ProjectionLift.left A,safe (variance S A)) s +
    cross (fun i => k * B.v s (.inl i)) b (fun i j => W S A (.inl i) (.inr j)) +
    block b (fun i j => W S A (.inr i) (.inr j))

/-- The full reconstruction gain along the normalized root slice
agrees with the scalar normal variation used in the genericity proof. -/
theorem expansion (S : Matrix V V ℝ) (hs : Sᵀ = S) (A : Frame V I J)
    (B : Family (Base V I) D I J) (s : D) :
    ∀ᶠ t in 𝓝 (0:ℝ), full S A B s t =
      ProjectionSlice.along (gain B (features S A) s) (mixed B (features S A) s) (last S A) t := by
  have hsym : (Aᵀ * S * A)ᵀ = Aᵀ * S * A := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,hs,Matrix.transpose_transpose,Matrix.mul_assoc]
  have hg : ∀ i : J, W S A (.inr none) (.inr (some i)) =
      W S A (.inr (some i)) (.inr none) := by
    intro i
    exact congrArg (fun M : Matrix (Columns I J) (Columns I J) ℝ =>
      M (.inr (some i)) (.inr none) / (safe (variance S A)).val) hsym
  have hm : mixed B (features S A) s =
      (∑ i, B.v s (.inl i) * W S A (.inl i) (.inr none)) +
      (∑ i, B.v s (.inr i) * W S A (.inr (some i)) (.inr none)) := by
    unfold mixed dotProduct
    rw [Fintype.sum_sum_type]
    rfl
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ 1 - t * t :=
    (ProjectionSlice.radial.continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1-0*0))).mono
      (fun _ h => h.le)
  filter_upwards [hn] with t ht
  unfold full
  dsimp only
  rw [split_cross,split_block _ _ _ _ hg,Real.sq_sqrt ht,reduction S hs A B s,hm]
  change _ = ProjectionSlice.along _ _ (W S A (.inr none) (.inr none)) t
  unfold ProjectionSlice.along
  ring

variable {M N : Type} [Fintype N] {T : Matrix N V ℝ} {a : ℝ} {A : Frame V I J}
  {B : Family (Base V I) D I J} {F : M → ℝ} {η : D → M}

/-- Root reconstruction with all original covariance entries. -/
structure Model (S : Matrix V V ℝ) (A : Frame V I J)
    (B : Family (Base V I) D I J) (F : M → ℝ) (η : D → M) where
  slice : D → ℝ → M
  base : ∀ s, slice s 0 = η s
  c : ℝ
  ρ : ℝ
  positive : 0 < ρ
  objective : ∀ s, ∀ᶠ t in 𝓝 (0:ℝ), F (slice s t) = c - ρ * full S A B s t

def reduce (R : Model (covariance T a) A B F η) :
    ProjectionLoss.Reconstruction B (features (covariance T a) A) F η where
  slice := R.slice
  base := R.base
  c := R.c
  ρ := R.ρ
  d := last (covariance T a) A
  positive := R.positive
  expansion := by
    intro s
    have hs : (covariance T a)ᵀ = covariance T a := by
      simp [covariance,Matrix.transpose_mul]
    filter_upwards [R.objective s,expansion _ hs A B s] with t ht he
    rw [ht,he]

end Divergence.ProjectionRoot
