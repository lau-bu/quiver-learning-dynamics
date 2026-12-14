import Divergence.Paired

/-! Appendix B in the eigenbasis. Residual enclosures, the separation
of the ordered eigenvalues, and upper bounds on loss with an arbitrary
matrix of coefficients. All estimates apply to exact real matrices. -/
open Matrix Finset Divergence.PairedChart Divergence.PairedMatrix
noncomputable section
namespace Divergence.PairedCertificate

variable {I J : Type} [Fintype I] [Fintype J]

/-- Squared residual norm in orthonormal eigenvector coordinates. -/
def residual (ev w : I → ℝ) (d : ℝ) := ∑ i, ((ev i - d) * w i)^2

theorem inclusion (ev w : I → ℝ) (d ε : ℝ) (he : 0 ≤ ε)
    (hw : w ≠ 0) (h : residual ev w d ≤ ε^2 * ∑ i, (w i)^2) :
    ∃ i, |ev i - d| ≤ ε := by
  by_contra! hf
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw
  have gap (i : I) : ε^2 < (ev i - d)^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ (hf i) he (by decide : (2 : ℕ) ≠ 0)
  apply (not_lt.mpr h)
  unfold residual
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro i _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (gap i).le (sq_nonneg _)
  exact ⟨j,mem_univ _,by rw [mul_pow]; exact mul_lt_mul_of_pos_right (gap j) (sq_pos_of_ne_zero hj)⟩

/-- Disjoint ordered intervals capture all eigenvalues, including
multiplicities. The permutation records which eigenvector lies in each. -/
theorem ordered [LinearOrder I] (ev d ε : I → ℝ) (w : I → I → ℝ)
    (he : ∀ i, 0 ≤ ε i) (hw : ∀ i, w i ≠ 0)
    (h : ∀ i, residual ev (w i) (d i) ≤ (ε i)^2 * ∑ k, (w i k)^2)
    (sep : ∀ i j, i < j → d j + ε j < d i - ε i) :
    ∃ e : Equiv.Perm I, StrictAnti (ev ∘ e) ∧ ∀ i, |ev (e i) - d i| ≤ ε i := by
  choose f hf using fun i => inclusion ev (w i) (d i) (ε i) (he i) (hw i) (h i)
  have s : StrictAnti (ev ∘ f) := by
    intro i j hij
    simp only [Function.comp_apply]
    linarith only [(abs_le.mp (hf i)).1,(abs_le.mp (hf j)).2,sep i j hij]
  have inj : Function.Injective f := fun _ _ eq => s.injective (congrArg ev eq)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),s,hf⟩

variable [DecidableEq I] [DecidableEq J]

theorem column (Z : Matrix I J ℝ) (B : Matrix J I ℝ)
    (full : IsUnit (Zᵀ * Z).det) (i : I) :
    1 - proj Z i i ≤ ∑ j, ((1 - Z * B : Matrix I I ℝ) j i)^2 := by
  let P := proj Z
  let A := Z * B
  have h : P * A = A := by rw [show A = Z * B from rfl,← Matrix.mul_assoc]; exact congrArg (· * B) (proj_frame full)
  have h' : Aᵀ * P = Aᵀ := by simpa only [P,transpose_mul,proj_symm] using congrArg Matrix.transpose h
  have eq : (1-A)ᵀ * (1-A) = 1 - P + (P-A)ᵀ * (P-A) := by
    have a : Pᵀ = P := proj_symm _
    have b : P * P = P := proj_sq full
    simp only [transpose_sub,transpose_one,a,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      Matrix.one_mul,h,h',b]
    abel
  have sq (C : Matrix I I ℝ) : (Cᵀ * C) i i = ∑ j, (C j i)^2 := by
    simp only [Matrix.mul_apply,transpose_apply,pow_two]
  change 1 - P i i ≤ ∑ j, ((1 - A : Matrix I I ℝ) j i)^2
  rw [← sq,eq,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply_eq,sq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem upper (a : Axes I J) (ev : I → ℝ) (hev : ∀ i, 0 ≤ ev i)
    (x : Weights J) (B : Matrix J I ℝ) (d : ℝ) (hd : 0 < d) :
    d * loss a ev d x ≤ ∑ i, ev i * ∑ j, ((1 - graph a x * B : Matrix I I ℝ) j i)^2 := by
  unfold loss value
  rw [mul_div_cancel₀ _ hd.ne']
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (column _ _ (graph_gram a x) i) (hev i)

end Divergence.PairedCertificate
