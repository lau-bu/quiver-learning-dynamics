import Divergence.PairedChart
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

/-! Perturb an arbitrary full frame into a graph frame. The characteristic
polynomial proves density without imposing any angle condition on pivots. -/
open Matrix Filter Topology Divergence.PairedMatrix Divergence.PairedChart
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Divergence.PairedDensity

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem chart_below (a : Axes I J) (ev : I → ℝ) (d : ℝ) {B : Matrix I J ℝ}
    (hB : IsUnit (Bᵀ * B).det) {b : ℝ} (hb : value ev d B < b) :
    ∃ x, loss a ev d x < b := by
  let A := fun t : ℝ => B + t • a.Pᵀ
  have hc : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
  have ha : A 0 = B := by simp [A]
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), value ev d (A t) < b := by
    have hl := hc.tendsto 0
    rw [ha] at hl
    exact ((value_smooth ev d hB).continuousAt.tendsto.comp hl).eventually (gt_mem_nhds hb)
  by_contra! h
  let M := -(a.P * B)
  have inf : Set.Infinite {t : ℝ | M.charpoly.eval t = (0 : Polynomial ℝ).eval t} := by
    apply infinite_of_mem_nhds (0:ℝ)
    filter_upwards [hv] with t ht
    have nh : ¬ IsUnit (a.P * A t).det := by
      intro hu
      exact (not_le.mpr ht) ((loss_chart a ev d hu) ▸ h (chart a (A t)))
    change M.charpoly.eval t = (0 : Polynomial ℝ).eval t
    rw [Matrix.eval_charpoly,Polynomial.eval_zero]
    have eq : scalar J t - M = a.P * A t := by
      simp only [M,A,Matrix.mul_add,Matrix.mul_smul,a.pp,sub_neg_eq_add]
      rw [add_comm]
      congr 1
      ext i j
      simp [Matrix.scalar_apply,Matrix.one_apply,Matrix.diagonal_apply]
    rw [eq]
    exact not_ne_iff.mp (fun hn => nh (isUnit_iff_ne_zero.mpr hn))
  exact M.charpoly_monic.ne_zero (Polynomial.eq_of_infinite_eval_eq _ _ inf)

variable {r : ℕ}

/-- The first r coordinate columns in the principal basis. -/
def leading (r : ℕ) : Matrix (Fin (2*r)) (Fin r) ℝ :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

theorem leading_orthogonal (r : ℕ) : (leading r)ᵀ * leading r = 1 := by
  ext i j
  let l : Fin (2*r) := ⟨i.val,by omega⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · simp only [leading,Matrix.of_apply,Matrix.transpose_apply,l,if_true,one_mul,Matrix.one_apply]
    simp [Fin.ext_iff]
  · intro k _ hk
    have : k.val ≠ i.val := fun he => hk (Fin.ext he)
    simp [leading,this]

theorem leading_diag (i : Fin (2*r)) : proj (leading r) i i = if i.val < r then 1 else 0 := by
  rw [proj,leading_orthogonal,inv_one,Matrix.mul_one,Matrix.mul_apply]
  split_ifs with hi
  · let l : Fin r := ⟨i.val,hi⟩
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · simp [leading,l]
    · intro k _ hk
      have hh : i.val ≠ k.val := fun he => hk (Fin.ext he.symm)
      simp [leading,hh]
  · exact Finset.sum_eq_zero fun k _ => by
      have hh : i.val ≠ k.val := by omega
      simp [leading,hh]

theorem leading_loss (ev : ℕ → ℝ) (r : ℕ) (d : ℝ) :
    value (fun i => ev i.val) d (leading r) =
    (∑ i ∈ Finset.range r, ev (r+i)) / d := by
  let f := fun i : ℕ => ev i * (1 - if i < r then 1 else 0)
  unfold value
  simp only [leading_diag]
  rw [Fin.sum_univ_eq_sum_range f, two_mul, Finset.sum_range_add]
  have hz : (∑ i ∈ Finset.range r, f i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [f,Finset.mem_range.mp hi]
  rw [hz,zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [f]

end Divergence.PairedDensity
