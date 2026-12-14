import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Matrix Polynomial
open scoped BigOperators Matrix

/-! Genericity in Theorem 1(ii). The augmented design uses `none` for the
intercept and `some j` for feature j. The probability calculation uses
the product of the ordinary Lebesgue measures on all data coordinates. -/

namespace Divergence.Generic

section Lines

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polynomial on every affine line, with continuity on the ambient space. -/
private def Regular (f : E → ℝ) : Prop :=
  Continuous f ∧ ∀ x y : E, ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = f (x + t • y)

private theorem rconst (a : ℝ) : Regular (fun _ : E => a) :=
  ⟨continuous_const, fun _ _ => ⟨C a, fun _ => eval_C⟩⟩

private theorem rsub {f g : E → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1, fun x y => ?_⟩
  obtain ⟨p, hp⟩ := hf.2 x y
  obtain ⟨q, hq⟩ := hg.2 x y
  exact ⟨p - q, fun t => by rw [eval_sub, hp, hq]⟩

private theorem rmul {f g : E → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun x y => ?_⟩
  obtain ⟨p, hp⟩ := hf.2 x y
  obtain ⟨q, hq⟩ := hg.2 x y
  exact ⟨p * q, fun t => by rw [eval_mul, hp, hq]⟩

private theorem rsum {I : Type} [Fintype I] {f : I → E → ℝ}
    (hf : ∀ i, Regular (f i)) : Regular (fun x => ∑ i, f i x) := by
  refine ⟨continuous_finsetSum _ fun i _ => (hf i).1, fun x y => ?_⟩
  choose p hp using fun i => (hf i).2 x y
  exact ⟨∑ i, p i, fun t => by rw [eval_finsetSum]; simp_rw [hp]⟩

private theorem rprod {I : Type} [Fintype I] {f : I → E → ℝ}
    (hf : ∀ i, Regular (f i)) : Regular (fun x => ∏ i, f i x) := by
  refine ⟨continuous_finsetProd _ fun i _ => (hf i).1, fun x y => ?_⟩
  choose p hp using fun i => (hf i).2 x y
  exact ⟨∏ i, p i, fun t => by rw [eval_prod]; simp_rw [hp]⟩

private theorem rdet {I : Type} [Fintype I] [DecidableEq I] {A : E → Matrix I I ℝ}
    (h : ∀ i j, Regular fun x => A x i j) : Regular (fun x => (A x).det) := by
  simp_rw [det_apply']
  exact rsum fun σ => rmul (rconst _) (rprod fun i => h (σ i) i)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every line through a nonzero witness meets the exceptional set only
finitely often. Exchange the direction and scalar variables using Fubini,
then undo the resulting translation and nonzero dilation. -/
private theorem ae_regular (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : Regular f) {x : E} (hx : f x ≠ 0) :
    ∀ᵐ y ∂μ, f y ≠ 0 := by
  have along (y : E) : ∀ᵐ t : ℝ, f (x + t • y) ≠ 0 := by
    obtain ⟨p, hp⟩ := hf.2 x y
    have hne : p ≠ 0 := by
      intro h
      exact hx (by simpa [h] using (hp 0).symm)
    rw [ae_iff]
    apply Set.Finite.measure_zero
    apply (Polynomial.finite_setOfPred_isRoot hne).subset
    intro t ht
    change p.eval t = 0
    rw [hp]
    exact not_not.mp ht
  have meas : MeasurableSet {z : E × ℝ | f (x + z.2 • z.1) ≠ 0} :=
    (isOpen_ne_fun (hf.1.comp (continuous_const.add (continuous_snd.smul continuous_fst)))
      continuous_const).measurableSet
  have almost : ∀ᵐ t : ℝ, ∀ᵐ y ∂μ, f (x + t • y) ≠ 0 :=
    (Measure.ae_ae_comm (p := fun y t => f (x + t • y) ≠ 0) meas).mp
      (Eventually.of_forall along)
  obtain ⟨t, ht, hn⟩ := (almost.and (volume.ae_ne 0)).exists
  have hh := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hn)).ae ht
  have h := (quasiMeasurePreserving_add_left μ (-x)).ae hh
  filter_upwards [h] with y hy
  simpa [smul_smul, hn] using hy

end Lines


/-- Each row contains the label at `none` and its raw features at `some j`. -/
abbrev Data (I J : Type) := (I × Option J) → ℝ

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

noncomputable def design (d : Data I J) : Matrix I (Option J) ℝ :=
  Matrix.of fun i j => match j with
    | none => 1
    | some k => d (i, some k)

noncomputable def labels (d : Data I J) : I → ℝ := fun i => d (i, none)

noncomputable def normal (d : Data I J) := (design d)ᵀ * design d

/-- The affine least squares fit, used on the full column rank locus. -/
noncomputable def fit (d : Data I J) : I → ℝ :=
  design d *ᵥ (normal d)⁻¹ *ᵥ ((design d)ᵀ *ᵥ labels d)

/-- Residual test, with b and c the first two derivatives of σ at zero. -/
noncomputable def gamma (b c : ℝ) (d : Data I J) :=
  c / b ^ 2 * ∑ i, (fit d i - labels d i) * fit d i ^ 2

/-- The normal matrix is invertible precisely when the augmented
design acts injectively on affine coefficients. -/
theorem normal_det_iff (d : Data I J) :
    (normal d).det ≠ 0 ↔ Function.Injective (design d).mulVec := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  constructor
  · intro h u v heq
    apply h
    unfold normal
    rw [← mulVec_mulVec, ← mulVec_mulVec, heq]
  · intro h u v heq
    apply h
    let A := design d
    have hz : Aᵀ *ᵥ (A *ᵥ (u - v)) = 0 := by
      rw [mulVec_mulVec, mulVec_sub]
      exact sub_eq_zero.mpr heq
    have hv : (A *ᵥ (u - v)) ⬝ᵥ (A *ᵥ (u - v)) = 0 := by
      rw [← dotProduct_transpose_mulVec, hz, dotProduct_zero]
    have hu := dotProduct_self_eq_zero.mp hv
    rw [mulVec_sub] at hu
    exact sub_eq_zero.mp hu

theorem fit_normal (d : Data I J) (h : Function.Injective (design d).mulVec) :
    (design d)ᵀ *ᵥ (fit d - labels d) = 0 := by
  have hd := isUnit_iff_ne_zero.mpr ((normal_det_iff d).mpr h)
  unfold fit
  rw [mulVec_sub, mulVec_mulVec]
  change (normal d) *ᵥ ((normal d)⁻¹ *ᵥ _) - _ = 0
  rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec, sub_self]

/-- Orthogonality against every column characterizes the unique fitted values. -/
theorem fit_unique (d : Data I J) (h : Function.Injective (design d).mulVec)
    (u : Option J → ℝ) (hu : (design d)ᵀ *ᵥ (design d *ᵥ u - labels d) = 0) :
    fit d = design d *ᵥ u := by
  have hi : Function.Injective (normal d).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr ((normal_det_iff d).mpr h)))
  have hf := fit_normal d h
  rw [mulVec_sub] at hf hu
  unfold fit at hf ⊢
  apply congrArg (design d).mulVec
  apply hi
  unfold normal
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact (sub_eq_zero.mp hf).trans (sub_eq_zero.mp hu).symm


theorem full_rank (d : Data I J) (h : Function.Injective (design d).mulVec) :
    (design d).rank = Fintype.card J + 1 := by
  rw [← rank_transpose_mul_self]
  exact (rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr ((normal_det_iff d).mpr h)))).trans Fintype.card_option

/-- The residual is perpendicular to every affine predictor. -/
theorem fit_orthogonal (d : Data I J) (h : Function.Injective (design d).mulVec)
    (u : Option J → ℝ) :
    (fit d - labels d) ⬝ᵥ (design d *ᵥ u) = 0 := by
  rw [← dotProduct_transpose_mulVec, fit_normal d h, dotProduct_zero]

/-- The least squares objective splits into its value at the fit and a
nonnegative squared distance to that fit. -/
theorem least_squares (d : Data I J) (h : Function.Injective (design d).mulVec)
    (u : Option J → ℝ) :
    (∑ i, ((design d *ᵥ u) i - labels d i) ^ 2) =
    (∑ i, (fit d i - labels d i) ^ 2) + ∑ i, ((design d *ᵥ u) i - fit d i) ^ 2 := by
  have hf : (fit d - labels d) ⬝ᵥ fit d = 0 := fit_orthogonal d h _
  have hz : ∑ i, (fit d i - labels d i) * ((design d *ᵥ u) i - fit d i) = 0 := by
    change (fit d - labels d) ⬝ᵥ (design d *ᵥ u - fit d) = 0
    rw [dotProduct_sub, hf, fit_orthogonal d h, sub_zero]
  conv_rhs => rw [← add_zero (_ + _), ← mul_zero (2 : ℝ), ← hz, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring


/-- Cramer's rule avoids division by a determinant in the genericity test. -/
private noncomputable def numerator (d : Data I J) : I → ℝ :=
  design d *ᵥ (normal d).cramer ((design d)ᵀ *ᵥ labels d)

private noncomputable def test (d : Data I J) : ℝ :=
  (normal d).det * ∑ i, (numerator d i - (normal d).det * labels d i) *
    (numerator d i * numerator d i)

private theorem regular_test : Regular (test (I := I) (J := J)) := by
  have coord (a : I × Option J) : Regular (fun d : Data I J => d a) := by
    refine ⟨continuous_apply a, fun x y => ⟨C (x a) + X * C (y a), fun t => ?_⟩⟩
    simp
    exact mul_comm _ _
  have hd (i : I) (j : Option J) : Regular (fun d : Data I J => design d i j) := by
    cases j with
    | none => exact rconst 1
    | some j => exact coord (i, some j)
  have hn (i j : Option J) : Regular (fun d : Data I J => normal d i j) := by
    simp only [normal, mul_apply, transpose_apply]
    exact rsum fun k => rmul (hd k i) (hd k j)
  have hy (j : Option J) :
      Regular (fun d : Data I J => ((design d)ᵀ *ᵥ labels d) j) := by
    simp only [mulVec, dotProduct, transpose_apply]
    exact rsum fun k => rmul (hd k j) (coord (k, none))
  have hc (j : Option J) :
      Regular (fun d : Data I J => (normal d).cramer ((design d)ᵀ *ᵥ labels d) j) := by
    simp_rw [cramer_apply]
    apply rdet
    intro i k
    simp only [updateCol_apply]
    by_cases h : k = j
    · simp only [if_pos h]
      exact hy i
    · simp only [if_neg h]
      exact hn i k
  have hv (i : I) : Regular (fun d : Data I J => numerator d i) := by
    unfold numerator
    change Regular (fun d : Data I J => ∑ j, design d i j *
      (normal d).cramer ((design d)ᵀ *ᵥ labels d) j)
    exact rsum fun j => rmul (hd i j) (hc j)
  have hdet := rdet (A := normal) hn
  exact rmul hdet (rsum fun i =>
    rmul (rsub (hv i) (rmul hdet (coord (i, none)))) (rmul (hv i) (hv i)))

private theorem test_eq (d : Data I J) (h : Function.Injective (design d).mulVec) :
    test d = (normal d).det ^ 4 * ∑ i, (fit d i - labels d i) * fit d i ^ 2 := by
  have hn : numerator d = (normal d).det • fit d := by
    unfold numerator fit
    rw [← det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.mpr ((normal_det_iff d).mpr h)),
      mulVec_smul]
  unfold test
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hn, Pi.smul_apply, smul_eq_mul]
  ring

private theorem test_iff (d : Data I J) {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    test d ≠ 0 ↔ Function.Injective (design d).mulVec ∧ gamma b c d ≠ 0 := by
  by_cases h : Function.Injective (design d).mulVec
  · rw [test_eq d h, gamma, mul_ne_zero_iff, mul_ne_zero_iff]
    exact ⟨fun h₁ => ⟨h, div_ne_zero hc (pow_ne_zero 2 hb), h₁.2⟩,
      fun h₁ => ⟨pow_ne_zero 4 ((normal_det_iff d).mpr h), h₁.2.2⟩⟩
  · have hd := not_ne_iff.mp ((normal_det_iff d).not.mpr h)
    simp [test, hd, h]


/-- Use the origin, every coordinate vector and the negative of the first
coordinate vector, padding by zeros. The nonzero residual is concentrated
on three rows and annihilates every affine function. -/
theorem witness [Nonempty J] (hsize : Fintype.card J + 2 ≤ Fintype.card I) :
    ∃ d : Data I J, Function.Injective (design d).mulVec ∧
      ∑ i, (fit d i - labels d i) * fit d i ^ 2 = 2 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨e⟩ : Nonempty (Option (Option J) ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option, Fintype.card_option]; exact hsize)
  let a := e none
  let o := e (some none)
  let p (j : J) := e (some (some j))
  let x (i : I) (j : J) : ℝ :=
    (if p j = i then 1 else 0) - (if a = i ∧ j = j₀ then 1 else 0)
  let r : I → ℝ := Pi.single a 1 + Pi.single (p j₀) 1 - Pi.single o 2
  let d : Data I J := fun z => match z.2 with
    | none => x z.1 j₀ - r z.1
    | some j => x z.1 j
  have xo (j : J) : x o j = 0 := by simp [x, p, o, a]
  have xa (j : J) : x a j = -(if j = j₀ then 1 else 0) := by simp [x, p, a]
  have xp (j k : J) : x (p j) k = if k = j then 1 else 0 := by simp [x, p, a]
  have atZero (v : Option J → ℝ) : (design d *ᵥ v) o = v none := by
    simp [mulVec, dotProduct, Fintype.sum_option, design, d, xo]
  have atUnit (j : J) (v : Option J → ℝ) : (design d *ᵥ v) (p j) = v none + v (some j) := by
    simp [mulVec, dotProduct, Fintype.sum_option, design, d, xp, ite_mul]
  have hi : Function.Injective (design d).mulVec := by
    intro u v huv
    have huv₀ : u none = v none := by simpa [atZero] using congrFun huv o
    funext j
    cases j with
    | none => exact huv₀
    | some j => simpa [atUnit, huv₀] using congrFun huv (p j)
  refine ⟨d, hi, ?_⟩
  have hr : (design d)ᵀ *ᵥ r = 0 := by
    funext j
    change (design d)ᵀ j ⬝ᵥ r = 0
    unfold r
    rw [dotProduct_sub, dotProduct_add, dotProduct_single,
        dotProduct_single, dotProduct_single]
    cases j with
    | none => norm_num [design]
    | some j => simp [design, d, xa, xo, xp]
  let v : Option J → ℝ := Pi.single (some j₀) 1
  have hv (i : I) : (design d *ᵥ v) i = x i j₀ := by
    unfold v
    rw [mulVec_single_one]
    rfl
  have he : design d *ᵥ v - labels d = r := by
    funext i
    rw [Pi.sub_apply, hv]
    exact sub_sub_cancel _ _
  have hf := fit_unique d hi v (by rw [he, hr])
  change (fit d - labels d) ⬝ᵥ (fun i => fit d i ^ 2) = 2
  rw [hf, he]
  unfold r
  rw [sub_dotProduct, add_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct]
  norm_num [hv, xa, xp, xo]


/-- The two data tests in Theorem 1(ii) hold on an open dense set of
full Lebesgue measure for any nonzero choices of σ'(0) and σ''(0). -/
theorem generic_data [Nonempty J] (hsize : Fintype.card J + 2 ≤ Fintype.card I)
    {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    let good := {d : Data I J | Function.Injective (design d).mulVec ∧ gamma b c d ≠ 0}
    IsOpen good ∧ Dense good ∧ volume goodᶜ = 0 := by
  classical
  intro good
  have hg : good = {d : Data I J | test d ≠ 0} :=
    Set.ext fun d => (test_iff d hb hc).symm
  obtain ⟨d, hi, hr⟩ := witness hsize
  have hne : test d ≠ 0 := by
    rw [test_eq d hi, hr]
    exact mul_ne_zero (pow_ne_zero 4 ((normal_det_iff d).mpr hi)) (by norm_num)
  have hae : ∀ᵐ x : Data I J, test x ≠ 0 := ae_regular volume regular_test hne
  rw [hg]
  exact ⟨isOpen_ne_fun regular_test.1 continuous_const, Measure.dense_of_ae hae, ae_iff.mp hae⟩

end Divergence.Generic
