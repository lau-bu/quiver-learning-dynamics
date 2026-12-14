import Divergence.ProjectionTangent

/-! The full Euclidean change of variables before division by the
variance. Retaining the raw nonroot columns avoids redundant
coordinates for the first orthonormal frame. -/
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Divergence.ProjectionMeasurements
open Divergence.ProjectionQR Divergence.ProjectionDraw Divergence.ProjectionOrder
open Divergence.ProjectionSpin Divergence.ProjectionTarget Divergence.ProjectionTangent

abbrev Inputs (V I : Type) := (V × I → ℝ) × ℝ
abbrev Output (V I J : Type) [LinearOrder J] := Inputs V I × Variables I J

variable {I J V : Type} [Fintype V] [Fintype I] [Fintype J] [LinearOrder J]
  [Blocks I J] {S : Matrix V V ℝ} {x : Entries V I J}

def record (S : Matrix V V ℝ) (x : Entries V I J) : Output V I J :=
  ((first x,mean (moments S x)),extract (moments S x))

theorem smooth (S : Matrix V V ℝ) (hx : Full x) : ContDiffAt ℝ 2 (record S) x := by
  let : DecidableEq V := Classical.typeDecidableEq V
  have hf := ProjectionQR.smooth hx
  have ht : ContDiffAt ℝ 2 (fun x : Entries V I J => (frame x)ᵀ) x :=
    PairedMatrix.cmat (fun i j => PairedMatrix.centry hf j i)
  have hm : ContDiffAt ℝ 2 (moments S) x :=
    PairedMatrix.cmul (PairedMatrix.cmul ht contDiffAt_const) hf
  have hmean : ContDiffAt ℝ 2 (fun y => mean (moments S y)) x := by
    unfold mean Matrix.trace
    exact (ContDiffAt.sum (fun i _ => PairedMatrix.centry hm i i)).div_const _
  have hc : ContDiffAt ℝ 2 (first (V := V) (I := I) (J := J)) x := by
    unfold first
    exact contDiffAt_pi.mpr fun p =>
      (ContinuousLinearMap.proj (p.1,.inl p.2) : Entries V I J →L[ℝ] ℝ).contDiff.contDiffAt
  exact (hc.prodMk hmean).prodMk ((contDiffAt_pi.mpr fun k =>
    PairedMatrix.centry hm (index (ProjectionFace.row k)) (.inr (some (ProjectionFace.col k)))).prodMk
    (contDiffAt_pi.mpr fun i => PairedMatrix.centry hm (index i) (.inr none)))

theorem first_deriv (S : Matrix V V ℝ) (hx : Full x) (y : V × I → ℝ) :
    (fderiv ℝ (record S) x (extend J y)).1.1 = y := by
  let f := fun t : ℝ => x + t • extend J y
  have hf : HasDerivAt f (extend J y) 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0:ℝ)).smul_const (extend J y)).const_add x
  have hh : HasFDerivAt (record S) (fderiv ℝ (record S) x) (f 0) := by
    rw [show f 0 = x by simp [f]]
    exact ((smooth S hx).differentiableAt (by decide)).hasFDerivAt
  let π := (ContinuousLinearMap.fst ℝ (V × I → ℝ) ℝ).comp
    (ContinuousLinearMap.fst ℝ (Inputs V I) (Variables I J))
  apply (π.hasFDerivAt.comp_hasDerivAt 0 (hh.comp_hasDerivAt 0 hf)).unique
  have h : HasDerivAt (fun t : ℝ => first x + t • y) y 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add (first x)
  exact h

theorem variation [DecidableEq V] (hs : Sᵀ = S)
    (hr : (Projection.joint S (Projection.data x)).rank = 2 * Fintype.card (Columns I J))
    (s : ℝ) (v : Variables I J) :
    ∃ y, fderiv ℝ (record S) x y = ((0,s),v) := by
  obtain ⟨K,hk,h0,he⟩ := perturb hs hr s v
  have hx := of_rank S hr
  have hd := derivative hs hx hk he
  have hm : HasDerivAt (fun t => mean (moments S (ray K x t))) s 0 := by
    have h : HasDerivAt (fun t => mean (moments S (ray K x t)))
        (mean ((half s v)ᵀ + half s v)) 0 := by
      unfold mean Matrix.trace
      exact (HasDerivAt.fun_sum (fun i _ => PairedMatrix.dentry hd i i)).div_const _
    rwa [mean_eq] at h
  have hv : HasDerivAt (fun t => extract (moments S (ray K x t))) v 0 := by
    have h : HasDerivAt (fun t => extract (moments S (ray K x t)))
        (extract ((half s v)ᵀ + half s v)) 0 :=
      (hasDerivAt_pi.mpr (fun k => PairedMatrix.dentry hd (index (ProjectionFace.row k))
        (.inr (some (ProjectionFace.col k))))).prodMk
        (hasDerivAt_pi.mpr (fun i => PairedMatrix.dentry hd (index i) (.inr none)))
    rwa [ProjectionTarget.recover] at h
  have hy : HasDerivAt (fun t => first (ray K x t)) 0 0 := by
    conv => arg 2; rw [← h0]
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const
      (first (direction K x))).const_add (first x)
  have hh : HasFDerivAt (record S) (fderiv ℝ (record S) x) (ray K x 0) := by
    rw [start]
    exact ((smooth S hx).differentiableAt (by decide)).hasFDerivAt
  exact ⟨direction K x,(hh.comp_hasDerivAt 0 (deriv_ray K x)).unique ((hy.prodMk hm).prodMk hv)⟩

/-- The first block is free. A skew perturbation can therefore correct
the remaining coordinates without affecting that block. -/
theorem surjective [DecidableEq V] (hs : Sᵀ = S)
    (hr : (Projection.joint S (Projection.data x)).rank = 2 * Fintype.card (Columns I J)) :
    Function.Surjective (fderiv ℝ (record S) x) := by
  rintro ⟨⟨y,s⟩,v⟩
  let a := fderiv ℝ (record S) x (extend J y)
  obtain ⟨b,hb⟩ := variation hs hr (s - a.1.2) (v - a.2)
  refine ⟨extend J y + b,?_⟩
  rw [map_add,hb]
  have h : a.1.1 = y := first_deriv S (of_rank _ hr) y
  exact Prod.ext (Prod.ext ((add_zero _).trans h) (add_sub_cancel _ _)) (add_sub_cancel _ _)

end Divergence.ProjectionMeasurements
