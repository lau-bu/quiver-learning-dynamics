import Divergence.ProjectionMeasurements
import Divergence.ProjectionSubmersion

/-! Measurability of the QR coefficients, including rank-deficient
inputs, and the change from raw to normalized covariance entries. -/
open Matrix Set InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ProjectionBorel
open Divergence.ProjectionQR Divergence.ProjectionDraw Divergence.ProjectionOrder
open Divergence.ProjectionTarget Divergence.ProjectionTangent Divergence.ProjectionMeasurements

variable {I J V L : Type} [Fintype V] [Fintype I] [Fintype J] [LinearOrder J]
  [Blocks I J] [Fintype L] [LinearOrder L] [LocallyFiniteOrderBot L] [WellFoundedLT L]

omit [Fintype L] in
theorem vector (i : L) :
    Measurable (fun x : V × L → ℝ => gramSchmidt ℝ (columns x) i) := by
  have hc (j : L) : Measurable (fun x : V × L → ℝ => columns x j) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V => ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr (fun v => measurable_pi_apply (v,j)))
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp_rw [ProjectionSchmidt.step (columns _) i]
    apply (hc i).sub
    apply Finset.measurable_fun_sum
    intro j hj
    have h := ih j (Finset.mem_Iio.mp hj)
    have hu : Measurable (fun x : V × L → ℝ =>
        ⟪gramSchmidt ℝ (columns x) j,columns x i⟫) :=
      (continuous_fst.inner (𝕜 := ℝ) continuous_snd).measurable.comp (h.prodMk (hc i))
    exact (hu.div (h.norm.pow_const 2)).smul h

omit [Fintype L] in
theorem entry (v : V) (i : L) : Measurable (fun x : V × L → ℝ => frame x v i) := by
  have h : Measurable (fun x : V × L → ℝ => gramSchmidtNormed ℝ (columns x) i) := by
    have hu := vector (V := V) i
    simpa only [gramSchmidtNormed,RCLike.ofReal_real_eq_id,id_eq,Pi.smul_apply,Pi.inv_apply]
      using! hu.norm.inv.smul hu
  exact (EuclideanSpace.proj v).continuous.measurable.comp h

theorem measurable_record (S : Matrix V V ℝ) :
    Measurable (record (I := I) (J := J) S) := by
  have he (i j : Columns I J) :
      Measurable (fun x : Entries V I J => moments S x i j) := by
    simp only [moments,Matrix.mul_apply,Matrix.transpose_apply]
    apply Finset.measurable_fun_sum
    intro v _
    apply Measurable.mul _ (entry v j)
    exact Finset.measurable_fun_sum _ (fun u _ => (entry u i).mul measurable_const)
  have hmean : Measurable (fun x : Entries V I J => mean (moments S x)) :=
    (Finset.measurable_fun_sum _ (fun i _ => he i i)).div measurable_const
  have hfirst : Measurable (first (I := I) (J := J) (V := V)) :=
    measurable_pi_iff.mpr fun p => measurable_pi_apply _
  exact (hfirst.prodMk hmean).prodMk ((measurable_pi_iff.mpr (fun p =>
    he (index (ProjectionFace.row p)) (.inr (some (ProjectionFace.col p))))).prodMk
    (measurable_pi_iff.mpr (fun i => he (index i) (.inr none))))

theorem measurable_safe : Measurable safe := by
  have h : Measurable (fun t : ℝ => if 0 < t then t else 1) :=
    measurable_id.ite (isOpen_lt continuous_const continuous_id).measurableSet measurable_const
  have he : (fun t : ℝ => (safe t).val) = fun t => if 0 < t then t else 1 := by
    ext t
    by_cases ht : 0 < t <;> simp [safe,ht]
  have hh : Measurable (fun t => (safe t).val) := he.symm ▸ h
  exact hh.subtype_mk

local instance {V I : Type} : MeasurableSpace (Base V I) := borel _
local instance {V I : Type} : BorelSpace (Base V I) := ⟨rfl⟩

def base (J : Type) [Fintype J] [Blocks I J] (b : Inputs V I) : Base V I :=
  (ProjectionLift.left (frame (extend J b.1)),safe b.2)

omit [LinearOrder J] in
theorem measurable_base : Measurable (base (V := V) (I := I) J) := by
  let e := fun p : (V × I → ℝ) × {s : ℝ // 0 < s} => (Projection.data p.1,p.2)
  have hc : Continuous e := by
    refine Continuous.prodMk ?_ continuous_snd
    apply continuous_matrix
    intro i j
    exact (continuous_apply (i,j)).comp continuous_fst
  have he : Measurable (fun b : Inputs V I => extend J b.1) := by
    apply measurable_pi_iff.mpr
    rintro ⟨v,i|j⟩
    · exact (measurable_pi_apply (v,i)).comp measurable_fst
    · exact measurable_const
  have hh : Measurable (fun b : Inputs V I => fun p : V × I =>
      frame (extend J b.1) p.1 (.inl p.2)) :=
    measurable_pi_iff.mpr (fun p => (entry _ _).comp he)
  exact hc.measurable.comp (hh.prodMk (measurable_safe.comp measurable_snd))

def normalize (p : Output V I J) : ProjectionFamily.Sample (Base V I) I J :=
  (base J p.1,(safe p.1.2).val⁻¹ • p.2)

theorem measurable_normalize : Measurable (normalize (V := V) (I := I) (J := J)) := by
  have hm : Measurable (fun p : Output V I J => (safe p.1.2).val) :=
    measurable_subtype_coe.comp (measurable_safe.comp (measurable_snd.comp measurable_fst))
  exact (measurable_base.comp measurable_fst).prodMk (hm.inv.smul measurable_snd)

theorem agree (S : Matrix V V ℝ) (x : Entries V I J) :
    normalize (record S x) = features S (frame x) := by
  apply Prod.ext
  · exact Prod.ext (ProjectionOrder.recover x) rfl
  · apply Prod.ext
    · funext p
      simp [normalize,record,mean,moments,features,extract,variance,div_eq_inv_mul]
    · funext i
      simp [normalize,record,mean,moments,features,extract,variance,div_eq_inv_mul]

end Divergence.ProjectionBorel
