import Divergence.ReferenceCoordinates
import Mathlib.Analysis.Normed.Ring.Units

/-! A coordinate-independent computation of tangent projection using a
fixed set of parameter directions. Their Gram operator is invertible on
a whole neighborhood, even when no continuously chosen bases for the
tangent and normal spaces are given. -/

open Set Module
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceGram
open ReferenceCoordinates ReferenceOrthogonal ReferenceRank ReferenceSection

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {N r : ℕ} {f : T → V N} {t : T} {a : Split N r}

theorem pairing (a : Split N r) (v w : V N) :
    ⟪embed N v,embed N w⟫ = ⟪a.z v,a.z w⟫+⟪a.n v,a.n w⟫ := by
  have h (y : V N) : ‖embed N y‖^2 = ‖a.z y‖^2 + ‖a.n y‖^2 := by
    rw [a.orthogonal,EuclideanSpace.real_norm_sq_eq]
    rfl
  have e := h (v+w)
  rw [map_add,map_add,map_add,norm_add_sq_real,norm_add_sq_real,norm_add_sq_real] at e
  linarith only [e,h v,h w]

def frame (D : T →L[ℝ] V N) (J : E r →L[ℝ] T) : E r →L[ℝ] E N :=
  (embed N).toContinuousLinearMap.comp (D.comp J)

def gram (D : T →L[ℝ] V N) (J : E r →L[ℝ] T) : E r →L[ℝ] E r :=
  (frame D J).adjoint.comp (frame D J)

def coeff (D : T →L[ℝ] V N) (J : E r →L[ℝ] T) : V N →L[ℝ] E r :=
  (Ring.inverse (gram D J)).comp ((frame D J).adjoint.comp (embed N).toContinuousLinearMap)

/-- Choose directions orthonormal after applying the sampled derivative. -/
theorem unit_frame (ha : Regular f t r a) :
    ∃ J : E r →L[ℝ] T, gram (fderiv ℝ f t) J = 1 := by
  let D := fderiv ℝ f t
  obtain ⟨J,hj⟩ := (a.z.comp D).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ha.surj)
  have hj' (p) : a.z (D (J p)) = p := DFunLike.congr_fun hj p
  have hn (p) : a.n (D (J p)) = 0 := (ha.ker _).mpr ⟨_,rfl⟩
  use J
  ext1 p
  apply ext_inner_right ℝ
  intro q
  change ⟪(frame D J).adjoint (frame D J p),q⟫ = ⟪p,q⟫
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪embed N (D (J p)),embed N (D (J q))⟫ = _
  rw [pairing a,hj',hj',hn,inner_zero_left,add_zero]

variable {D : T →L[ℝ] V N} {J : E r →L[ℝ] T}

theorem left (hu : IsUnit (gram D J)) (p : E r) :
    coeff D J (D (J p)) = p :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) p

/-- An invertible Gram operator certifies independence of r columns. -/
theorem independent (hu : IsUnit (gram D J)) :
    ∃ d : Fin r → T, LinearIndependent ℝ (D ∘ d) := by
  let b := finBasisOfFinrankEq ℝ (E r) (n := r) finrank_euclideanSpace_fin
  let d := fun i => J (b i)
  have he : (coeff D J).toLinearMap ∘ (D ∘ d) = b := by funext i; exact left hu _
  refine ⟨d,LinearIndependent.of_comp (coeff D J).toLinearMap ?_⟩
  rw [he]
  exact b.linearIndependent

/-- Orthogonality of the residual follows by applying the adjoint to
the Gram formula. -/
private theorem perp (hu : IsUnit (gram D J)) (y : V N) (p : E r) :
    ⟪embed N (y-D (J (coeff D J y))),embed N (D (J p))⟫ = 0 := by
  have eq : (frame D J).adjoint (embed N (y-D (J (coeff D J y)))) = 0 := by
    rw [map_sub,map_sub]
    apply sub_eq_zero.mpr
    exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu)
      ((frame D J).adjoint (embed N y))).symm
  change ⟪_,frame D J p⟫ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left,eq,inner_zero_left]

theorem projects (ha : Regular f t r a) (hr : Limit (fderiv ℝ f t) r)
    (hu : IsUnit (gram (fderiv ℝ f t) J)) (y : V N) :
    a.z (fderiv ℝ f t (J (coeff (fderiv ℝ f t) J y))) = a.z y := by
  let D := fderiv ℝ f t
  let e := y-D (J (coeff D J y))
  have hh (v) : D v = D (J (coeff D J (D v))) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    have hl : Limit D (finrank ℝ (E r)) := by rw [finrank_euclideanSpace_fin]; exact hr
    exact kernel hl (coeff D J) J (left hu) _ (by rw [map_sub,map_sub,left hu,sub_self])
  have hz : a.z e = 0 := by
    apply ext_inner_right ℝ
    intro p
    obtain ⟨v,hv⟩ := ha.surj p
    have h := perp hu y (coeff D J (D v))
    rw [← hh v,pairing a,(ha.ker _).mpr (show D v ∈ range (fderiv ℝ f t) from ⟨v,rfl⟩),
      inner_zero_right,add_zero] at h
    rw [inner_zero_left,← hv]
    exact h
  unfold e at hz
  rw [map_sub] at hz
  exact (sub_eq_zero.mp hz).symm

end Divergence.ReferenceGram
