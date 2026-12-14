import Divergence.OutputsModel
import Divergence.OutputsFit
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.Outputs
variable {I J : Type*} [Fintype I] [Fintype J]
section Matrix
local notation "H" => EuclideanSpace ℝ I
local notation "W" => EuclideanSpace ℝ J
local notation "M" => EuclideanSpace ℝ (I × J)

/-- The matrix h wᵀ is given the Euclidean norm of its entries. -/
def outer : H →L[ℝ] W →L[ℝ] M := by
  refine LinearMap.toContinuousLinearMap
    { toFun := fun h => LinearMap.toContinuousLinearMap
        { toFun := fun w => WithLp.toLp 2 fun i => h i.1 * w i.2
          map_add' := by intro x y; ext; simp [mul_add]
          map_smul' := by intro c x; ext; simp [mul_left_comm] }
      map_add' := by intro x y; ext; simp [add_mul]
      map_smul' := by intro c x; ext; simp [mul_assoc] }

theorem outer_inner (u : H) (w : W) (v : H) (z : W) :
    ⟪outer u w,outer v z⟫ = ⟪u,v⟫ * ⟪w,z⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪u i * w j,v i * z j⟫ = ⟪u i,v i⟫ * ⟪w j,z j⟫
  simp only [Real.inner_apply]
  ring


end Matrix
open Filter Set Topology MeasureTheory OutputsModel
variable {T U : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ T] [FiniteDimensional ℝ U]

set_option maxHeartbeats 380000 in
private theorem by_pairing
    {H W M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Nontrivial W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ W] [FiniteDimensional ℝ M]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [μ.IsAddHaarMeasure] (ν : Measure H) [ν.IsAddHaarMeasure]
    (A : H →L[ℝ] W →L[ℝ] M)
    (hip : ∀ u w v z, ⟪A u w,A v z⟫ = ⟪u,v⟫ * ⟪w,z⟫)
    (B : T → U →L[ℝ] H) (smoothB : ContDiff ℝ 2 B)
    (column : ∃ θ a, B θ a ≠ 0) :
    ∃ S : Set (M × H),
      IsOpen S ∧ Dense S ∧ (μ.prod ν) Sᶜ = 0 ∧
      ∀ p ∈ S, ∃ V : Set (State T U (W)),
      IsOpen V ∧ V.Nonempty ∧ ∀ a ∈ V, ∃ θ : ℝ → State T U (W),
        θ 0 = a ∧ (∀ t, 0 ≤ t → HasDerivAt θ (-gradient (loss B A p.1 p.2) (θ t)) t) ∧
        Tendsto (fun t => ‖output (θ t)‖) atTop atTop ∧
        Tendsto (fun t => feature B (θ t)) atTop (𝓝 0) ∧
        ∃ l, Tendsto (fun t => loss B A p.1 p.2 (θ t)) atTop (𝓝 l) ∧
          ∃ x, loss B A p.1 p.2 x < l := by
  let K := closure (range (product B A))
  obtain ⟨θ,a,hc⟩ := column
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  have line : ∃ c : M, c ≠ 0 ∧ ∀ t : ℝ, t • c ∈ K := by
    refine ⟨A (B θ a) v, norm_pos_iff.mp ?_,?_⟩
    · rw [OutputsFit.norm_outer hip]
      exact mul_pos (norm_pos_iff.mpr hc) (norm_pos_iff.mpr hv)
    · intro t
      refine subset_closure ⟨pack θ a (t • v),?_⟩
      change A (B θ a) (t • v) = _
      exact map_smul (A (B θ a)) t v
  have hk : K ⊆ closure {P | ∃ h w, P = A h w} := by
    apply closure_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨feature B x,output x,rfl⟩
  obtain ⟨opn,ds,full⟩ := OutputsGeneric.generic μ ν K isClosed_closure A hk line
  refine ⟨_,opn,ds,full,?_⟩
  intro p hp
  have hg : OutputsGeneric.Good K A p.1 p.2 := @interior_subset _ _ {q : M × H | OutputsGeneric.Good K A q.1 q.2} p hp
  refine OutputsFit.apply_fit (feature (W := W) B) output A hip p.1 p.2
    (loss B A p.1 p.2) balance (fun _ => rfl) (smooth B A p.1 p.2 smoothB)
    (smooth_feature B smoothB).continuous bound ?_ (drift B A p.1 p.2 smoothB) hg
  intro x t _
  refine ⟨pack (theta x) (t • coeff x) (t⁻¹ • output x),?_,rfl⟩
  change (B (theta x)) (t • coeff x) = t • (B (theta x)) (coeff x)
  exact map_smul (B (theta x)) t (coeff x)

set_option maxHeartbeats 500000 in
/-- Appendix D, two supervised outputs. The first target is the
matrix Y. The second is the scalar vector y. The hypothesis on the
column only requires the network to realize one nonzero feature. -/
theorem supervised (J : Type*) [Fintype J] [Nonempty J]
    (μ : Measure (EuclideanSpace ℝ (I × J))) [μ.IsAddHaarMeasure]
    (ν : Measure (EuclideanSpace ℝ I)) [ν.IsAddHaarMeasure]
    (B : T → U →L[ℝ] EuclideanSpace ℝ I) (smoothB : ContDiff ℝ 2 B)
    (column : ∃ θ a, B θ a ≠ 0) :
    ∃ S : Set (EuclideanSpace ℝ (I × J) × EuclideanSpace ℝ I),
      IsOpen S ∧ Dense S ∧ (μ.prod ν) Sᶜ = 0 ∧
      ∀ p ∈ S, ∃ V : Set (State T U (EuclideanSpace ℝ J)),
      IsOpen V ∧ V.Nonempty ∧ ∀ a ∈ V, ∃ θ : ℝ → State T U (EuclideanSpace ℝ J),
        θ 0 = a ∧ (∀ t, 0 ≤ t → HasDerivAt θ (-gradient (loss B outer p.1 p.2) (θ t)) t) ∧
        Tendsto (fun t => ‖output (θ t)‖) atTop atTop ∧
        Tendsto (fun t => feature B (θ t)) atTop (𝓝 0) ∧
        ∃ l, Tendsto (fun t => loss B outer p.1 p.2 (θ t)) atTop (𝓝 l) ∧
          ∃ x, loss B outer p.1 p.2 x < l := by
  have h := by_pairing (H := EuclideanSpace ℝ I) (W := EuclideanSpace ℝ J)
    (M := EuclideanSpace ℝ (I × J)) (T := T) (U := U)
    μ ν (outer (I := I) (J := J)) (outer_inner (I := I) (J := J)) B smoothB column
  exact h

end Divergence.Outputs
