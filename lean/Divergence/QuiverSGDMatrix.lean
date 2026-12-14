import Divergence.Intrinsic
import Divergence.Update

/-! Matrix realization of the polar step on a product of Stiefel manifolds.

The standard embedded-manifold description is isolated in Product:
tangent vectors are exactly the solutions of the differentiated row
constraint and the metric is the real Frobenius inner product.
The hypotheses about R below specify polar normalization of the sum
of a point and a tangent vector, with no assumption on projected SGD. -/

noncomputable section
namespace Divergence.QuiverSGDMatrix
open Manifold Bundle Matrix Paths
open scoped RealInnerProductSpace Matrix ContDiff

variable {V : Type} [Fintype V] {Q : Shape V} {𝕜 : Type} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]

local notation "𝓡" => 𝓘(ℝ,ℝ)

/-- The real product inner product sums a real trace over vertices. -/
def pairing (A B : Rep Q 𝕜) : ℝ := ∑ i, RCLike.re ((A i * (B i)ᴴ).trace)

/-- The solutions of the linearized row constraint at B. -/
def tangentAt (B T : Rep Q 𝕜) : Prop := ∀ i, T i * (B i)ᴴ + B i * (T i)ᴴ = 0

/-- Standard geometric data of the product of row Stiefel manifolds. -/
structure Product (Q : Shape V) (𝕜 : Type) [RCLike 𝕜]
    (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] where
  rows : M → Rep Q 𝕜
  injective : Function.Injective rows
  normalized : ∀ x, Normalized (rows x)
  velocity : ∀ x : M, TangentSpace I x →ₗ[ℝ] Rep Q 𝕜
  constraint : ∀ x v, tangentAt (rows x) (velocity x v)
  full : ∀ x T, tangentAt (rows x) T → ∃ v, velocity x v = T
  metric : ∀ (x : M) (u v : TangentSpace I x), ⟪u,v⟫ = pairing (velocity x u) (velocity x v)

variable (P : Product Q 𝕜 I M)

/-- Polar retraction as an operation on tangent vectors at a frame. -/
def IsPolar (R : TangentBundle I M → M) : Prop :=
  ∀ (x : M) (v : TangentSpace I x) (i : V),
    P.rows (R ⟨x,v⟩) i = Stiefel.polar (P.rows x i + P.velocity x v i)

/-- An ambient derivative is any extension representing the differential
on tangent directions. No transformation rule away from the product is required. -/
def Ambient (f : M → ℝ) (A : M → Rep Q 𝕜) : Prop :=
  ∀ (x : M) (v : TangentSpace I x),
    mfderiv I 𝓡 f x v = pairing (A x) (P.velocity x v)

omit [Fintype V] in
theorem projected_tangent {B : Rep Q 𝕜} (hB : Normalized B) (A : Rep Q 𝕜) :
    tangentAt B (fun i => Stiefel.tangent (B i) (A i)) :=
  fun i => Stiefel.tangent_condition (B i) (A i) (hB i)

/-- Orthogonal projection onto tangent directions leaves every pairing
with a tangent vector unchanged. -/
theorem projected_pairing (B A T : Rep Q 𝕜) (h : tangentAt B T) :
    pairing (fun i => Stiefel.tangent (B i) (A i)) T = pairing A T := by
  apply Finset.sum_congr rfl
  intro i _
  have hi := Stiefel.tangent_orthogonal (B i) (A i) (T i) (h i)
  rw [Matrix.sub_mul,Matrix.trace_sub,map_sub,sub_eq_zero] at hi
  exact hi.symm

/-- The projected ambient derivative is the Riemannian gradient,
independently of the chosen extension. -/
theorem gradient {f : M → ℝ} {A : M → Rep Q 𝕜} (hA : Ambient P f A)
    (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D) (x : M) (g : D)
    (hg : ∀ v : TangentSpace I x, mfderiv I 𝓡 f x v = ⟪g,frame x v⟫) :
    P.velocity x ((frame x).symm g) =
      fun i => Stiefel.tangent (P.rows x i) (A x i) := by
  obtain ⟨u,hu⟩ := P.full x _ (projected_tangent (P.normalized x) (A x))
  have he : frame x u = g := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨w,rfl⟩ := (frame x).surjective v
    rw [LinearIsometryEquiv.inner_map_map,P.metric,hu,
      projected_pairing _ _ _ (P.constraint x w),← hA,hg]
  rw [← he,LinearIsometryEquiv.symm_apply_apply,hu]

/-- A gradient step followed by the polar retraction is exactly the lifted
update of the algorithms section, vertex by vertex. -/
theorem update {R : TangentBundle I M → M} (hr : IsPolar P R)
    {f : M → ℝ} {A : M → Rep Q 𝕜} (hA : Ambient P f A)
    (frame : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] D) (x : M) (g : D)
    (hg : ∀ v : TangentSpace I x, mfderiv I 𝓡 f x v = ⟪g,frame x v⟫)
    (η : ℝ) :
    P.rows (R ⟨x,(-η) • (frame x).symm g⟩) =
      Update.step (P.rows x) (A x) η := by
  funext i
  rw [hr,map_smul,gradient P hA frame x g hg,Pi.smul_apply,neg_smul,← sub_eq_add_neg]
  rfl

end Divergence.QuiverSGDMatrix
