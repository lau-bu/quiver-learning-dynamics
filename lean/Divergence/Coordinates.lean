import Divergence.Tube
import Divergence.Partials
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Euclidean parameters of Theorem 1(ii)

The three coordinate blocks hold the affine coefficients, oriented
output weights and oriented input scales. The design map X takes
affine coefficients to their evaluations on the training set.
-/

open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.Coordinates
variable {κ J ι : Type*} [Fintype κ] [Fintype J] [Fintype ι]

local notation "E" => EuclideanSpace ℝ (κ ⊕ (J ⊕ J))
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

/-- The affine coefficients. -/
def u (θ : E) : U := WithLp.toLp 2 fun k => θ (.inl k)

/-- The oriented output weights. -/
def w (j : J) (θ : E) : ℝ := θ (.inr (.inl j))

/-- The oriented input scales. -/
def z (j : J) (θ : E) : ℝ := θ (.inr (.inr j))

/-- The regression model in Euclidean coordinates. The reference
residual r and reference coefficient β determine the affine target. -/
def model (J : Type*) [Fintype J] (X : U →L[ℝ] V) (β : U)
    (y r : ι → ℝ) (ε : ℝ) (σ : ℝ → ℝ) :
    Tube.Model (EuclideanSpace ℝ (κ ⊕ (J ⊕ J))) U J ι where
  L := fun θ => Partials.loss ε σ y (fun j => w j θ) (fun j => z j θ) (X (u θ))
  b := (∑ i, r i ^ 2) / 2
  u := u
  β := β
  w := w
  z := z
  R := fun θ => Partials.residual ε σ y (fun j => w j θ) (fun j => z j θ) (X (u θ))
  r := r


private def uL : E →L[ℝ] U :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => EuclideanSpace.proj (.inl k))

private def wL (j : J) : E →L[ℝ] ℝ := EuclideanSpace.proj (.inr (.inl j))
private def zL (j : J) : E →L[ℝ] ℝ := EuclideanSpace.proj (.inr (.inr j))

omit [Fintype κ] [Fintype J] in
theorem u_continuous : Continuous (u : E → U) := uL.continuous
omit [Fintype κ] [Fintype J] in
theorem w_continuous (j : J) : Continuous (w j : E → ℝ) := (wL (κ := κ) j).continuous
omit [Fintype κ] [Fintype J] in
theorem z_continuous (j : J) : Continuous (z j : E → ℝ) := (zL (κ := κ) j).continuous

variable (X : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) (β : EuclideanSpace ℝ κ) (y r : ι → ℝ) (ε : ℝ) (σ : ℝ → ℝ)


section Regularity
variable (J)

private theorem regular (hσ : ContDiff ℝ 2 σ) (i : ι) :
    ContDiff ℝ 2 (fun p => (model J X β y r ε σ).R p i) := by
  change ContDiff ℝ 2 (fun p : E =>
    (∑ j, w j p * (ε * σ (ε * z j p * X (u p) i))) - y i)
  have hw (j : J) : ContDiff ℝ 2 (w j : E → ℝ) := (wL (κ := κ) j).contDiff
  have hz (j : J) : ContDiff ℝ 2 (z j : E → ℝ) := (zL (κ := κ) j).contDiff
  have hx : ContDiff ℝ 2 (fun p : E => X (u p) i) :=
    ((EuclideanSpace.proj i).comp (X.comp (uL (J := J)))).contDiff
  fun_prop

/-- The loss is twice continuously differentiable on all parameter space. -/
theorem smooth (hσ : ContDiff ℝ 2 σ) : ContDiff ℝ 2 (model J X β y r ε σ).L := by
  have hr := regular J X β y r ε σ hσ
  change ContDiff ℝ 2 (fun p => (∑ i, (model J X β y r ε σ).R p i ^ 2) / 2)
  fun_prop

theorem residual_continuous (hσ : ContDiff ℝ 2 σ) : Continuous (model J X β y r ε σ).R :=
  continuous_pi fun i => (regular J X β y r ε σ hσ i).continuous

end Regularity

/-- The growth functional is bounded above by the squared parameter norm. -/
theorem unit_norm (p : E) : ∑ j, Tube.unit (model J X β y r ε σ) j p ≤ ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change (w j p ^ 2 - z j p ^ 2) / 2 ≤ ‖w j p‖ ^ 2 + ‖z j p‖ ^ 2
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  nlinarith [sq_nonneg (w j p),sq_nonneg (z j p)]

private def line (p q : E) (s : ℝ) := p + s • q

omit [Fintype κ] [Fintype J] in
private theorem line_zero (p q : E) : line p q 0 = p := by simp [line]

private theorem line_derivative (p q : E) : HasDerivAt (line p q) q 0 := by
  simpa only [one_smul,line] using! ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add p

private theorem line_gradient (hσ : ContDiff ℝ 2 σ) (p q : E) :
    HasDerivAt (fun t => (model J X β y r ε σ).L (line p q t)) ⟪gradient (model J X β y r ε σ).L p, q⟫ 0 := by
  have h := ((smooth J X β y r ε σ hσ).differentiable (by decide)
    (line p q 0)).hasGradientAt.hasFDerivAt.comp_hasDerivAt 0 (line_derivative p q)
  rw [line_zero, InnerProductSpace.toDual_apply_apply] at h
  exact h

omit [Fintype ι] in
private theorem line_blocks (p q : E) :
    (∀ j, HasDerivAt (fun t => w j (line p q t)) (w j q) 0) ∧
    (∀ j, HasDerivAt (fun t => z j (line p q t)) (z j q) 0) ∧
    (∀ i, HasDerivAt (fun t => X (u (line p q t)) i) (X (u q) i) 0) := by
  have h := line_derivative p q
  exact ⟨fun j => (wL (κ := κ) j).hasFDerivAt.comp_hasDerivAt 0 h,
    fun j => (zL (κ := κ) j).hasFDerivAt.comp_hasDerivAt 0 h,
    fun i => ((EuclideanSpace.proj i).comp (X.comp (uL (J := J)))).hasFDerivAt.comp_hasDerivAt 0 h⟩


private theorem w_gradient (hσ : ContDiff ℝ 2 σ) (he : ε ^ 2 = 1) (p : E) (j : J) :
    w j (gradient (model J X β y r ε σ).L p) = ∑ i, (model J X β y r ε σ).R p i * (ε * σ (ε * z j p * X (u p) i)) := by
  classical
  let q : E := EuclideanSpace.single (.inr (.inl j)) 1
  obtain ⟨hw,hz,hx⟩ := line_blocks X p q
  have hw' (k : J) : HasDerivAt (fun s => w k (line p q s))
      (if k = j then 1 else 0) 0 := by
    rw [show (if k = j then (1:ℝ) else 0) = w k q by
      simp [w,q]]
    exact hw k
  have hz' (k : J) : HasDerivAt (fun s => z k (line p q s)) 0 0 := by
    have h := hz k
    rw [show z k q = 0 by simp [z,q]] at h
    exact h
  have hq : u q = 0 := by
    ext k
    change q (.inl k) = 0
    simp [q]
  have hx' (i : ι) : HasDerivAt (fun s => X (u (line p q s)) i) 0 0 := by
    have h := hx i
    rw [hq,map_zero] at h
    exact h
  have h := Partials.output (w := fun s k => w k (line p q s))
    (z := fun s k => z k (line p q s)) (x := fun s i => X (u (line p q s)) i)
    (hσ.differentiable (by decide)) he y j hw' hz' hx'
  rw [line_zero] at h
  have h' := (line_gradient X β y r ε σ hσ p q).unique h
  rw [show ⟪gradient (model J X β y r ε σ).L p,q⟫ = w j (gradient (model J X β y r ε σ).L p) by
    unfold q
    rw [real_inner_comm,EuclideanSpace.inner_single_left,map_one,one_mul]
    rfl] at h'
  exact h'

private theorem z_gradient (hσ : ContDiff ℝ 2 σ) (he : ε ^ 2 = 1) (p : E) (j : J) :
    z j (gradient (model J X β y r ε σ).L p) =
      w j p * ∑ i, (model J X β y r ε σ).R p i * (deriv σ (ε * z j p * X (u p) i) * X (u p) i) := by
  classical
  let q : E := EuclideanSpace.single (.inr (.inr j)) 1
  obtain ⟨hw,hz,hx⟩ := line_blocks X p q
  have hw' (k : J) : HasDerivAt (fun s => w k (line p q s)) 0 0 := by
    have h := hw k
    rw [show w k q = 0 by simp [w,q]] at h
    exact h
  have hz' (k : J) : HasDerivAt (fun s => z k (line p q s))
      (if k = j then 1 else 0) 0 := by
    rw [show (if k = j then (1:ℝ) else 0) = z k q by
      simp [z,q]]
    exact hz k
  have hq : u q = 0 := by
    ext k
    change q (.inl k) = 0
    simp [q]
  have hx' (i : ι) : HasDerivAt (fun s => X (u (line p q s)) i) 0 0 := by
    have h := hx i
    rw [hq,map_zero] at h
    exact h
  have h := Partials.input (w := fun s k => w k (line p q s))
    (z := fun s k => z k (line p q s)) (x := fun s i => X (u (line p q s)) i)
    (hσ.differentiable (by decide)) he y j hw' hz' hx'
  rw [line_zero] at h
  have h' := (line_gradient X β y r ε σ hσ p q).unique h
  rw [show ⟪gradient (model J X β y r ε σ).L p,q⟫ = z j (gradient (model J X β y r ε σ).L p) by
    unfold q
    rw [real_inner_comm,EuclideanSpace.inner_single_left,map_one,one_mul]
    rfl] at h'
  exact h'


/-- The two scalar gradient equations and the bound on the squared
velocity of each input scale by the total squared gradient norm. -/
theorem weights (hσ : ContDiff ℝ 2 σ) (he : ε ^ 2 = 1) (p : E) (j : J) :
    Barrier.along (model J X β y r ε σ).L (w j) p
      (-(∑ i, (model J X β y r ε σ).R p i * (ε * σ (ε * z j p * X (u p) i)))) ∧
    Barrier.along (model J X β y r ε σ).L (z j) p
      (-w j p * ∑ i, (model J X β y r ε σ).R p i * (deriv σ (ε * z j p * X (u p) i) * X (u p) i)) ∧
    (-w j p * ∑ i, (model J X β y r ε σ).R p i * (deriv σ (ε * z j p * X (u p) i) * X (u p) i)) ^ 2 ≤
      ‖gradient (model J X β y r ε σ).L p‖^2 := by
  rw [← w_gradient X β y r ε σ hσ he p j,neg_mul,← z_gradient X β y r ε σ hσ he p j]
  refine ⟨?_,?_,?_⟩
  · intro θ t _ h
    have hd := (wL j).hasFDerivAt.comp_hasDerivAt t h
    rw [map_neg] at hd
    exact hd
  · intro θ t _ h
    have hd := (zL j).hasFDerivAt.comp_hasDerivAt t h
    rw [map_neg] at hd
    exact hd
  · have hv : ‖z j (gradient (model J X β y r ε σ).L p)‖ ≤ ‖gradient (model J X β y r ε σ).L p‖ :=
      PiLp.norm_apply_le (gradient (model J X β y r ε σ).L p) (.inr (.inr j))
    rw [neg_sq,← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) hv _

private def embed (v : U) : E :=
  WithLp.toLp 2 (Sum.elim (fun i => v i) (fun _ => 0))

private theorem embed_inner (p : E) (v : U) :
    ⟪p, embed v⟫ = ⟪u p,v⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply]
  simp [embed,u]

private theorem affine_gradient (hσ : ContDiff ℝ 2 σ) (he : ε ^ 2 = 1)
    (p : E) (v : U) :
    ⟪u (gradient (model J X β y r ε σ).L p),v⟫ =
      ∑ j, w j p * (∑ i, (model J X β y r ε σ).R p i *
        (z j p * deriv σ (ε * z j p * X (u p) i) * X v i)) := by
  let q : E := embed v
  obtain ⟨hw,hz,hx⟩ := line_blocks X p q
  have hw' (j : J) : HasDerivAt (fun s => w j (line p q s)) 0 0 := hw j
  have hz' (j : J) : HasDerivAt (fun s => z j (line p q s)) 0 0 := hz j
  have hx' (i : ι) : HasDerivAt (fun s => X (u (line p q s)) i) (X v i) 0 := hx i
  have h := Partials.affine_by_unit (w := fun s k => w k (line p q s))
    (z := fun s k => z k (line p q s)) (x := fun s i => X (u (line p q s)) i)
    (dx := fun i => X v i) (hσ.differentiable (by decide)) he y hw' hz' hx'
  rw [line_zero] at h
  rw [← embed_inner]
  exact (line_gradient X β y r ε σ hσ p q).unique h


/-- Bound the directional derivative in an arbitrary affine direction. -/
theorem affine_bound (hσ : ContDiff ℝ 2 σ) (he : ε ^ 2 = 1) (p : E) (v : U) :
    |∑ j, w j p * (∑ i, (model J X β y r ε σ).R p i *
        (z j p * deriv σ (ε * z j p * X (u p) i) * X v i))| ≤
      ‖gradient (model J X β y r ε σ).L p‖ * ‖v‖ := by
  rw [← affine_gradient X β y r ε σ hσ he p v,← embed_inner]
  have hn : ‖(embed v : E)‖ = ‖v‖ := by
    have h := embed_inner (embed v : E) v
    change ⟪(embed v : E), embed v⟫ = ⟪v,v⟫ at h
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (embed v : E),norm_nonneg v]
  exact (abs_real_inner_le_norm _ _).trans_eq (congrArg (_ * ·) hn)

private theorem balance_gradient (hσ : ContDiff ℝ 2 σ) (he : ε ^ 2 = 1) (p : E) :
    ⟪u p,u (gradient (model J X β y r ε σ).L p)⟫ = ∑ j, z j p * z j (gradient (model J X β y r ε σ).L p) := by
  rw [real_inner_comm,affine_gradient X β y r ε σ hσ he p (u p)]
  apply Finset.sum_congr rfl
  intro j _
  rw [z_gradient X β y r ε σ hσ he p j]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The difference ‖u‖² − ∑ⱼ zⱼ² has zero derivative on every
gradient trajectory in the Euclidean parameter space. -/
theorem balance (hσ : ContDiff ℝ 2 σ) (he : ε ^ 2 = 1) (p : E) :
    Barrier.along (model J X β y r ε σ).L (Tube.balance (model J X β y r ε σ)) p 0 := by
  intro θ t hθ hd
  subst p
  have du := uL.hasFDerivAt.comp_hasDerivAt t hd
  have dz (j : J) := (zL j).hasFDerivAt.comp_hasDerivAt t hd
  refine Partials.invariant_deriv (u := fun s => u (θ s)) (v := fun j s => z j (θ s))
    (du := fun s => uL (-gradient (model J X β y r ε σ).L (θ s)))
    (dv := fun j s => zL j (-gradient (model J X β y r ε σ).L (θ s))) du dz ?_
  simp only [map_neg,inner_neg_right,mul_neg,Finset.sum_neg_distrib]
  exact congrArg Neg.neg (balance_gradient X β y r ε σ hσ he (θ t))


end Divergence.Coordinates
