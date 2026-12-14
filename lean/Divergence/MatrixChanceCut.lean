import Divergence.MatrixChanceScale
import Divergence.MatrixChanceCycle

open Set Filter Topology Divergence.PairedMatrix Divergence.PairedChart Divergence.MatrixChanceCycle
open scoped Matrix Matrix.Norms.L2Operator ContDiff RealInnerProductSpace
noncomputable section
namespace Divergence.MatrixChanceCut
variable {r : ℕ}
set_option maxHeartbeats 1200000

/-- Coordinates are ordered by the two-dimensional eigenspaces of the
pairing, on both the pivot and complementary side. -/
def Supported (a : Axes (Fin (2*r)) (Fin r)) :=
  ∀ (i : Fin (2*r)) (j : Fin r), i.val / 2 ≠ j.val → a.P j i = 0 ∧ a.N j i = 0

def h (k : Fin r) (i : Fin (2*r)) : ℝ := if i.val < 2*k.val then 1 else 0

def V (X : Weights (Fin r)) (k : Fin r) : Weights (Fin r) :=
  WithLp.toLp 2 fun ij => (flag ij.1 k - flag ij.2 k) * X ij

theorem vcut (X : Weights (Fin r)) (k : Fin r) :
    ⟪X,V X k⟫ = cut X k := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [V,RCLike.inner_apply,conj_trivial]
  ring

theorem change (X : ℝ → Weights (Fin r)) (k : Fin r)
    (t : ℝ) (w : Weights (Fin r)) (hw : HasDerivAt X w t) :
    HasDerivAt (fun u => cut (X u) k) (2 * ⟪w,V (X t) k⟫) t := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have hh := (EuclideanSpace.proj (i,j) : Weights (Fin r) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hw
  have hh' : HasDerivAt (fun u => X u (i,j)) (w (i,j)) t := hh
  convert! (hh'.fun_pow 2).const_mul (flag i k - flag j k) using 1
  simp [V,RCLike.inner_apply]
  ring

theorem commute (a : Axes (Fin (2*r)) (Fin r)) (ha : Supported a) (k : Fin r) :
    Matrix.diagonal (h k) * a.Pᵀ = a.Pᵀ * Matrix.diagonal (fun i => flag i k) ∧
    Matrix.diagonal (h k) * a.Nᵀ = a.Nᵀ * Matrix.diagonal (fun i => flag i k) := by
  constructor <;> ext i j <;>
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.transpose_apply] <;>
    by_cases hij : i.val / 2 = j.val
  · simp [flag,h,show (i.val < k.val*2) ↔ j < k by omega,mul_comm]
  · simp [(ha i j hij).1]
  · simp [flag,h,show (i.val < k.val*2) ↔ j < k by omega,mul_comm]
  · simp [(ha i j hij).2]

theorem variation (a : Axes (Fin (2*r)) (Fin r)) (ha : Supported a) (k : Fin r)
    (X : Weights (Fin r)) :
    a.Nᵀ * unpack (V X k) =
       Matrix.diagonal (h k) * graph a X - graph a X * Matrix.diagonal (fun i => flag i k) := by
  obtain ⟨p,n⟩ := commute a ha k
  let D := Matrix.diagonal (fun i => flag i k)
  have u : unpack (V X k) = D * unpack X - unpack X * D := by
    ext i j
    unfold D
    rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    change (flag i k - flag j k) * X (i,j) = flag i k * X (i,j) - X (i,j) * flag j k
    ring
  rw [u,graph,Matrix.mul_add,Matrix.add_mul,p,
    ← Matrix.mul_assoc (Matrix.diagonal (h k)) a.Nᵀ,n,add_sub_add_left_eq_sub,
    Matrix.mul_sub]
  simp only [D,Matrix.mul_assoc]

theorem critical (a : Axes (Fin (2*r)) (Fin r)) (ha : Supported a)
    (k : Fin r) (ev : Fin (2*r) → ℝ) (he : Function.Injective ev) (d : ℝ) (hd : d ≠ 0)
    (X : Weights (Fin r)) (hc : gradient (loss a ev d) X = 0) : cut X k = 0 := by
  let H := Matrix.diagonal (h k)
  let D := Matrix.diagonal (fun i => flag i k)
  let A := graph a X
  let Q := proj A
  have qh : Q * H = H * Q := by
    ext i j
    unfold H
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases ij : i = j
    · subst j; ring
    · have hz : Q i j = 0 := diagonal a ev d he hd hc ij
      simp [hz]
  have ph : a.P * H = D * a.P := by
    simpa [H,D] using congrArg Matrix.transpose (commute a ha k).1
  have ap : A * a.P * Q = Q := by
    unfold Q proj
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc A a.P A,
      show a.P * A = 1 from pivot a X,Matrix.mul_one]
  have qa : Q * A = A := proj_frame (graph_gram a X)
  have ah : H * A = A * D := by
    calc
      H * A = Q * H * A := by rw [qh,Matrix.mul_assoc,qa]
      _ = A * (a.P * H) * A := by
        rw [← ap, Matrix.mul_assoc (A * a.P),qh]
        simp only [Matrix.mul_assoc,qa]
      _ = A * D := by
        rw [ph,Matrix.mul_assoc,Matrix.mul_assoc D a.P,show a.P * A = 1 from pivot a X,Matrix.mul_one]
  have eq := variation a ha k X
  change _ = H * A - A * D at eq
  rw [ah,sub_self] at eq
  have u := congrArg (fun Y => a.N * Y) eq
  simp only [← Matrix.mul_assoc,a.nn,Matrix.one_mul,Matrix.mul_zero] at u
  have hv : V X k = 0 := congrArg pack u |>.trans (map_zero _)
  rw [← vcut,hv,inner_zero_right]


/-- The signed difference of cross-block squared norms is nondecreasing
along the Euclidean gradient flow in a paired graph chart. -/
theorem growth (a : Axes (Fin (2*r)) (Fin r)) (ha : Supported a)
    (k : Fin r) (ev : Fin (2*r) → ℝ) (he : StrictAnti ev) (d : ℝ) (hd : 0 < d)
    (X : ℝ → Weights (Fin r)) (T : ℝ) (hT : 0 ≤ T)
    (df : ∀ t ∈ Icc 0 T, HasDerivAt X (-gradient (loss a ev d) (X t)) t) :
    cut (X 0) k ≤ cut (X T) k := by
  rcases hT.eq_or_lt with e|lt
  · rw [e]
  have dc := fun t ht => change X k t _ (df t ht)
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (fun u => cut (X u) k)
    (fun u => 2 * ⟪-gradient (loss a ev d) (X u), V (X u) k⟫) lt
    (fun u hu => (dc u hu).continuousAt.continuousWithinAt)
    (fun u hu => dc u (Ioo_subset_Icc_self hu))
  have ord (i j) : 0 ≤ (ev i - ev j)*(h k i - h k j) := by
    unfold h
    split_ifs with hi hj hj
    · simp
    · simpa using sub_nonneg.mpr (he (show i < j by omega)).le
    · simpa using (he (show j < i by omega)).le
    · simp
  have hn := MatrixChanceScale.inner_nonpos a (X t) _ _ _ d hd _ ord (variation a ha k _)
  rw [sub_zero,eq_div_iff lt.ne',inner_neg_left] at eq
  exact sub_nonneg.mp (eq ▸ mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hn)) lt.le :
    0 ≤ cut (X T) k - cut (X 0) k)

/-- Proposition 15, pointwise test. The conclusion applies to every
finite solution segment by the uniqueness clause of Theorem 1(i). -/
theorem divergence (a : Axes (Fin (2*r)) (Fin r)) (ha : Supported a)
    (ev : Fin (2*r) → ℝ) (he : StrictAnti ev) (hp : ∀ i, 0 ≤ ev i)
    (d : ℝ) (hd : 0 < d) (x : Weights (Fin r)) (pos : ∃ k, 0 < cut x k) :
    ∃ X : ℝ → Weights (Fin r), X 0 = x ∧
      (∀ t ≥ 0, HasDerivAt X (-gradient (loss a ev d) (X t)) t) ∧
      Tendsto (fun t => ‖X t‖) atTop atTop := by
  obtain ⟨k,hk⟩ := pos
  let S := {y | cut x k ≤ cut y k}
  have cl : IsClosed S := isClosed_le continuous_const
    (continuousOn_univ.mp (regular k).continuousOn)
  have inv : Flow.ForwardInvariant S (fun y => -gradient (loss a ev d) y) :=
    fun X T ht hx df => le_trans hx (growth a ha k ev he d hd X T ht df)
  obtain ⟨b,hb⟩ := loss_bounded a ev d hp hd
  have bd : ∃ b, ∀ y ∈ S, b ≤ loss a ev d y := ⟨b,fun y _ => hb (mem_range_self y)⟩
  have nz (y) (hy : y ∈ S) (hc : gradient (loss a ev d) y = 0) : False :=
    (hk.trans_le hy).ne (critical a ha k ev he.injective d hd.ne' y hc).symm
  obtain ⟨X,h0,df,_,t,_⟩ := Flow.global_divergence (loss_smooth a ev d) cl inv bd nz
    (show x ∈ S from le_refl (cut x k))
  exact ⟨X,h0,df,t⟩


/-- With zero-based matrix entries, the split at k leaves k rows in the
first block. This is precisely S_k of Proposition 15. -/
def imbalance (X : Weights (Fin r)) (k : Fin r) :=
  ∑ i, ∑ j, if i < k ∧ k ≤ j then X (i,j)^2 - X (j,i)^2 else 0

theorem imbalance_eq (X : Weights (Fin r)) (k : Fin r) :
    imbalance X k = cut X k := by
  let f := fun i j => if i < k ∧ k ≤ j then X (i,j)^2 else 0
  let g := fun i j => if i < k ∧ k ≤ j then X (j,i)^2 else 0
  have eq : imbalance X k = (∑ i, ∑ j, f i j) - ∑ i, ∑ j, g i j := by
    unfold imbalance
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold f g
    split <;> simp
  rw [eq,Finset.sum_comm (f:=g)]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold f g flag
  split_ifs <;> first | omega | ring

open MeasureTheory

/-- The cyclic ordering argument applies directly to the matrix test
as written in the paper. The cut at zero vanishes identically. -/
theorem probability [NeZero r] [MeasurableSpace (Weights (Fin r))]
    [BorelSpace (Weights (Fin r))]
    {ν : Measure (Weights (Fin r))} [ν.IsAddHaarMeasure]
    (hr : 2 ≤ r) (μ : Measure (Weights (Fin r))) [IsProbabilityMeasure μ]
    (h : μ ≪ ν) (hinv : ∀ S, MeasurableSet S → μ (shift ⁻¹' S) = μ S) :
    μ.real {X | ∃ k : Fin r, 0 < k ∧ 0 < imbalance X k} = 1 - 1 / (r:ℝ) := by
  rw [← MatrixChanceCycle.probability hr μ h hinv]
  congr 1
  ext X
  simp only [mem_ofPred_eq,imbalance_eq]
  constructor
  · rintro ⟨k,_,hk⟩
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    refine ⟨k,?_,hk⟩
    by_contra bad
    have eq : k = 0 := le_antisymm (not_lt.mp bad) (Fin.zero_le _)
    simp [eq,zero] at hk

theorem numeric : 1 - 1 / (64:ℝ) = 0.984375 := by norm_num

end Divergence.MatrixChanceCut
