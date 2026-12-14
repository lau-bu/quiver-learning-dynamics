import Divergence.PairedChart
/-! The omitted variance at every finite critical graph. -/
open Matrix Filter Topology Divergence.PairedMatrix Divergence.PairedChart
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Divergence.PairedBound
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- If two principal axes share a single pivot coordinate, a critical
graph cannot contain them both. -/
theorem omitted (a : Axes I J) (ev : I → ℝ) (d : ℝ)
    (he : Function.Injective ev) (hd : d ≠ 0)
    {x : Weights J} (hc : gradient (loss a ev d) x = 0)
    {i j : I} (hij : i ≠ j) (k : J)
    (hp : ∀ l, l ≠ k → a.P l i = 0 ∧ a.P l j = 0) :
    proj (graph a x) i i = 0 ∨ proj (graph a x) j j = 0 := by
  let A := graph a x
  let Q := proj A
  have eq : A * a.P * Q = Q := by
    unfold Q proj
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc A a.P A]
    have h : a.P * A = 1 := pivot a x
    rw [h,Matrix.mul_one]
  have atcol (b c : I) (hp' : ∀ l, l ≠ k → a.P l c = 0) :
      A b k * a.P k c * Q c c = Q b c := by
    have h : (A * a.P * Q) b c = Q b c := congrArg (fun Z => Z b c) eq
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)] at h
    · rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)] at h
      · exact h
      · intro l _ hl
        rw [hp' _ hl,mul_zero]
    · intro i' _ hi'
      have hh : Q i' c = 0 := PairedChart.diagonal a ev d he hd hc hi'
      rw [hh,mul_zero]
  by_contra! bad
  have h1 := atcol i i (fun l hl => (hp l hl).1)
  have h2 := atcol j j (fun l hl => (hp l hl).2)
  have h3 := atcol i j (fun l hl => (hp l hl).2)
  have hn : A i k ≠ 0 := by
    intro h; rw [h,zero_mul,zero_mul] at h1; exact bad.1 h1.symm
  have hm : a.P k j ≠ 0 := by
    intro h; rw [h,mul_zero,zero_mul] at h2; exact bad.2 h2.symm
  exact (mul_ne_zero (mul_ne_zero hn hm) bad.2)
    (h3.trans (PairedChart.diagonal a ev d he hd hc hij))

private theorem split_pairs (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n), f i) =
    ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,add_assoc]

variable {r : ℕ}

def first (j : Fin r) : Fin (2*r) := ⟨2*j.val,by omega⟩
def second (j : Fin r) : Fin (2*r) := ⟨2*j.val+1,by omega⟩

/-- Pivot row j has support in its own pair. This allows every choice
of rotation within the pair. -/
def Paired (a : Axes (Fin (2*r)) (Fin r)) :=
  ∀ j l, l ≠ j → a.P l (first j) = 0 ∧ a.P l (second j) = 0

theorem bound (a : Axes (Fin (2*r)) (Fin r)) (ev : ℕ → ℝ)
    (hp : Paired a) (hr : 2 ≤ r) (he : StrictAntiOn ev (Set.Iio (2*r)))
    (hpos : ∀ i < 2*r, 0 ≤ ev i)
    {x : Weights (Fin r)}
    (hc : gradient (loss a (fun i => ev i.val) (2*r)) x = 0) :
    (∑ j ∈ Finset.range r, ev (2*j+1)) / (2*r : ℝ) ≤
      loss a (fun i => ev i.val) (2*r) x := by
  have hh : 0 < (2*r : ℝ) := by
    have : 0 < r := by omega
    positivity
  have inj : Function.Injective (fun i : Fin (2*r) => ev i.val) := by
    intro i j hij
    exact Fin.ext (he.injOn i.isLt j.isLt hij)
  let Q := proj (graph a x)
  let f := fun i : ℕ => if hi : i < 2*r then ev i * (1 - Q ⟨i,hi⟩ ⟨i,hi⟩) else 0
  have hf (i : Fin (2*r)) : f i = ev i.val * (1 - Q i i) := dif_pos i.isLt
  have hn (i : Fin (2*r)) : 0 ≤ f i := by
    rw [hf]
    exact mul_nonneg (hpos i i.isLt) (sub_nonneg.mpr (proj_le (graph_gram a x) i))
  unfold loss value
  apply div_le_div_of_nonneg_right _ hh.le
  have eq : (∑ i : Fin (2*r), ev i.val * (1 - Q i i)) =
      ∑ j ∈ Finset.range r, (f (2*j) + f (2*j+1)) := by
    simp only [← hf]
    rw [Fin.sum_univ_eq_sum_range,split_pairs]
  rw [eq]
  apply Finset.sum_le_sum
  intro j hj
  let k : Fin r := ⟨j, Finset.mem_range.mp hj⟩
  have hne : first k ≠ second k := by simp [first,second]
  have ho := omitted a _ _ inj hh.ne' hc hne k (hp k)
  change ev (second k).val ≤ f (first k) + f (second k)
  rcases ho with h|h
  · have ht : ev (second k).val < ev (first k).val :=
      he (first k).isLt (second k).isLt (by simp [first,second])
    apply le_add_of_le_of_nonneg _ (hn _)
    rw [hf,show Q (first k) (first k) = 0 from h]
    simpa using ht.le
  · apply le_add_of_nonneg_of_le (hn _) _
    rw [hf,show Q (second k) (second k) = 0 from h]
    simp

end Divergence.PairedBound
