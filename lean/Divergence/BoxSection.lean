import Divergence.BoxGrid
import Divergence.BoolQ
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Appendix E.3 in the original coordinates (z,a,w).  Icc is empty when
its endpoints are reversed.  The inclusion proof never assumes that the
section at the right endpoint contains a point. -/
open Set Real
noncomputable section
namespace Divergence.BoxSection
open BoxGrid

/-- With x ≤ y, use rect x y inside each section and rect y x outside.
The endpoints A, B, U, V are respectively l_a, u_a, l_w, u_w. -/
def rect (x y : ℝ) : Set (ℝ × ℝ) := Icc (A x) (B x) ×ˢ Icc (U y) (V x)

theorem slice {z a w : ℝ} (hz : z ∈ Icc (0.09:ℝ) 0.70) :
    (a,w) ∈ rect z z ↔ |z| ≤ 1 ∧ |a| ≤ 1 ∧ |w| ≤ 1 ∧ BoolQ.box z a w := by
  simp only [rect,mem_prod,mem_Icc,A,B,U,V,le_min_iff,abs_le,BoolQ.box]
  obtain ⟨hl,hr⟩ := hz
  constructor
  · rintro ⟨⟨ha,hb,hc⟩,hd,he,hf⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,hb⟩,⟨by linarith,he⟩,
      hl,hr,ha,hc,hd,hf⟩
  · rintro ⟨_,⟨_,hb⟩,⟨_,he⟩,_,_,ha,hc,hd,hf⟩
    exact ⟨⟨ha,hb,hc⟩,hd,he,hf⟩

theorem rectangles {x z y : ℝ} (hz : z ∈ Icc x y) :
    rect x y ⊆ rect z z ∧ rect z z ⊆ rect y x := by
  obtain ⟨hx,hy⟩ := hz
  have inc : ∀ {r t u v : ℝ}, r ≤ u → v ≤ t → rect r t ⊆ rect u v := by
    intro r t u v h₁ h₂ p hp
    obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hp
    refine ⟨⟨le_trans ?_ ha,hb.trans ?_⟩,le_trans ?_ hc,hd.trans ?_⟩
    · unfold A; linarith
    · unfold B; gcongr
    · unfold U; linarith
    · unfold V; gcongr
  exact ⟨inc hx hy,inc hy hx⟩

/-- Original chart density with the sign of the first Gaussian denominator
absorbed into the symmetric ratio law. -/
def density (z : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / (2 * π^2 * radius z * (1 + (1 + z*z)*p.1^2 + p.2^2)^((3:ℝ)/2))

theorem decreasing {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (p : ℝ × ℝ) :
    density y p ≤ density x p := by
  unfold density radius
  have hy := hx.trans h
  apply one_div_le_one_div_of_le (by positivity)
  have hs := mul_self_le_mul_self hx h
  gcongr

/-- Bounding the density multiplied by the indicator also covers an empty
inner or outer rectangle. This is the pointwise inequality before integration. -/
theorem weighted {x z y : ℝ} (hx : 0 ≤ x) (hz : z ∈ Icc x y) (p : ℝ × ℝ) :
    (rect x y).indicator (density y) p ≤ (rect z z).indicator (density z) p ∧
    (rect z z).indicator (density z) p ≤ (rect y x).indicator (density x) p := by
  have cmp {R S : Set (ℝ × ℝ)} {t u : ℝ} (h : R ⊆ S) (ht : 0 ≤ t) (hu : t ≤ u) :
      R.indicator (density u) p ≤ S.indicator (density t) p := by
    by_cases hp : p ∈ R
    · rw [indicator_of_mem hp,indicator_of_mem (h hp)]
      exact decreasing ht hu p
    rw [indicator_of_notMem hp]
    apply indicator_nonneg
    intro q _
    unfold density radius
    positivity
  exact ⟨cmp (rectangles hz).1 (hx.trans hz.1) hz.2,cmp (rectangles hz).2 hx hz.1⟩

def edge (i : ℕ) : ℝ := 0.09 + 0.61 * i / 4096

theorem partition : edge 0 = 0.09 ∧ edge 4096 = 0.70 ∧
    ∀ i : ℕ, edge (i+1) - edge i = 0.61 / 4096 := by
  refine ⟨by norm_num [edge],by norm_num [edge],?_⟩
  intro i
  unfold edge
  push_cast
  ring

theorem paper_cell (i : ℕ) (hi : i < 4096) {z : ℝ}
    (hz : z ∈ Icc (edge i) (edge (i+1))) (p : ℝ × ℝ) :
    z ∈ Icc (0.09:ℝ) 0.70 ∧
    (rect (edge i) (edge (i+1))).indicator (density (edge (i+1))) p ≤
      (rect z z).indicator (density z) p ∧
    (rect z z).indicator (density z) p ≤
      (rect (edge (i+1)) (edge i)).indicator (density (edge i)) p := by
  have hl : 0.09 ≤ edge i := by unfold edge; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hh : (i:ℝ)+1 ≤ 4096 := by exact_mod_cast (show i+1 ≤ 4096 from hi)
  have hu : edge (i+1) ≤ 0.70 := by unfold edge; push_cast; linarith
  exact ⟨⟨hl.trans hz.1,hz.2.trans hu⟩,weighted (by linarith) hz p⟩

/-- Zero-based cell 4082 straddles the last nonempty section. Its right
section and inner rectangle are empty, but the outer rectangle must still
cover points that do not lie in the left section. -/
theorem straddling_cell :
    let x := edge 4082
    let y := edge 4083
    let z : ℝ := 0.697916
    let p : ℝ × ℝ := (0.251459,0.9999998)
    x < z ∧ z < 67/96 ∧ 67/96 < y ∧ rect y y = ∅ ∧ rect x y = ∅ ∧
      p ∈ rect z z ∧ p ∉ rect x x ∧ p ∈ rect y x := by
  intro x y z p
  have he (t : ℝ) : rect t y = ∅ := by
    have hv : V t < U y := lt_of_le_of_lt (min_le_left _ _) (by norm_num [U,y,edge])
    rw [rect,Icc_eq_empty_of_lt hv,prod_empty]
  refine ⟨by norm_num [x,z,edge],by norm_num [z],by norm_num [y,edge],he y,he x,?_⟩
  norm_num [rect,x,y,z,p,edge,A,B,U,V,le_min_iff]

end Divergence.BoxSection
