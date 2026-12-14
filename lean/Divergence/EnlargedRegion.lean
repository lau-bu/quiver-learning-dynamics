import Divergence.EnlargedGeometry

/-! Definition and control of the enlarged region of Theorem 1(ii).
A closed region for each initial point fixes its conserved balance,
initial loss ceiling, and its individual positive unit margins. -/
open Set Filter Topology
noncomputable section
namespace Divergence.EnlargedRegion
open Tube EnlargedGeometry

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {J ι : Type*} [Fintype J] [Fintype ι]
    (m : Model E U J ι)

def size (x : E) := ∑ j, m.z j x ^ 2

/-- Each of the strict inequalities in the paper, with a cap measured by
chord length after scaling both directions to the radius ‖β‖. -/
def V (d δ : ℝ) : Set E := {x | 1 < balance m x ∧ balance m x < 2 ∧
  angle m.β (m.u x) < d*‖m.u x‖ ∧ size m x < d^2 ∧
  (∀ j, |m.z j x| < m.w j x) ∧ gap m x < δ/Real.sqrt (Fintype.card J)}

def shell (d : ℝ) : Set E := {x | 1 ≤ ‖m.u x‖ ∧ ‖m.u x‖ ≤ 2 ∧
  angle m.β (m.u x) ≤ d*‖m.u x‖ ∧ size m x ≤ d^2 ∧ ∀ j, 0 ≤ m.w j x}

def target (d : ℝ) (_x : E) := shell m d ∩ {y | ‖m.R y - m.r‖ ≤ d}

def shifted (x : E) (j : J) (y : E) := unit m j y - unit m j x + 1/2

def S (d : ℝ) (x : E) := Barrier.region (target m d x) m.L (balance m)
  (shifted m x) (balance m x) (m.L x) 0

structure Estimates (d c K : ℝ) (growth : J → E → ℝ) : Prop where
  loss : ContDiff ℝ 2 m.L
  cu : Continuous m.u
  cw : ∀ j, Continuous (m.w j)
  cz : ∀ j, Continuous (m.z j)
  cr : Continuous m.R
  width : 0 < d ∧ d ≤ 1/2 ∧ d ≤ ‖m.β‖/2
  lower : 0 < c
  upper : 0 < K
  constant : ∀ x, Barrier.along m.L (balance m) x 0
  derivative : ∀ x j, Barrier.along m.L (unit m j) x (growth j x)
  positive : ∀ x ∈ shell m d, ‖m.R x - m.r‖ ≤ d → ∀ j, c*(m.w j x * m.z j x^2) ≤ growth j x
  norm : ∀ x, ∑ j, unit m j x ≤ ‖x‖^2
  bounds : ∀ x ∈ shell m d, gap m x ≤ 1 →
    c*error m x ≤ gap m x ∧ ‖m.R x - m.r‖^2 / 2 ≤ gap m x ∧
    ‖total m x • m.u x - m.β‖^2 ≤ K * gap m x ∧
    (‖m.β‖/4 ≤ total m x → gap m x ^ 2 ≤ K * (error m x + ‖gradient m.L x‖^2))

structure Cut (d c K δ : ℝ) : Prop where
  pos : 0 < δ
  one : δ ≤ 1
  res : δ ≤ d^2/2
  cap : K*δ ≤ (d/4)^2
  small : δ ≤ c*d^3

variable {m} {d c K δ : ℝ} {g : J → E → ℝ}

theorem cutoff (hd : 0 < d) (hc : 0 < c) (hK : 0 < K) : ∃ δ, Cut d c K δ := by
  let δ := min 1 (min (d^2/2) (min ((d/4)^2/K) (c*d^3)))
  have h : δ ≤ 1 ∧ δ ≤ d^2/2 ∧ δ ≤ (d/4)^2/K ∧ δ ≤ c*d^3 := by
    rw [← le_min_iff,← le_min_iff,← le_min_iff]
  exact ⟨δ,by unfold δ; positivity,h.1,h.2.1,(le_div_iff₀' hK).mp h.2.2.1,h.2.2.2⟩

theorem opened (e : Estimates m d c K g) (δ : ℝ) : IsOpen (V m d δ) := by
  have hu := e.cu
  have hz := e.cz
  have cb : Continuous (balance m) := by unfold balance; fun_prop
  have cs : Continuous (size m) := by unfold size; fun_prop
  have ca : Continuous (fun x => angle m.β (m.u x)) := by unfold angle; fun_prop
  have co : IsOpen {x | ∀ j, |m.z j x| < m.w j x} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (hz j).abs (e.cw j)
  exact (isOpen_lt continuous_const cb).inter ((isOpen_lt cb continuous_const).inter
    ((isOpen_lt ca (continuous_const.mul hu.norm)).inter ((isOpen_lt cs continuous_const).inter
      (co.inter (isOpen_lt (e.loss.continuous.sub continuous_const) continuous_const)))))

theorem cls (e : Estimates m d c K g) (x : E) : IsClosed (target m d x) := by
  have hu := e.cu
  have hz := e.cz
  have cs : Continuous (size m) := by unfold size; fun_prop
  have ca : Continuous (fun x => angle m.β (m.u x)) := by unfold angle; fun_prop
  have co : IsClosed {x | ∀ j, 0 ≤ m.w j x} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (e.cw j)
  exact ((isClosed_le continuous_const hu.norm).inter ((isClosed_le hu.norm continuous_const).inter
    ((isClosed_le ca (continuous_const.mul hu.norm)).inter
      ((isClosed_le cs continuous_const).inter co)))).inter
    (isClosed_le (e.cr.sub continuous_const).norm continuous_const)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E] [Fintype ι] in
theorem mem_shell (hd : d ≤ 1/2) (hd0 : 0 < d) {x : E} (hx : x ∈ V m d δ) :
    x ∈ shell m d ∧ 1 < ‖m.u x‖ ∧ ‖m.u x‖ < 2 := by
  obtain ⟨h1,h2,ha,hs,hw,_⟩ := hx
  change 1 < ‖m.u x‖^2 - size m x at h1
  change ‖m.u x‖^2 - size m x < 2 at h2
  have hpos : 0 ≤ size m x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlo : 1 < ‖m.u x‖ := by nlinarith [norm_nonneg (m.u x)]
  have hhi : ‖m.u x‖ < 2 := by nlinarith [norm_nonneg (m.u x)]
  exact ⟨⟨hlo.le,hhi.le,ha.le,hs.le,fun j => (abs_nonneg _).trans (hw j).le⟩,hlo,hhi⟩

variable [Nonempty J]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype ι] in
theorem small_gap (h : Cut d c K δ) {x : E}
    (hg : gap m x < δ/Real.sqrt (Fintype.card J)) : gap m x < δ := by
  have hn : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have hs : 1 ≤ Real.sqrt (Fintype.card J) := by simpa using Real.sqrt_le_sqrt hn
  exact hg.trans_le (div_le_self h.pos.le hs)

theorem control (e : Estimates m d c K g) (h : Cut d c K δ) {x : E}
    (hx : x ∈ shell m d) (hw : ∀ j, |m.z j x| ≤ m.w j x)
    (hg : gap m x < δ/Real.sqrt (Fintype.card J)) :
    size m x < d^2 ∧ ‖m.R x - m.r‖ < d ∧
    ‖m.β‖/4 ≤ total m x ∧ angle m.β (m.u x) < d*‖m.u x‖ := by
  have hδ := small_gap h hg
  obtain ⟨hq,hr,ht,_⟩ := e.bounds x hx (hδ.le.trans h.one)
  refine ⟨cubes _ _ e.width.1 hw ?_,?_,recover e.width.2.2 hx.1 hx.2.1 hx.2.2.1 ?_⟩
  · apply lt_of_mul_lt_mul_left _ e.lower.le
    rw [← mul_div_assoc]
    exact hq.trans_lt (hg.trans_le (div_le_div_of_nonneg_right h.small (Real.sqrt_nonneg _)))
  · nlinarith [h.res,e.width.1]
  · have h1 := (ht.trans_lt (mul_lt_mul_of_pos_left hδ e.upper)).trans_le h.cap
    nlinarith [e.width.1]

end Divergence.EnlargedRegion
