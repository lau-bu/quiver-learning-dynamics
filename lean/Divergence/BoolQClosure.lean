import Divergence.BoolQGradient

/-! A compact set containing every normalized lift of the second region T.
The first triple consists of the pivot d, the last weight β, and the
root arrow α. The second triple contains the coefficients k, g, m.
The description by closed inequalities also includes d = 0. -/
open Set Topology
noncomputable section
namespace Divergence.BoolQClosure
open Divergence.BoolQ Divergence.BoolQField Divergence.BoolQGradient

abbrev Space := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

def domain : Set Space :=
  Icc ((0,0,0),(0.33,0.19,0.55)) ((1,1,1),(1,1,1.32)) ∩
    {x | x.1.1 ≤ x.1.2.1} ∩ {x | x.1.2.2 ^ 2 + x.1.2.1 ^ 2 + x.1.1 ^ 2 = 1}

abbrev K := ↥domain

instance compact : CompactSpace K := by
  apply isCompact_iff_compactSpace.mp
  exact (isCompact_Icc.inter_right (isClosed_le (by fun_prop) (by fun_prop))).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

def d (x : K) : ℝ := x.val.1.1
def β (x : K) : ℝ := x.val.1.2.1
def α (x : K) : ℝ := x.val.1.2.2
def k (x : K) : ℝ := x.val.2.1
def g (x : K) : ℝ := x.val.2.2.1
def m (x : K) : ℝ := x.val.2.2.2

theorem cd : Continuous d := by unfold d; fun_prop
theorem cβ : Continuous β := by unfold β; fun_prop
theorem cα : Continuous α := by unfold α; fun_prop
theorem ck : Continuous k := by unfold k; fun_prop
theorem cg : Continuous g := by unfold g; fun_prop
theorem cm : Continuous m := by unfold m; fun_prop

theorem bounds (x : K) :
    0 ≤ d x ∧ d x ≤ β x ∧ 0 ≤ α x ∧ α x ^ 2 + β x ^ 2 + d x ^ 2 = 1 ∧
    0.33 ≤ k x ∧ 0.19 ≤ g x ∧ 0.55 ≤ m x := by
  have h := x.property.1.1.1
  exact ⟨h.1.1,x.property.1.2,h.1.2.2,x.property.2,h.2.1,h.2.2.1,h.2.2.2⟩

def defaultPoint : K :=
  ⟨((0,0,1),(1,1,1)),by
    refine ⟨⟨⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩,?_⟩,?_⟩ <;> norm_num⟩

theorem upper (q : Profile) {z r : ℝ} (hz : 0.70 ≤ z)
    (hr : 0 < r) (hs : r^2 = 1+z^2) :
    (q.p*z+q.x)/r ≤ 1 ∧ (q.u*z+q.y)/r ≤ 1 := by
  have hl : z ≤ r := by nlinarith
  have h1 : 1 ≤ r := by nlinarith [sq_nonneg z]
  constructor
  · apply (div_le_iff₀ hr).mpr
    nlinarith [q.c.p1.2,q.c.p2.2]
  · apply (div_le_iff₀ hr).mpr
    nlinarith [q.c.u1.2,q.c.u2.2]

theorem member (q : Profile) (hm : ∀ z ≥ 0.70, 0.55*(1+z^2) ≤ q.M z)
    {z a w δ : ℝ} (reg : tail z a w) (hd : 0 < δ) (hu : δ^2 * den z a w = 1) :
    let r := Real.sqrt (1+z^2)
    ((δ,δ*w,δ*a*r),((q.p*z+q.x)/r,(q.u*z+q.y)/r,q.M z/(1+z^2))) ∈ domain := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have hs : r^2 = 1+z^2 := Real.sq_sqrt (by positivity)
  have he : (δ*a*r)^2 + (δ*w)^2 + δ^2 = 1 := by
    rw [mul_pow,hs]
    unfold den at hu
    linarith only [hu]
  have hβ : δ ≤ δ * w := le_mul_of_one_le_right hd.le reg.2.2
  have hα : 0 ≤ δ * a * r := mul_nonneg (mul_nonneg hd.le reg.2.1) hr.le
  have hα1 : δ*a*r ≤ 1 := by nlinarith [sq_nonneg (δ*w),sq_nonneg δ]
  have hβ1 : δ*w ≤ 1 := by nlinarith [sq_nonneg (δ*a*r),sq_nonneg δ]
  have hr2 : 0 < 1+z^2 := by positivity
  obtain ⟨hk,hg,_⟩ := coefficients q.c reg.1 hr hs
    (mul_div_cancel₀ (q.p*z+q.x) hr.ne') (mul_div_cancel₀ (q.u*z+q.y) hr.ne')
  obtain ⟨hk1,hg1⟩ := upper q reg.1 hr hs
  exact ⟨⟨⟨⟨⟨hd.le,hd.le.trans hβ,hα⟩,hk,hg,(le_div_iff₀ hr2).mpr (hm z reg.1)⟩,
    ⟨⟨hβ.trans hβ1,hβ1,hα1⟩,hk1,hg1,(div_le_iff₀ hr2).mpr (q.top z reg.1)⟩⟩,hβ⟩,he⟩

def ofTail (q : Profile) (hm : ∀ z ≥ 0.70, 0.55*(1+z^2) ≤ q.M z)
    {z a w δ : ℝ} (reg : tail z a w) (hd : 0 < δ) (hu : δ^2 * den z a w = 1) : K :=
  let r := Real.sqrt (1+z^2)
  ⟨((δ,δ*w,δ*a*r),((q.p*z+q.x)/r,(q.u*z+q.y)/r,q.M z/(1+z^2))),member q hm reg hd hu⟩

end Divergence.BoolQClosure
