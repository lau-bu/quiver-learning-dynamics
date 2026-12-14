import Divergence.ReferenceField
import Divergence.ReferenceTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Orthogonal graph loss and uniform bounds from its derivatives in
the reciprocal output coefficient. -/

open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceRectangle
open ReferenceField
variable {P Y : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def normal (ε : ℝ) (Q : P → Y) (r : ℝ × P) := (ε/r.1) • Q ((ε*r.1) • r.2)
def G (ε : ℝ) (Q : P → Y) (z₀ : P) (y : Y) (r : ℝ × P) :=
  ‖r.2-z₀‖^2 / 2 + ‖normal ε Q r - y‖^2 / 2
def coefficient (Q : P → Y) (z₀ : P) (y : Y) :=
  -⟪y,fderiv ℝ (fderiv ℝ Q) 0 z₀ z₀⟫/2

variable {ε K c s : ℝ} {z z₀ : P} {y : Y} {Q : P → Y} {p : ℝ × P → P}

theorem boundary (j : Jet (G ε Q z₀ y) p (0,z₀))
    (hε : ε^2 = 1) (hQ : ContDiffAt ℝ 2 Q 0) (h0 : Q 0 = 0) (h1 : fderiv ℝ Q 0 = 0) :
    j.g = ε * coefficient Q z₀ y := by
  have d : HasDerivAt (fun t : ℝ => (t,z₀)) (1,0) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have h := j.gl.comp_hasDerivAt 0 d
  rw [j.evalg,inner_zero_right,add_zero,mul_one] at h
  simp only [Function.comp_def,G,normal,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div,zero_add] at h
  exact h.unique (ReferenceTaylor.slope Q z₀ y ε hε hQ h0 h1)

theorem segment {F : ℝ × P → ℝ}
    (hs : 0 < s) (hk : 1 ≤ K) (hz : ‖z-z₀‖ ≤ 1)
    (hp : p (0,z) = z-z₀)
    (h : ∀ t ∈ Icc 0 s, ∃ j : Jet F p (t,z), c ≤ j.g ∧ |j.g| ≤ K ∧ ‖j.B‖ ≤ K) :
    c*s + ‖z-z₀‖^2/2 ≤ F (s,z) - (F (0,z) - ‖z-z₀‖^2/2) ∧
    F (s,z) - (F (0,z) - ‖z-z₀‖^2/2) ≤ 2*K^2*(s+‖p (s,z)‖) := by
  have data (t) (ht : t ∈ Icc 0 s) :
      ∃ g B, HasDerivAt (fun t => F (t,z)) g t ∧
        HasDerivAt (fun t => p (t,z)) B t ∧ c ≤ g ∧ |g| ≤ K ∧ ‖B‖ ≤ K := by
    obtain ⟨j,h1,h2,h3⟩ := h t ht
    have d : HasDerivAt (fun t : ℝ => (t,z)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
    refine ⟨j.g,j.B,?_,?_,h1,h2,h3⟩
    · have dh := j.gl.comp_hasDerivAt t d
      rw [j.evalg,inner_zero_right,add_zero,mul_one] at dh
      exact dh
    · have dh := j.pl.comp_hasDerivAt t d
      rw [j.evalp,one_smul,map_zero,add_zero] at dh
      exact dh
  choose! g B hd using data
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (fun t => F (t,z)) g hs
    (fun t ht => (hd _ ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hd _ (Ioo_subset_Icc_self ht)).1)
  rw [sub_zero,eq_div_iff hs.ne'] at eq
  have hfg := (hd _ (Ioo_subset_Icc_self ht)).2.2
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => p (t,z)) (f' := B)
    (fun _ ht => (hd _ ht).2.1.hasDerivWithinAt)
    (fun _ ht => (hd _ (Ico_subset_Icc_self ht)).2.2.2.2) s (right_mem_Icc.mpr hs.le)
  rw [sub_zero,hp,norm_sub_rev] at hb
  have hq : ‖z-z₀‖ ≤ K*s + ‖p (s,z)‖ := (norm_le_norm_sub_add _ _).trans (by gcongr)
  constructor
  · linarith only [eq,mul_le_mul_of_nonneg_right hfg.1 hs.le]
  · have hK : K ≤ K^2 := by nlinarith
    linarith only [eq,hq,mul_le_mul_of_nonneg_right ((le_abs_self _).trans hfg.2.1) hs.le,
      mul_le_mul_of_nonneg_left hz (norm_nonneg (z-z₀)),
      mul_le_mul_of_nonneg_right hK hs.le,
      mul_le_mul_of_nonneg_right (hk.trans hK) (norm_nonneg (p (s,z))),
      mul_nonneg (sq_nonneg K) hs.le,norm_nonneg (p (s,z))]

end Divergence.ReferenceRectangle
