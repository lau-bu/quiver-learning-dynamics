import Divergence.ReferenceControl

/-! Pointwise derivation of the estimates used in ReferenceDynamics.Chart.
Here s = 1/w, g = G_s, p = G_z, H = G_zz A p, and R is the remainder
after removing the leading term −w²H from the velocity of p. -/

open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceEstimates
open ReferenceControl Barrier

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]

private theorem norm_control {c C s g : ℝ} {p H R z : P}
    (hc : 0 < c) (_hC : 0 < C) (hs : 0 < s) (hg : c ≤ g)
    (hz : ‖z‖ ≤ C) (coerc : 2*c*‖p‖^2 ≤ ⟪p,H⟫)
    (rem : ‖R‖ ≤ C*s^3+C*s^2*‖p‖) (small : C*s^4*(1+‖p‖) ≤ c) :
    let r := -g*s^4+s^3*⟪z,p⟫
    r ≤ -c*s^4 + C*s^4*(‖p‖/s) ∧
    r*‖p‖^2 + s * ⟪p,(-s⁻¹^2) • H + R⟫ ≤ (-c*(‖p‖/s)+C*s^4)*‖p‖ := by
  dsimp only
  have hp := norm_nonneg p
  have hb := (real_inner_le_norm z p).trans (mul_le_mul_of_nonneg_right hz hp)
  have hr : -g*s^4+s^3*⟪z,p⟫ ≤ -c*s^4 + C*s^3*‖p‖ := by
    linarith only [mul_le_mul_of_nonneg_right hg (pow_pos hs 4).le,
      mul_le_mul_of_nonneg_left hb (pow_pos hs 3).le]
  refine ⟨hr.trans_eq (by field_simp),?_⟩
  have hu := (real_inner_le_norm p R).trans (mul_le_mul_of_nonneg_left rem hp)
  rw [inner_add_right,real_inner_smul_right]
  apply le_of_mul_le_mul_left _ hs
  have eq : s * (s * (-s⁻¹ ^ 2 * ⟪p,H⟫)) = -⟪p,H⟫ := by field_simp
  have e : s * (‖p‖/s) = ‖p‖ := mul_div_cancel₀ _ hs.ne'
  linarith only [eq,coerc,mul_le_mul_of_nonneg_left hu (pow_pos hs 2).le,
    mul_le_mul_of_nonneg_right hr (show 0 ≤ s*‖p‖^2 by positivity),
    mul_le_mul_of_nonneg_right small (sq_nonneg ‖p‖),
    congrArg (fun u => c * u * ‖p‖) e,
    show 0 ≤ c*s^5*‖p‖^2 by positivity]

/-- The observable D can be squared distance in parameter space.
Its velocity is bounded above by a constant times ‖p‖/s on a bounded
parameter chart. No lower bound on ‖p‖ is needed. -/
theorem local_estimate {L w D : E → ℝ} {p : E → P} {x : E}
    {H R z : P} {c C s g d : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hw : 0 < w x) (hs : s = (w x)⁻¹) (hg : c ≤ g)
    (hz : ‖z‖ ≤ C) (coerc : 2*c*‖p x‖^2 ≤ ⟪p x,H⟫)
    (rem : ‖R‖ ≤ C*s^3+C*s^2*‖p x‖) (small : C*s^4*(1+‖p x‖) ≤ c)
    (wd : along L w x (s^2*g-s*⟪z,p x⟫)) (dd : along L D x d)
    (pd : velocity L p x ((-s⁻¹^2) • H + R)) (bd : d ≤ C*(‖p x‖/s)) :
    Local L D (fun y => (w y)⁻¹) p c C x := by
  subst s
  refine ⟨d, -g*((w x)⁻¹)^4+((w x)⁻¹)^3*⟪z,p x⟫,_,dd,?_,pd,bd,
    norm_control hc hC (inv_pos.mpr hw) hg hz coerc rem small⟩
  intro θ t ht hθ
  have h := (wd θ t ht hθ).inv (by simpa only [ht] using hw.ne')
  rw [ht] at h
  convert h using 1 <;> try rfl
  try field_simp
  ring

/-- Uniform positivity of A controls the square of ‖p‖/s by
the energy dissipation. This bounds the error in cubic growth. -/
theorem cubic_estimate {L w : E → ℝ} {x : E} {z p : P} {s g C K : ℝ}
    (hw : 0 < w x) (hs : s = (w x)⁻¹) (wd : along L w x (s^2*g-s*⟪z,p⟫))
    (hz : ‖z‖ ≤ C) (coerc : (‖p‖/s)^2 ≤ K * ‖gradient L x‖^2) :
    ∃ b, along L (fun y => w y ^ 3) x b ∧
      (b - 3*g)^2 ≤ (9*C^2*K) * ‖gradient L x‖^2 := by
  refine ⟨3*g-3*⟪z,p⟫/s,?_,?_⟩
  · subst s
    intro θ t ht hθ
    have h := (wd θ t ht hθ).pow 3
    rw [ht] at h
    convert h using 1 <;> try rfl
    norm_num
    field_simp
  · have hh := (abs_real_inner_le_norm z p).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg p))
    have hq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hq
    have e : (3*g-3*⟪z,p⟫/s - 3*g)^2 = 9*(⟪z,p⟫^2/s^2) := by ring
    rw [e]
    rw [div_pow] at coerc
    linarith only [div_le_div_of_nonneg_right hq (sq_nonneg s),
      mul_le_mul_of_nonneg_left coerc (sq_nonneg C),
      show (C*‖p‖)^2/s^2 = C^2*(‖p‖^2/s^2) by ring]

theorem gap_estimate {L m C K s e n : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hn : 0 ≤ n) (he : 0 ≤ e) (hk : 0 ≤ K)
    (hm : m ≤ L) (h : L-m ≤ C*(s+n)) (coerc : (n/s)^2 ≤ K*e) :
    (L-m)^2 ≤ 2*C^2*(1+K)*(s^2+e) := by
  have h1 := pow_le_pow_left₀ hn
    (le_div_iff₀ hs |>.mpr (mul_le_of_le_one_right hn hs1)) 2
  have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hm) h 2
  linarith only [h2,mul_le_mul_of_nonneg_left (h1.trans coerc) (sq_nonneg C),
    show 0 ≤ C^2*(s-n)^2 by positivity,show 0 ≤ C^2*K*s^2 by positivity,
    show 0 ≤ C^2*e by positivity]

end Divergence.ReferenceEstimates
