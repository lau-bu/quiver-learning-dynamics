import Divergence.ChanceNormal

/-! Necessity and sufficiency for the all-schedules guarantee for the four points. -/
open MeasureTheory Filter Set
noncomputable section
namespace Divergence.ChanceBatch
open Line ChanceNormal

def guaranteed (x : ℝ) : Prop :=
  ∀ (z η : ℕ → ℝ) (n : ℕ → ℕ) (s : ∀ k, Fin (n k) → Bool × Bool),
    (∀ k, 0 < n k) → z 0 = x → (∀ i, 0 < η i) →
    Tendsto (fun m => ∑ i ∈ Finset.range m, η i) atTop atTop →
    (∀ i, z (i+1) = z i - η i * deriv (batch (s i)) (z i)) →
    Tendsto (fun i => |z i|) atTop atTop

/-- One admissible minibatch, used at every step. -/
def single : Fin 1 → Bool × Bool := fun _ => (true,true)

private theorem contraction (x : ℝ) (hx : -(1/2) ≤ x) :
    let y := x - (1/4) * deriv (batch single) x
    (-(1/2) ≤ y) ∧ |y-2| ≤ |x-2| := by
  have e : batch single = loss 1 2 4 := by
    funext u
    norm_num [batch,single,pointLoss_eq,ratio]
  let α := 2*(1+2*x)/(1+x^2)^2/4
  have ha : 0 ≤ α := div_nonneg
    (div_nonneg (by linarith) (by positivity)) (by norm_num)
  have hb : α ≤ 1 := by
    unfold α
    rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x-1),sq_nonneg (x^2)]
  have he : x - (1/4) * deriv (batch single) x = x*(1-α)+2*α := by
    rw [e,(loss_hasDerivAt _ _ _ _).deriv]
    unfold α Line.slope
    ring
  dsimp
  rw [he]
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ x+1/2 by linarith) (sub_nonneg.mpr hb)]
  · rw [show x*(1-α)+2*α-2 = (1-α)*(x-2) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hb)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

theorem iff_threshold (x : ℝ) : guaranteed x ↔ x < -(1/2) := by
  constructor
  · intro h
    by_contra! hge
    let z : ℕ → ℝ := Nat.rec x (fun _ y => y - (1/4) * deriv (batch single) y)
    have hi (i : ℕ) : -(1/2) ≤ z i ∧ |z i - 2| ≤ |x-2| := by
      induction i with
      | zero => exact ⟨hge,le_rfl⟩
      | succ n ih =>
        have hc := contraction (z n) ih.1
        exact ⟨hc.1,hc.2.trans ih.2⟩
    have hsum : Tendsto (fun m => ∑ _i ∈ Finset.range m, (1/4:ℝ)) atTop atTop := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact Tendsto.atTop_mul_const (by norm_num) tendsto_natCast_atTop_atTop
    have ht := h z (fun _ => 1/4) (fun _ => 1) (fun _ => single)
      (by simp) rfl (by norm_num) hsum (fun _ => rfl)
    obtain ⟨i,hi'⟩ := (ht.eventually (eventually_gt_atTop (|x-2|+2))).exists
    apply (not_le.mpr hi')
    exact abs_le.mpr ⟨by linarith [(hi i).1,abs_nonneg (x-2)],
      by linarith [(abs_le.mp (hi i).2).2]⟩
  · intro hx z η n s hn hz hp hs hu
    have ht := (minibatch_divergence z η n s hn (hz.trans_lt hx) hp hs hu).1
    refine tendsto_atTop.mpr fun B => ?_
    filter_upwards [ht.eventually (eventually_le_atBot (-B))] with i h
    linarith [neg_le_abs (z i)]

theorem every_schedule {s : ℝ} (hs : 0 < s) :
    (normal s).real {x | guaranteed x} = Φ (-1/(2*s)) := by
  rw [show {x | guaranteed x} = Iio (-(1/2:ℝ)) from Set.ext iff_threshold,lower_tail hs]
  congr 1
  ring

end Divergence.ChanceBatch
