import Divergence.ChanceProduct

/-! Complete implications of Proposition 5. Slopes and Euclidean velocities
live in the Euclidean product. The angular loss is the sample average. -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Divergence.ChanceSchedules
open ChanceCoupled ChanceProduct ChanceNormal

variable {J I : Type*} [Fintype J] [Fintype I] [Nonempty I]
local notation "E" => EuclideanSpace ℝ J

def average (F : I → E → ℝ) (x : E) := (∑ i, F i x)/(Fintype.card I:ℝ)

omit [Nonempty I] in
theorem smooth_average {F : I → E → ℝ} (hf : ∀ i, ContDiff ℝ 2 (F i)) :
    ContDiff ℝ 2 (average F) := by
  unfold average
  fun_prop

omit [Fintype J] [Nonempty I] in
theorem periodic_average {F : I → E → ℝ} (hp : ∀ i, periodic (F i)) :
    periodic (average F) := by
  intro n x
  unfold average
  congr 1
  exact Finset.sum_congr rfl (fun i _ => hp i n x)

omit [Nonempty I] in
private theorem coordinate {F : E → ℝ} (hf : ContDiff ℝ 2 F) (x : E) (j : J)
    [DecidableEq J] :
    HasDerivAt (fun t : ℝ => F (x + t • EuclideanSpace.single j 1))
      (gradient F x j) 0 := by
  let v : E := EuclideanSpace.single j 1
  have hz : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h := ((hf.differentiable (by decide) _).hasGradientAt.hasFDerivAt
    |>.comp_hasDerivAt 0 hz)
  simpa only [Function.comp_def,zero_smul,add_zero,v,InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul] using! h

theorem strip_average {F : I → E → ℝ} {j : J} {c d : ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (F i)) (hc : ∀ i, strip (F i) j c d) :
    strip (average F) j c d := by
  classical
  intro x h₁ h₂
  have a := coordinate (smooth_average hf) x j
  have b := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => coordinate (hf i) x j)).div_const
    (Fintype.card I:ℝ)
  rw [a.unique b,le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := I))]
  calc
    c * (Fintype.card I:ℝ) = ∑ _i : I, c := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hc i x h₁ h₂)

/-- Appendix E.2 for the empirical mean. Each sample uses the same lower
bound on the angular derivative for the chosen coordinate. -/
theorem crossing_time {F : I → E → ℝ} (hf : ∀ i, ContDiff ℝ 2 (F i))
    {j : J} {c d : ℝ} (hc : 0 < c) (h : ∀ i, strip (F i) j c d)
    {u : ℝ → E} {x : E} (hi : u 0 = angles x) (hx : x j ≤ -d)
    (hu : ∀ t ≥ 0, HasDerivAt u (-gradient (average F) (u t)) t) :
    ∃ t ∈ Ioc 0 ((u 0 j + π/2)/c), u t j = -(π/2) ∧
      -gradient (average F) (u t) j ≤ -c :=
  crossing_bound (smooth_average hf) hc (strip_average hf h) hi hx hu

theorem both_flows {F : I → E → ℝ} (hf : ∀ i, ContDiff ℝ 2 (F i))
    (hp : ∀ i, periodic (F i)) {c d : J → ℝ} (hc : ∀ j, 0 < c j)
    (h : ∀ i j, strip (F i) j (c j) (d j)) (x : E) :
    ∃ z u : ℝ → E, z 0 = x ∧ u 0 = angles x ∧
      (∀ t ≥ 0, HasDerivAt z (-gradient (average F ∘ angles) (z t)) t) ∧
      (∀ t ≥ 0, HasDerivAt u (-gradient (average F) (u t)) t) ∧
      ∀ j, x j ≤ -d j → Tendsto (fun t => z t j) atTop atBot ∧
        ∃ T > (0:ℝ), u T j < -(π/2) ∧ ∃ t ∈ Ioo 0 T, u t j = -(π/2) := by
  have sm := smooth_average hf
  obtain ⟨⟨z,hz,dz⟩,⟨u,hu,du⟩⟩ := global sm (periodic_average hp) x
  refine ⟨z,u,hz,hu,dz,du,fun j hj => ?_⟩
  have hs := strip_average hf (fun i => h i j)
  exact ⟨euclidean sm (hc j) hs (by rw [hz]; exact hj) dz,crossing sm (hc j) hs hu hj du⟩

theorem flow_probability {F : I → E → ℝ} (hf : ∀ i, ContDiff ℝ 2 (F i))
    {c d : J → ℝ} (hc : ∀ j, 0 < c j) (h : ∀ i j, strip (F i) j (c j) (d j))
    {s : J → ℝ} (hs : ∀ j, 0 < s j) (z : (J → ℝ) → ℝ → E)
    (hz : ∀ x, z x 0 = WithLp.toLp 2 x)
    (dz : ∀ x, ∀ t ≥ 0, HasDerivAt (z x) (-gradient (average F ∘ angles) (z x t)) t) :
    1-∏ j, Φ (d j / s j) ≤ (Measure.pi (fun j => normal (s j))).real
      {x | Tendsto (fun t => ‖z x t‖) atTop atTop} := by
  apply probability s d hs z
  intro x j hj
  exact euclidean (smooth_average hf) (hc j) (strip_average hf (fun i => h i j))
    (by rw [hz]; exact hj) (dz x)

omit [Fintype I] [Nonempty I] in
theorem sgd_probability {F : I → E → ℝ} (hf : ∀ i, ContDiff ℝ 2 (F i))
    {c d : J → ℝ} (hc : ∀ j, 0 < c j) (h : ∀ i j, strip (F i) j (c j) (d j))
    {s : J → ℝ} (hs : ∀ j, 0 < s j) (z : (J → ℝ) → ℕ → E)
    (hz : ∀ x, z x 0 = WithLp.toLp 2 x)
    (n : (J → ℝ) → ℕ → ℕ) (samples : ∀ x k, Fin (n x k) → I)
    (hn : ∀ x k, 0 < n x k)
    (η : (J → ℝ) → ℕ → ℝ) (hη : ∀ x k, 0 < η x k)
    (hh : ∀ x, Tendsto (fun N => ∑ k ∈ Finset.range N, η x k) atTop atTop)
    (hu : ∀ x k j, z x (k+1) j = z x k j - η x k * meanGrad F (samples x k) (z x k) j) :
    1-∏ j, Φ (d j / s j) ≤ (Measure.pi (fun j => normal (s j))).real
      {x | Tendsto (fun t => ‖z x t‖) atTop atTop} := by
  apply probability s d hs z
  intro x j hj
  exact minibatch hf (hc j) (fun i => h i j) (n x) (samples x) (hn x)
    (η x) (hη x) (hh x) (by rw [hz]; exact hj) (fun k => hu x k j)

end Divergence.ChanceSchedules
