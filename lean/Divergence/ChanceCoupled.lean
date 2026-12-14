import Divergence.ChanceNormal
import Divergence.PeriodicFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Proposition 5. A uniform angular derivative on a strip for one coordinate
forces divergence under the ordinary Euclidean gradient equation in the
slope variables. Angular flow passes through the missing line. -/
open Real Set Filter Topology
noncomputable section
namespace Divergence.ChanceCoupled

variable {J : Type*} [Fintype J]
local notation "E" => EuclideanSpace ℝ J

def angles (x : E) : E := WithLp.toLp 2 (fun j => arctan (x j))

def strip (F : E → ℝ) (j : J) (c d : ℝ) : Prop :=
  ∀ u : E, -(π/2) < u j → u j ≤ -arctan d → c ≤ gradient F u j

def periodic (F : E → ℝ) : Prop :=
  ∀ (n : J → ℤ) (u : E), F (u + WithLp.toLp 2 (fun i => n i • π)) = F u

theorem smooth : ContDiff ℝ 2 (angles (J := J)) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  exact contDiff_arctan.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem component {F : E → ℝ} (hf : ContDiff ℝ 2 F) (x : E) (j : J) :
    gradient (F ∘ angles) x j = gradient F (angles x) j / (1+(x j)^2) := by
  classical
  let v : E := EuclideanSpace.single j 1
  let z := fun t : ℝ => x + t • v
  have hx : z 0 = x := by simp [z]
  have hz : HasDerivAt z v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hh : HasDerivAt (angles ∘ z) ((1/(1+(x j)^2)) • v) 0 := by
    have h (i : J) : HasDerivAt (fun t => z t i) (v i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hz
    have dh : HasDerivAt (fun t i => arctan (z t i)) ((1/(1+(x j)^2)) • v.ofLp) 0 := by
      refine hasDerivAt_pi.mpr fun i => ?_
      have e := (hasDerivAt_arctan (z 0 i)).comp 0 (h i)
      rw [hx] at e
      convert! e using 1
      by_cases hi : i = j <;> simp [hi,v,EuclideanSpace.single,PiLp.single_apply]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0 dh
  have e := (((hf.comp smooth).differentiable (by decide) _).hasGradientAt.hasFDerivAt
      |>.comp_hasDerivAt 0 hz).unique
    (((hf.differentiable (by decide)) _).hasGradientAt.hasFDerivAt.comp_hasDerivAt 0 hh)
  simp only [hx,InnerProductSpace.toDual_apply_apply,inner_smul_right,
    v,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul] at e
  rw [e]
  ring

theorem bound {F : E → ℝ} {j : J} {c d : ℝ} (hf : ContDiff ℝ 2 F)
    (hp : strip F j c d) {x : E} (hx : x j ≤ -d) :
    c/(1+(x j)^2) ≤ gradient (F ∘ angles) x j := by
  rw [component hf]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply hp _ (neg_pi_div_two_lt_arctan _)
  rw [← arctan_neg]
  exact arctan_strictMono.monotone hx

private theorem lower {F : E → ℝ} (hf : ContDiff ℝ 2 F) (hp : periodic F) :
    BddBelow (range F) := by
  let box : Set (J → ℝ) := Icc 0 (fun _ => π)
  have hk : IsCompact (WithLp.toLp 2 '' box) := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨b,hb⟩ := hk.bddBelow_image hf.continuous.continuousOn
  refine ⟨b,?_⟩
  rintro _ ⟨u,rfl⟩
  choose n hn using fun i => (existsUnique_sub_zsmul_mem_Ico pi_pos (u i) 0).exists
  let y := WithLp.toLp 2 (fun i => u i - n i • π)
  have h : y + WithLp.toLp 2 (fun i => n i • π) = u := by
    ext i
    exact sub_add_cancel _ _
  refine hb ⟨y,⟨_,?_,rfl⟩,?_⟩
  · exact ⟨fun i => (hn i).1,fun i => by simpa using (hn i).2.le⟩
  · exact (hp n y).symm.trans (congrArg F h)

/-- Both flows are defined for all positive time. -/
theorem global {F : E → ℝ} (hf : ContDiff ℝ 2 F) (hp : periodic F) (x : E) :
    (∃ z : ℝ → E, z 0 = x ∧ ∀ t ≥ 0, HasDerivAt z (-gradient (F ∘ angles) (z t)) t) ∧
    (∃ u : ℝ → E, u 0 = angles x ∧ ∀ t ≥ 0, HasDerivAt u (-gradient F (u t)) t) := by
  have hb := lower hf hp
  have hl : BddBelow (range (F ∘ angles)) := hb.mono (range_comp_subset_range _ _)
  obtain ⟨z,hz,sz,_⟩ := PeriodicFlow.gradient_global (hf.comp smooth) hl x
  obtain ⟨u,hu,su,_⟩ := PeriodicFlow.gradient_global hf hb (angles x)
  exact ⟨⟨z,hz,sz⟩,⟨u,hu,su⟩⟩

private theorem scalar (z g : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hs : ∀ t ≥ 0, HasDerivAt z (-g t) t)
    (hg : ∀ t ≥ 0, z t ≤ z 0 → c/(1+(z t)^2) ≤ g t) :
    Tendsto z atTop atBot := by
  have drop (s t : ℝ) (hs₀ : 0 ≤ s) (hst : s ≤ t) (h : z s ≤ z 0) : z t ≤ z s := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f := z) (f' := fun q => -g q) (a := s) (b := t) (B := fun _ => z s) (B' := fun _ => 0)
      (fun q hq => (hs q (hs₀.trans hq.1)).continuousAt.continuousWithinAt)
      (fun q hq => (hs q (hs₀.trans hq.1)).hasDerivWithinAt)
      le_rfl (fun q => hasDerivAt_const q (z s)) ?_ ⟨hst,le_rfl⟩
    intro q hq he
    exact neg_lt_zero.mpr (lt_of_lt_of_le (by positivity) (hg q (hs₀.trans hq.1) (he.le.trans h)))
  have hu (t : ℝ) (ht : 0 ≤ t) := drop 0 t le_rfl ht le_rfl
  refine tendsto_atBot.mpr fun B => ?_
  suffices ∃ t ≥ 0, z t ≤ B by
    obtain ⟨t,ht,hb⟩ := this
    exact (eventually_ge_atTop t).mono fun q hq => (drop t q ht hq (hu t ht)).trans hb
  by_contra! hB
  let D := fun x : ℝ => c/(1+x^2)
  have cont : Continuous D := by unfold D; fun_prop (disch := intro x; positivity)
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (hB 0 le_rfl).le) cont.continuousOn
  have pos : 0 < D m := by unfold D; positivity
  let t := (z 0-B)/D m
  have ht : 0 < t := div_pos (sub_pos.mpr (hB 0 le_rfl)) pos
  obtain ⟨q,hq,e⟩ := exists_hasDerivAt_eq_slope z (fun q => -g q) ht
    (fun r hr => (hs r hr.1).continuousAt.continuousWithinAt) (fun r hr => hs r hr.1.le)
  rw [sub_zero,eq_div_iff ht.ne'] at e
  have le : D m ≤ g q := (hmin (show z q ∈ Icc B (z 0) from
    ⟨(hB q hq.1.le).le,hu _ hq.1.le⟩)).trans (hg q hq.1.le (hu _ hq.1.le))
  have e' : t*D m = z 0-B := div_mul_cancel₀ _ pos.ne'
  nlinarith only [e,e',hB t ht.le,mul_le_mul_of_nonneg_left le ht.le]

theorem euclidean {F : E → ℝ} {j : J} {c d : ℝ} (hf : ContDiff ℝ 2 F)
    (hc : 0 < c) (hp : strip F j c d) {z : ℝ → E} (hz : z 0 j ≤ -d)
    (h : ∀ t ≥ 0, HasDerivAt z (-gradient (F ∘ angles) (z t)) t) :
    Tendsto (fun t => z t j) atTop atBot := by
  refine scalar _ (fun t => gradient (F ∘ angles) (z t) j) c hc ?_
    (fun t _ h => bound hf hp (h.trans hz))
  exact fun t ht => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t (h _ ht)

private theorem closed_strip {F : E → ℝ} {j : J} {c d : ℝ} (hf : ContDiff ℝ 2 F)
    (hp : strip F j c d) (u : E) (hl : -(π/2) ≤ u j) (hu : u j ≤ -arctan d) :
    c ≤ gradient F u j := by
  rcases hl.eq_or_lt with he|h
  · let y := fun t : ℝ => u + t • (WithLp.toLp 2 (fun _ : J => (1 : ℝ)) : E)
    have hc : Continuous (gradient F) :=
      ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (show 1 + 1 ≤ (2 : WithTop ℕ∞) by decide))).continuous
    have hcont : Continuous (fun t => gradient F (y t) j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hc.comp (show Continuous y by
        unfold y; fun_prop))
    have lim : Tendsto (fun t => gradient F (y t) j) (𝓝[>] (0:ℝ)) (𝓝 (gradient F u j)) := by
      simpa only [show y 0 = u by simp [y]] using
        (hcont.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    apply ge_of_tendsto lim
    have pos : 0 < π/2-arctan d := sub_pos.mpr (arctan_lt_pi_div_two _)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pos)] with t ht ht'
    have yj : y t j = u j + t := by simp [y]
    change 0 < t at ht
    change t < _ at ht'
    exact hp _ (by rw [yj]; linarith) (by rw [yj]; linarith)
  exact hp u h hu

/-- Appendix E.2. The angular distance to the missing line divided by the
speed bound gives a deadline. The velocity there is still at most −c. -/
theorem crossing_bound {F : E → ℝ} {j : J} {c d : ℝ} (hf : ContDiff ℝ 2 F)
    (hc : 0 < c) (hp : strip F j c d) {u : ℝ → E} {x : E} (hi : u 0 = angles x)
    (hx : x j ≤ -d) (hs : ∀ t ≥ 0, HasDerivAt u (-gradient F (u t)) t) :
    ∃ t ∈ Ioc 0 ((u 0 j + π/2)/c), u t j = -(π/2) ∧
      -gradient F (u t) j ≤ -c := by
  have h1 : -(π/2) < u 0 j := by rw [hi]; exact neg_pi_div_two_lt_arctan _
  have h2 : u 0 j ≤ -arctan d := by
    rw [hi,← arctan_neg]
    exact arctan_strictMono.monotone hx
  have der (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun q => u q j) (-gradient F (u t) j) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t (hs t ht)
  have h3 (t : ℝ) (ht : 0 ≤ t) : u t j ≤ u 0 j := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f := fun q => u q j) (f' := fun q => -gradient F (u q) j)
      (a := 0) (b := t) (B := fun _ => u 0 j) (B' := fun _ => 0)
      (fun q hq => (der q hq.1).continuousAt.continuousWithinAt)
      (fun q hq => (der q hq.1).hasDerivWithinAt)
      le_rfl (fun q => hasDerivAt_const q _) ?_ ⟨ht,le_rfl⟩
    intro q _ he
    exact neg_lt_zero.mpr (hc.trans_le (hp _ (he ▸ h1) (he.le.trans h2)))
  let T := (u 0 j+π/2)/c
  have hT : 0 < T := div_pos (by linarith) hc
  suffices ∃ s ∈ Ioc 0 T, u s j ≤ -(π/2) by
    obtain ⟨s,hs',hb⟩ := this
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hs'.1.le (f := fun q => u q j)
      (fun q hq => (der q hq.1).continuousAt.continuousWithinAt)
      (show -(π/2) ∈ Icc (u s j) (u 0 j) from ⟨hb,h1.le⟩)
    exact ⟨t,⟨ht.1.lt_of_ne (by rintro rfl; exact h1.ne he.symm),ht.2.trans hs'.2⟩,
      he,neg_le_neg (closed_strip hf hp (u t) he.ge ((h3 t ht.1).trans h2))⟩
  by_contra! hbad
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun q => u q j)
    (fun q => -gradient F (u q) j) hT
    (fun q hq => (der q hq.1).continuousAt.continuousWithinAt) (fun q hq => der q hq.1.le)
  have bound := hp (u t) (hbad t ⟨ht.1,ht.2.le⟩) ((h3 t ht.1.le).trans h2)
  rw [sub_zero,eq_div_iff hT.ne'] at he
  have e : T*c = u 0 j+π/2 := div_mul_cancel₀ _ hc.ne'
  nlinarith only [e,he,mul_le_mul_of_nonneg_left bound hT.le,hbad T ⟨hT,le_rfl⟩]

/-- Angular flow attains the missing line and moves strictly beyond it. -/
theorem crossing {F : E → ℝ} {j : J} {c d : ℝ} (hf : ContDiff ℝ 2 F)
    (hc : 0 < c) (hp : strip F j c d) {u : ℝ → E} {x : E} (hi : u 0 = angles x)
    (hx : x j ≤ -d) (hs : ∀ t ≥ 0, HasDerivAt u (-gradient F (u t)) t) :
    ∃ T > (0:ℝ), u T j < -(π/2) ∧ ∃ t ∈ Ioo 0 T, u t j = -(π/2) := by
  obtain ⟨t,ht,he,hv⟩ := crossing_bound hf hc hp hi hx hs
  have der : HasDerivAt (fun q => u q j) (-gradient F (u t) j) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t (hs t ht.1.le)
  have lim := (hasDerivAt_iff_tendsto_slope_left_right.1 der).2
  have right : ∀ᶠ T in 𝓝[>] t, t < T := self_mem_nhdsWithin
  obtain ⟨T,hT,hn⟩ := (right.and
    (lim.eventually (gt_mem_nhds (hv.trans_lt (neg_lt_zero.mpr hc))))).exists
  rw [slope_def_field] at hn
  have h := (div_lt_iff₀ (sub_pos.mpr hT)).mp hn
  rw [zero_mul] at h
  exact ⟨T,ht.1.trans hT,(sub_neg.mp h).trans_eq he,t,⟨ht.1,hT⟩,he⟩

end Divergence.ChanceCoupled
