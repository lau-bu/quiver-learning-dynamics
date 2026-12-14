import Divergence.BoxBand
import Divergence.ChanceLaw

/-! Bounds on the mass of the run 16 event. The ratio coordinates
are Z = G₁/G₂, S = sign(G₂) H₁/H₃ and W = -H₂/H₃. This grid works
directly with the two independent Cauchy laws before rescaling S. -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Divergence.BoxMass
open BoxGrid BoxBand NumSound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z S W : Ω → ℝ}

def width : ℝ := 1459/(2400*BoxGrid.count)
def factor := 2*π^2/width
def band (Z S W : Ω → ℝ) (x y : ℝ) :=
  {ω | Z ω ∈ Ico x y ∧ hit (Z ω) (S ω) (W ω)}
def strip (Z S W : Ω → ℝ) (x y a b : ℝ) :=
  {ω | Z ω ∈ Ico x y ∧ slab a b (S ω) (W ω)}

theorem width_pos : 0 < width := by norm_num [width,BoxGrid.count]
theorem factor_pos : 0 < factor := div_pos (by positivity) width_pos

theorem atan_step {x y : ℝ} (h : valid x y) (he : y-x = width) :
    (1+y*y)⁻¹ ≤ (arctan y-arctan x)/width ∧
    (arctan y-arctan x)/width ≤ (1+x*x)⁻¹ := by
  have hxy : x < y := sub_pos.mp (he.symm ▸ width_pos)
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope arctan (fun t => (1+t^2)⁻¹)
    hxy (fun t _ => (hasDerivAt_arctan' _).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_arctan' t)
  rw [he] at hc'
  have hx := h.1
  rw [← hc',← one_div,← one_div,← one_div]
  constructor
  · apply one_div_le_one_div_of_le (by positivity : 0 < 1+c^2) (by nlinarith [hc.1,hc.2])
  · apply one_div_le_one_div_of_le (by nlinarith [sq_nonneg x] : 0 < 1+x*x) (by nlinarith [hc.1])

omit [IsProbabilityMeasure μ] in
theorem rectangle (law : ChanceLaw.Ratios μ Z S W) {x y a b : ℝ}
    (hxy : x ≤ y) (ha : A a * radius b ≤ B a * radius a) (hb : U b ≤ V a) :
    let R := area (A a * radius b) (B a * radius a) (U b) (V a)
    0 ≤ R ∧ factor * μ.real (strip Z S W x y a b) =
      R * ((arctan y-arctan x)/width) := by
  intro R
  have hs : 0 ≤ R / (2*π) := by
    rw [show R / (2*π) = _ from (ChanceLaw.bi law ha hb).symm]
    exact measureReal_nonneg
  refine ⟨(by have hl := (le_div_iff₀ (by positivity : 0 < 2 * π)).mp hs; simpa using hl),?_⟩
  have hr : μ.real (strip Z S W x y a b) = (arctan y-arctan x)*R/(2*π^2) :=
    ChanceLaw.rectangle law hxy ha hb
  rw [hr,factor]
  have hw := width_pos
  field_simp

theorem band_bounds (law : ChanceLaw.Ratios μ Z S W) {x y : ℝ}
    (h : valid x y) (he : y-x = width) :
    value x y ≤ factor * μ.real (band Z S W x y) ∧
    factor * μ.real (band Z S W x y) ≤ value y x := by
  obtain ⟨a,b,c,d⟩ := widths h
  obtain ⟨hp,lo⟩ := rectangle law h.2.1 a b
  obtain ⟨hq,hi⟩ := rectangle law h.2.1 c d
  have v := atan_step h he
  constructor
  · have sub : strip Z S W x y x y ⊆ band Z S W x y :=
      fun ω hw => ⟨hw.1,inner h hw.1 hw.2⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left (measureReal_mono sub) factor_pos.le)
    rw [lo]
    exact mul_le_mul_of_nonneg_left v.1 hp
  · have sub : band Z S W x y ⊆ strip Z S W x y y x :=
      fun ω hw => ⟨hw.1,outer h hw.1 hw.2⟩
    apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono sub) factor_pos.le)
    rw [hi]
    exact mul_le_mul_of_nonneg_left v.2 hq

omit [IsProbabilityMeasure μ] in
theorem band_meas (law : ChanceLaw.Ratios μ Z S W) (x y : ℝ) :
    MeasurableSet (band Z S W x y) := by
  have hz := law.z_meas
  have hw := law.w_meas
  have hs : Measurable (fun ω => S ω / radius (Z ω)) :=
    law.s_meas.div ((measurable_const.add (hz.mul hz)).sqrt)
  apply MeasurableSet.inter (measurableSet_Ico.preimage hz)
  exact (measurableSet_le (continuous_abs.measurable.comp hz) measurable_const).inter
    ((measurableSet_le (continuous_abs.measurable.comp hs) measurable_const).inter
    ((measurableSet_le (continuous_abs.measurable.comp hw) measurable_const).inter
    (((measurableSet_le measurable_const hz).inter
    ((measurableSet_le hz measurable_const).inter
    ((measurableSet_le (measurable_const.sub (measurable_const.mul hz)) hs).inter
    ((measurableSet_le hs (measurable_const.add (measurable_const.mul hz))).inter
    ((measurableSet_le (measurable_const.add (measurable_const.mul hz)) hw).inter
     (measurableSet_le hw (measurable_const.add (measurable_const.mul hz)))))))).union
    ((measurableSet_le measurable_const hz).inter
    ((measurableSet_le measurable_const hs).inter (measurableSet_le measurable_const hw))))))

theorem fit (law : ChanceLaw.Ratios μ Z S W) (n : ℕ) (hn : n ≤ BoxGrid.count) :
    Fits (strips n) (factor * μ.real (band Z S W (z 0) (z n))) := by
  induction n with
  | zero =>
    have e : band Z S W (z 0) (z 0) = ∅ := by ext; simp [band]
    rw [e,measureReal_empty,mul_zero]
    exact NumSound.zero
  | succ n ih =>
    have ht := mesh n hn
    obtain ⟨l,r,b,_⟩ := ht
    have low : z 0 ≤ z n := by rw [show z 0 = 0.09 by norm_num [z,BoxGrid.count]]; exact l
    have eq : band Z S W (z 0) (z (n+1)) =
        band Z S W (z 0) (z n) ∪ band Z S W (z n) (z (n+1)) := by
      ext ω
      simp only [band,mem_ofPred_eq,mem_Ico,mem_union]
      rcases lt_or_ge (Z ω) (z n) with h|h
      · exact ⟨fun ha => Or.inl ⟨⟨ha.1.1,h⟩,ha.2⟩,
          fun ha => ha.elim (fun hb => ⟨⟨hb.1.1,h.trans_le r⟩,hb.2⟩)
            (fun hb => False.elim (h.not_ge hb.1.1))⟩
      · exact ⟨fun ha => Or.inr ⟨⟨h,ha.1.2⟩,ha.2⟩,
          fun ha => ha.elim (fun hb => False.elim (h.not_gt hb.1.2))
            (fun hb => ⟨⟨low.trans h,hb.1.2⟩,hb.2⟩)⟩
    have dis : Disjoint (band Z S W (z 0) (z n)) (band Z S W (z n) (z (n+1))) :=
      disjoint_left.mpr fun _ a b => a.1.2.not_ge b.1.1
    rw [eq,measureReal_union dis (band_meas law _ _),mul_add,strips]
    have he : z (n+1)-z n = width := by unfold z width; push_cast; ring
    have hq := band_bounds law (mesh n hn) he
    have hx := zi_ok n
    have hy := zi_ok (n+1)
    exact NumSound.add (ih (by omega)) (NumSound.span
      (tile_ok hx hy ⟨l,r.trans b⟩ ⟨l.trans r,b⟩)
      (tile_ok hy hx ⟨l.trans r,b⟩ ⟨l,r.trans b⟩) hq.1 hq.2)

end Divergence.BoxMass
