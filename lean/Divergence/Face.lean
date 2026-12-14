import Divergence.Inward
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! A minimum along a missing face. The signed chart coordinate is Z,
and s is the angular distance on the chosen side. N is the outward
angular velocity. P and Q are the time derivatives of the face loss V
along the Euclidean and angular flows respectively. -/
open Set Filter Topology Metric
noncomputable section
namespace Divergence.Face

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y]

/-- The neighborhood K is the intersection of a ball with a sublevel.
The ball boundary cannot be reached inside the sublevel. At the remaining
boundary both fields strictly decrease V. -/
structure Strip (V : Y → ℝ) (N P Q : ℝ × Y → ℝ) (a : Y) where
  K : Set Y
  compact : IsCompact K
  near : K ∈ 𝓝 a
  width : ℝ
  hw : 0 < width
  small : width < Real.pi / 2
  speed : ℝ
  hp : 0 < speed
  level : ℝ
  inward : ∀ y ∈ K, ∀ s ∈ Icc 0 width, speed ≤ N (s,y) ∧
    (V y = level → P (s,y) < 0 ∧ Q (s,y) < 0)
  sublevel : ∀ y ∈ K, V y ≤ level ∧ ∀ᶠ z in 𝓝 y, V z ≤ level → z ∈ K

/-- Uniform width follows from continuity, strict local minimality and
isolation of the critical point. The last two conditions follow from the
positive-definite Hessian test and the inverse function theorem. -/
theorem strip_in {V : Y → ℝ} {N P Q : ℝ × Y → ℝ} {a : Y}
    (cv : Continuous V) (cn : Continuous N) (cp : Continuous P) (cq : Continuous Q)
    (hn : 0 < N (0,a)) {C : Set Y} (hc₀ : C ∈ 𝓝 a)
    (hmin : ∀ᶠ y in 𝓝 a, y ≠ a → V a < V y ∧ P (0,y) < 0 ∧ Q (0,y) < 0) :
    ∃ k : Strip V N P Q a, k.K ⊆ C := by
  let μ := N (0,a) / 2
  have hi : Continuous (fun y => N (0,y)) := cn.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r,hr,hl⟩ := Metric.mem_nhds_iff.mp ((hmin.and (show ∀ᶠ y in 𝓝 a, y ∈ C from hc₀)).and
    (hi.continuousAt.eventually (lt_mem_nhds (show μ < N (0,a) by unfold μ; linarith))))
  let R := r/2
  have hR : 0 < R := by unfold R; positivity
  have b (y) (hy : y ∈ closedBall a R) : y ∈ ball a r :=
    mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (by unfold R; linarith))
  have threshold : ∃ m, V a < m ∧ ∀ y ∈ sphere a R, m < V y := by
    by_cases he : (sphere a R).Nonempty
    · obtain ⟨x,hx,hm⟩ := (isCompact_sphere _ _).exists_isMinOn he cv.continuousOn
      have xx : x ≠ a := by
        intro h
        have h' := mem_sphere.mp hx
        rw [h,dist_self] at h'
        linarith
      have low := ((hl (b x (sphere_subset_closedBall hx))).1.1 xx).1
      exact ⟨(V a + V x)/2,by linarith,fun y hy =>
        lt_of_lt_of_le (by linarith : (V a + V x)/2 < V x) (hm hy)⟩
    · exact ⟨V a+1,by linarith,fun y hy => (he ⟨y,hy⟩).elim⟩
  obtain ⟨m,hma,H⟩ := threshold
  let K := closedBall a R ∩ {y | V y ≤ m}
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le cv continuous_const)
  have near : K ∈ 𝓝 a := inter_mem (closedBall_mem_nhds a hR)
    (cv.continuousAt.eventually (gt_mem_nhds hma) |>.mono fun _ h => le_of_lt h)
  let W := {p | μ < N p} ∩ ({p : ℝ × Y | V p.2 ≠ m} ∪ ({p | P p < 0} ∩ {p | Q p < 0}))
  have op : IsOpen W := (isOpen_lt continuous_const cn).inter
    ((isOpen_ne_fun (cv.comp continuous_snd) continuous_const).union
      ((isOpen_lt cp continuous_const).inter (isOpen_lt cq continuous_const)))
  have hz : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    change s = 0 at hs
    subst s
    have h := hl (b y hy.1)
    refine ⟨h.2,or_iff_not_imp_left.mpr ?_⟩
    intro he
    have eq : V y = m := not_not.mp he
    exact (h.1.1 (by intro hh; rw [hh] at eq; linarith)).2
  obtain ⟨U,Z,hU,_,h0,hZ,hsub⟩ := generalized_tube_lemma isCompact_singleton hc op hz
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0 (mem_singleton _)))
  let w := min (δ/2) (Real.pi/4)
  have hw : 0 < w := by unfold w; positivity
  have hs : w < Real.pi/2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  refine ⟨⟨K,hc,near,w,hw,hs,μ,by unfold μ; positivity,m,?_,?_⟩,fun y hy => (hl (b y hy.1)).1.2⟩
  · intro y hy s hs
    have hu : s ∈ U := by
      apply hball
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have ok := hsub (show (s,y) ∈ U ×ˢ Z from ⟨hu,hZ hy⟩)
    exact ⟨le_of_lt ok.1,fun e => ok.2.resolve_left fun ne => ne e⟩
  · intro y hy
    have lt : dist y a < R := (mem_closedBall.mp hy.1).lt_of_ne
      (fun he => (H y (mem_sphere.mpr he)).not_ge hy.2)
    have hn : ∀ᶠ z in 𝓝 y, z ∈ ball a R := isOpen_ball.mem_nhds (mem_ball.mpr lt)
    exact ⟨hy.2,hn.mono
      fun _ hz hv => ⟨ball_subset_closedBall hz,hv⟩⟩

/-- A compact strip without a prescribed ambient neighborhood. -/
theorem strip {V : Y → ℝ} {N P Q : ℝ × Y → ℝ} {a : Y}
    (cv : Continuous V) (cn : Continuous N) (cp : Continuous P) (cq : Continuous Q)
    (hn : 0 < N (0,a))
    (hmin : ∀ᶠ y in 𝓝 a, y ≠ a → V a < V y ∧ P (0,y) < 0 ∧ Q (0,y) < 0) :
    Nonempty (Strip V N P Q a) := by
  obtain ⟨k,_⟩ := strip_in cv cn cp cq hn (univ_mem : univ ∈ 𝓝 a) hmin
  exact ⟨k⟩

variable {V : Y → ℝ} {N P Q : ℝ × Y → ℝ} {a : Y}
omit [ProperSpace Y] in
private theorem lateral (k : Strip V N P Q a) {y : ℝ → Y} {t d : ℝ}
    (hy : y t ∈ k.K) (hc : ContinuousAt y t)
    (hd : HasDerivAt (fun u => V (y u)) d t) (hn : V (y t) = k.level → d < 0) :
    ∀ᶠ u in 𝓝[≥] t, y u ∈ k.K := by
  obtain ⟨h1,h2⟩ := k.sublevel _ hy
  have dec := Inward.nonneg (hd.const_sub k.level) (sub_nonneg.mpr h1)
    (fun he => neg_pos.mpr (hn (sub_eq_zero.mp he).symm))
  filter_upwards [dec,hc.continuousWithinAt.tendsto.eventually h2] with u h h'
  exact h' (sub_nonneg.mp h)

open Real

/-- The distance from the omitted face in terms of the signed coordinate. -/
def angle (z : ℝ) := π / 2 - arctan z

omit [ProperSpace Y] in
theorem width (k : Strip V N P Q a) {z : ℝ} (hz : tan (π/2 - k.width) ≤ z) :
    angle z ∈ Icc 0 k.width := by
  have lo : -(π/2) < π/2 - k.width := by linarith [k.small,Real.pi_pos]
  have h := arctan_mono hz
  rw [arctan_tan lo (by linarith [k.hw])] at h
  exact ⟨sub_nonneg.mpr (arctan_lt_pi_div_two _).le,by unfold angle; linarith⟩

omit [ProperSpace Y] in
/-- Euclidean gradient flow in the product chart. Z is the signed
normal coordinate and y consists of the other angles. The two identities
are the chain rule in the chart, where the tangential speeds include
the fourth powers of the cosines. -/
theorem euclidean (k : Strip V N P Q a)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [ProperSpace E] (Z : E → ℝ) (y : E → Y) (L : E → ℝ)
    (cz : Continuous Z) (cy : Continuous y) (cL : ContDiff ℝ 2 L)
    (lb : ∃ b, ∀ x, b ≤ L x)
    (field : ∀ x, y x ∈ k.K → tan (π/2 - k.width) ≤ Z x →
      Barrier.along L Z x (N (angle (Z x),y x) / (1 + Z x ^ 2)) ∧
      Barrier.along L (fun u => V (y u)) x (P (angle (Z x),y x)))
    {x : E} (hy : y x ∈ k.K) (hz : tan (π/2-k.width) ≤ Z x) :
    ∃ θ : ℝ → E, θ 0 = x ∧
      (∀ t, 0 ≤ t → HasDerivAt θ (-gradient L (θ t)) t) ∧
      (∀ t, 0 ≤ t → y (θ t) ∈ k.K ∧ tan (π/2 - k.width) ≤ Z (θ t)) ∧
      Tendsto (fun t => ‖θ t‖) atTop atTop ∧
      ∀ (β : ℝ → E) (T : ℝ), β 0 = x →
        (∀ t ∈ Icc 0 T, HasDerivAt β (-gradient L (β t)) t) → EqOn θ β (Icc 0 T) := by
  let b := tan (π/2 - k.width)
  let S := y ⁻¹' k.K ∩ {u | b ≤ Z u}
  have cl : IsClosed S := (k.compact.isClosed.preimage cy).inter
    (isClosed_le continuous_const cz)
  have pos (u) (h : u ∈ S) : 0 < N (angle (Z u),y u) / (1 + Z u^2) :=
    div_pos (k.hp.trans_le (k.inward _ h.1 _ (width k h.2)).1) (by positivity)
  have nc (u) (h : u ∈ S) : gradient L u ≠ 0 := by
    intro zero
    have d := (field u h.1 h.2).1 (fun _ => u) 0 rfl
      (by rw [zero,neg_zero]; exact hasDerivAt_const _ _)
    exact (pos _ h).ne' (d.unique (hasDerivAt_const _ _))
  have inv : Flow.ForwardInvariant S (fun u => -gradient L u) := by
    intro θ t ht h0 sol
    have ct : ContinuousOn θ (Icc 0 t) :=
      fun s hs => (sol s hs).continuousAt.continuousWithinAt
    refine Inward.stay (P := fun s => θ s ∈ S) h0
      (ct.preimage_isClosed_of_isClosed isClosed_Icc cl) ?_ t (right_mem_Icc.mpr ht)
    intro s hs h
    have ds := sol s (Ico_subset_Icc_self hs)
    obtain ⟨ez,ev⟩ := field _ h.1 h.2
    have z' := Inward.nonneg ((ez θ s rfl ds).sub_const b) (sub_nonneg.mpr h.2)
      (fun _ => pos _ h)
    have v' := lateral (y := fun s => y (θ s)) k h.1
      (cy.continuousAt.comp ds.continuousAt) (ev θ s rfl ds)
      (fun he => ((k.inward _ h.1 _ (width k h.2)).2 he).1)
    exact (v'.and z').mono fun _ he => ⟨he.1,sub_nonneg.mp he.2⟩
  obtain ⟨b',hb⟩ := lb
  obtain ⟨θ,h0,sol,stay,hdiv,hu⟩ := Flow.global_divergence cL cl inv
    ⟨b',fun u _ => hb u⟩ nc (x := x) ⟨hy,hz⟩
  exact ⟨θ,h0,sol,stay,hdiv,hu⟩

omit [ProperSpace Y] in
/-- Negative signed angular distance is reached in finite time, so the
solution crosses the face. Only the initial side of the field is used. -/
theorem crossing (k : Strip V N P Q a) (s : ℝ → ℝ) (y : ℝ → Y)
    (cs : ∀ t, 0 ≤ t → ContinuousAt s t) (cy : ∀ t, 0 ≤ t → ContinuousAt y t)
    (field : ∀ t, 0 ≤ t → y t ∈ k.K → s t ∈ Icc 0 k.width →
      HasDerivAt s (-N (s t,y t)) t ∧
      HasDerivAt (fun u => V (y u)) (Q (s t,y t)) t)
    (hy : y 0 ∈ k.K) (hs : s 0 ∈ Icc 0 k.width) :
    ∃ t > 0, s t < 0 := by
  by_contra! h
  have pos (t) (ht : 0 ≤ t) : 0 ≤ s t := ht.eq_or_lt.elim (fun e => e ▸ hs.1) (h t)
  let b := (k.width+1) / k.speed
  have bp : 0 < b := div_pos (by linarith [k.hw]) k.hp
  have cc : ContinuousOn (fun t => (y t,s t)) (Icc 0 b) :=
    fun t ht => ((cy t ht.1).prodMk (cs t ht.1)).continuousWithinAt
  have cl := cc.preimage_isClosed_of_isClosed isClosed_Icc
    (k.compact.isClosed.prod (isClosed_Iic (a := k.width)))
  have H : ∀ t ∈ Icc 0 b, y t ∈ k.K ∧ s t ≤ k.width := by
    refine Inward.stay ⟨hy,hs.2⟩ cl ?_
    intro t ht ht'
    have sm : s t ∈ Icc 0 k.width := ⟨pos t ht.1,ht'.2⟩
    obtain ⟨ds,dy⟩ := field t ht.1 ht'.1 sm
    obtain ⟨hn,hq⟩ := k.inward _ ht'.1 _ sm
    have hV := lateral k ht'.1 (cy t ht.1) dy (fun eq => (hq eq).2)
    have hu := Inward.nonneg (ds.const_sub k.width) (sub_nonneg.mpr ht'.2)
      (fun _ => by rw [neg_neg]; exact k.hp.trans_le hn)
    exact (hV.and hu).mono fun _ he => ⟨he.1,sub_nonneg.mp he.2⟩
  have adv := Inward.advance (f := fun t => -s t) (d := fun t => N (s t,y t))
    (c := k.speed) bp.le (fun t ht => by
      simpa only [Pi.neg_def,neg_neg] using (field t ht.1 (H t ht).1 ⟨pos t ht.1,(H t ht).2⟩).1.neg)
    (fun t ht => (k.inward _ (H t ht).1 _ ⟨pos t ht.1,(H t ht).2⟩).1)
  have he : k.speed * b = k.width + 1 := mul_div_cancel₀ _ k.hp.ne'
  linarith [hs.2,pos b bp.le]

end Divergence.Face
