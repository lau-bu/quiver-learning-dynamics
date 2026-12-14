import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Real.Sign
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic rates in Theorem 1(ii)

We use the oriented variables of the paper and the tail equations in
`Dynamics`. Differential comparison with the remaining energy replaces
integration of the common forcing. The synchronization argument uses
a maximum of tilted coordinate differences over a compact interval,
avoiding differentiation at tied maxima.
-/

open Set Filter Topology
noncomputable section
namespace Divergence.Rates
variable {J : Type*} [Fintype J]
/-- A negative derivative on a tail bounds a function above there. -/
private theorem upper {f d : ℝ → ℝ}
    (h : ∀ᶠ t in atTop, HasDerivAt f (d t) t ∧ d t ≤ 0) :
    ∃ K : ℝ, ∀ᶠ t in atTop, f t ≤ K := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  use f a
  have hh := antitoneOn_of_hasDerivWithinAt_nonpos (f := f) (f' := d)
    (convex_Ici a)
    (fun x hx => (ha x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (ha x (interior_subset hx)).1.hasDerivWithinAt)
    (fun x hx => (ha x (interior_subset hx)).2)
  exact eventually_atTop.2 ⟨a, fun t ht => hh (le_refl a) ht ht⟩

private theorem compare_sq (x y e r : ℝ) (hr : 1 < r) (he : (x-y)^2 ≤ 4 * e) :
    x^2 ≤ r * y^2 + (4 * r / (r-1)) * e := by
  have hp : 0 < r - 1 := sub_pos.mpr hr
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ r by linarith),
    sq_nonneg (x-r*y)]


/-- Tail equations, with w the oriented output weights, z the oriented
input scales and h the positive square root of the difference of squares.
The energy E controls the squared velocity of each scale. -/
structure Dynamics (J : Type*) [Fintype J] where
  w : J → ℝ → ℝ
  z : J → ℝ → ℝ
  h : J → ℝ → ℝ
  wd : J → ℝ → ℝ
  A : J → ℝ → ℝ
  C : J → ℝ → ℝ
  E : ℝ → ℝ
  Ed : ℝ → ℝ
  g : ℝ → ℝ
  κ : ℝ
  T : ℝ
  kpos : 0 < κ
  tpos : 0 < T
  tail : ∀ᶠ t in atTop, 0 ≤ E t ∧ HasDerivAt E (Ed t) t ∧ ∀ j,
    1 ≤ h j t ∧ 1 ≤ w j t ∧ h j t ^ 2 = w j t ^ 2 - z j t ^ 2 ∧
    HasDerivAt (w j) (wd j t) t ∧
    HasDerivAt (z j) (-w j t * (g t + C j t * z j t)) t ∧
    HasDerivAt (h j) (A j t * z j t ^ 2) t ∧
    (-w j t * (g t + C j t * z j t)) ^ 2 ≤ -Ed t
  zlim : ∀ j, Tendsto (z j) atTop (𝓝 0)
  wdlim : ∀ j, Tendsto (wd j) atTop (𝓝 0)
  Alim : ∀ j, Tendsto (A j) atTop (𝓝 (κ/2))
  Clim : ∀ j, Tendsto (C j) atTop (𝓝 κ)
  unbounded : Tendsto (fun t => ∑ j, w j t) atTop atTop
  total : Tendsto (fun t => ∑ j, w j t * z j t) atTop (𝓝 T)

variable (d : Dynamics J)

private theorem common (i j : J) :
    ∀ᶠ t in atTop, (d.C i t * d.z i t - d.C j t * d.z j t)^2 ≤ 4 * (- d.Ed t) := by
  filter_upwards [d.tail] with t ht
  have h (k : J) : (d.g t + d.C k t * d.z k t)^2 ≤ -d.Ed t := by
    obtain ⟨_, hw, _, _, _, _, he⟩ := ht.2.2 k
    rw [mul_pow, neg_sq] at he
    exact (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith : 1 ≤ d.w k t ^ 2)).trans he
  nlinarith only [h i, h j, sq_nonneg (2*d.g t + d.C i t * d.z i t + d.C j t * d.z j t)]

/-- For any factor c > 1, the difference wᵢ − c wⱼ is bounded above.
This differential comparison uses the loss itself as a correction term. -/
theorem output_comparison (i j : J) {c : ℝ} (hc : 1 < c) :
    ∃ K : ℝ, ∀ᶠ t in atTop, d.w i t ≤ c * d.w j t + K := by
  obtain ⟨r,hr,hrc⟩ := exists_between hc
  let D := fun k t => d.A k t / d.C k t ^ 2
  let a := (d.κ/2) / d.κ^2
  have hk := d.kpos
  have ha : 0 < a := by unfold a; positivity
  have hD (k : J) : Tendsto (D k) atTop (𝓝 a) :=
    (d.Alim k).div ((d.Clim k).pow 2) (by positivity)
  let B := 4 * r / (r - 1)
  have hrp : 0 < r := by linarith
  have hB : 0 < B := div_pos (by positivity) (by linarith)
  let K := 2*a*B
  have hk0 : 0 < K := by unfold K; positivity
  have h : ∃ M : ℝ, ∀ᶠ t in atTop, d.h i t - c * d.h j t + K * d.E t ≤ M := by
    apply upper (d := fun t => d.A i t * d.z i t^2 - c * (d.A j t * d.z j t^2) + K * d.Ed t)
    filter_upwards [d.tail, common d i j, (hD i).eventually (lt_mem_nhds ha),
      (hD i).eventually (gt_mem_nhds (show a < 2*a by linarith)),
      ((hD i).mul_const r).eventually_lt ((hD j).mul_const c) (by nlinarith),
      (d.Clim i).eventually (lt_mem_nhds hk), (d.Clim j).eventually (lt_mem_nhds hk)] with
      t ht hdiff hi hup hij hci hcj
    obtain ⟨_, _, _, _, _, di, _⟩ := ht.2.2 i
    obtain ⟨_, _, _, _, _, dj, _⟩ := ht.2.2 j
    refine ⟨(di.fun_sub (dj.const_mul c)).fun_add (ht.2.1.const_mul K), ?_⟩
    have he : 0 ≤ -d.Ed t := by linarith [sq_nonneg (d.C i t * d.z i t - d.C j t * d.z j t)]
    have eq (k : J) (hp : 0 < d.C k t) :
        d.A k t * d.z k t^2 = D k t * (d.C k t * d.z k t)^2 := by
      unfold D
      field_simp
    rw [eq i hci, eq j hcj]
    have h1 := mul_le_mul_of_nonneg_left (compare_sq _ _ _ _ hr hdiff) hi.le
    have h2 := mul_le_mul_of_nonneg_right hij.le (sq_nonneg (d.C j t * d.z j t))
    have h3 := mul_le_mul_of_nonneg_right hup.le (mul_nonneg hB.le he)
    dsimp only [K, B] at h3 ⊢
    linarith only [h1, h2, h3]
  obtain ⟨M,hM⟩ := h
  use M+1
  filter_upwards [hM,d.tail, ((d.zlim i).pow 2).eventually (gt_mem_nhds
    (show (0:ℝ)^2 < 1 by norm_num))] with t hmt ht hz
  obtain ⟨hi, wi, ei, _⟩ := ht.2.2 i
  obtain ⟨hj, wj, ej, _⟩ := ht.2.2 j
  have h1 : d.w i t ≤ d.h i t + 1 := by nlinarith
  have h2 : d.h j t ≤ d.w j t := by nlinarith [sq_nonneg (d.z j t)]
  linarith only [h1, mul_le_mul_of_nonneg_left h2 (show 0 ≤ c by linarith), hmt,
    mul_nonneg hk0.le ht.1]


/-- Divergence of the sum forces divergence of every output weight. -/
theorem each_diverges (j : J) : Tendsto (d.w j) atTop atTop := by
  choose K hK using fun i => output_comparison d i j (show (1:ℝ) < 2 by norm_num)
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_all.2 hK, d.unbounded.eventually
      (eventually_gt_atTop (∑ i, (2*b + K i)))] with t ht hs
  by_contra! h
  apply (not_le_of_gt hs)
  exact Finset.sum_le_sum fun i _ => (ht i).trans (by linarith)

/-- Asymptotic equality of every pair of output weights. -/
theorem same_scale (i j : J) :
    Tendsto (fun t => d.w i t / d.w j t) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let c := 1 + ε/2
  have hc : 1 < c := by dsimp [c]; linarith
  obtain ⟨K,hK⟩ := output_comparison d i j hc
  obtain ⟨L,hL⟩ := output_comparison d j i hc
  have e : 0 < ε/2 := by positivity
  filter_upwards [hK,hL, ((each_diverges d j).const_div_atTop K).eventually_lt_const e,
    ((each_diverges d j).const_div_atTop L).eventually_lt_const e,
    (each_diverges d j).eventually (eventually_gt_atTop 0)] with t hk hl hk' hl' hj
  have hjp : 0 < d.w j t := hj
  have l1 := (div_lt_iff₀ hjp).1 (show K / d.w j t < _ from hk')
  have l2 := (div_lt_iff₀ hjp).1 (show L / d.w j t < _ from hl')
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h : 1 - ε < d.w i t / d.w j t := by
      apply (lt_div_iff₀ hjp).2
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ c by linarith)
      dsimp only [c] at hl ⊢
      linarith only [hl, l2, mul_nonneg (sq_nonneg ε) hjp.le]
    linarith
  · have h : d.w i t / d.w j t < 1 + ε := by
      apply (div_lt_iff₀ hjp).2
      dsimp only [c] at hk
      linarith only [hk,l1]
    linarith


/-- Finite-family comparison without differentiating a maximum. On a
compact interval maximize the tilted functions fᵢ(s)+cs. A maximizer
away from the left endpoint has nonnegative left derivative. -/
private theorem envelope {f df : J → ℝ → ℝ} {ε c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, ∀ i,
      HasDerivAt (f i) (df i t) t ∧
        (ε ≤ f i t → (∀ j, f j t ≤ f i t) → df i t < -c))
    (j : J) : ∀ᶠ t in atTop, f j t < ε := by
  classical
  let F := fun i t => f i t + c*t
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  have hd (i : J) (t : ℝ) (hat : a ≤ t) :
      HasDerivAt (F i) (df i t + c) t := by
    simpa only [mul_one] using
      (ha t hat i).1.fun_add ((hasDerivAt_id' t).const_mul c)
  have start : ∀ᶠ t in atTop, ∀ i, F i a < ε + c*t := by
    apply eventually_all.2
    intro i
    exact (tendsto_atTop_add_const_left atTop ε
      ((tendsto_id (α := ℝ)).const_mul_atTop hc)).eventually (eventually_gt_atTop _)
  filter_upwards [start, eventually_ge_atTop a] with t ht hat
  by_contra! htj
  have hmax (i : J) : ∃ x ∈ Icc a t, IsMaxOn (F i) (Icc a t) x :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hat)
      (fun s hs => (hd i s hs.1).continuousAt.continuousWithinAt)
  choose x hx hmf using hmax
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => F i (x i))
    ⟨j,Finset.mem_univ j⟩
  have hbig (k : J) (s : ℝ) (hs : s ∈ Icc a t) : F k s ≤ F i (x i) :=
    (hmf k hs).trans (hi k (Finset.mem_univ _))
  have he : ε + c*t ≤ F i (x i) :=
    (add_le_add_left htj _).trans (hbig j t (right_mem_Icc.2 hat))
  have has : a < x i := by
    refine lt_of_le_of_ne (hx i).1 ?_
    intro eq
    exact (ht i).not_ge (eq.symm ▸ he)
  have he' : ε ≤ f i (x i) := by
    dsimp [F] at he
    linarith only [he, mul_le_mul_of_nonneg_left (hx i).2 hc.le]
  have htop (k : J) : f k (x i) ≤ f i (x i) := by
    have := hbig k (x i) (hx i)
    dsimp [F] at this
    linarith
  have hneg : df i (x i) + c < 0 := by linarith [(ha _ has.le i).2 he' htop]
  have hleft := (hasDerivAt_iff_tendsto_slope_left_right.1 (hd i _ has.le)).1
  obtain ⟨u,hu,hlt⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT has)).and
    (hleft.eventually_lt_const hneg)).exists
  rw [slope_def_field] at hlt
  exact hlt.not_ge (div_nonneg_of_nonpos (sub_nonpos.2
    (hbig i u ⟨hu.1.le, hu.2.le.trans (hx i).2⟩)) (sub_nonpos.2 hu.2.le))


/-- Damping around a common forcing synchronizes the coordinates.
The center M may vary and need not be differentiable. It must lie
between all extremal pairs and have a finite limit. -/
theorem synchronize (Y b : J → ℝ → ℝ) (W P M : ℝ → ℝ) {κ m : ℝ}
    (hk : 0 < κ) (hW : ∀ᶠ t in atTop, 1 ≤ W t)
    (hb : ∀ i, Tendsto (b i) atTop (𝓝 κ)) (hM : Tendsto M atTop (𝓝 m))
    (hcent : ∀ᶠ t in atTop, ∀ i j, (∀ k, Y j t ≤ Y k t ∧ Y k t ≤ Y i t) →
       Y j t ≤ M t ∧ M t ≤ Y i t)
    (hd : ∀ᶠ t in atTop, ∀ i,
       HasDerivAt (Y i) (P t - W t * (b i t * Y i t)) t)
    (i j : J) : Tendsto (fun t => Y i t - Y j t) atTop (𝓝 0) := by
  have one (u v : J) (ε : ℝ) (he : 0 < ε) : ∀ᶠ t in atTop, Y u t - Y v t < ε := by
    let c := κ * ε / 4
    have hc : 0 < c := by unfold c; positivity
    let f := fun (p : J × J) t => Y p.1 t - Y p.2 t
    let df := fun (p : J × J) t => (P t - W t * (b p.1 t * Y p.1 t)) -
                                       (P t - W t * (b p.2 t * Y p.2 t))
    refine envelope (f := f) (df := df) hc ?_ (u,v)
    have hl : ∀ᶠ t in atTop, ∀ k, κ/2 < b k t :=
      eventually_all.2 fun k => (hb k).eventually_const_lt (by linarith)
    have herr : ∀ᶠ t in atTop, ∀ a r, -c < (b a t - b r t) * M t :=
      eventually_all.2 fun a => eventually_all.2 fun r =>
        (((hb a).sub (hb r)).mul hM).eventually_const_lt (by simpa using neg_lt_zero.mpr hc)
    filter_upwards [hW,hcent,hd,hl,herr] with t hw hm hd' hl' herr'
    rintro ⟨a,r⟩
    refine ⟨(hd' a).fun_sub (hd' r), ?_⟩
    intro hε hmax
    have hbounds (k : J) : Y r t ≤ Y k t ∧ Y k t ≤ Y a t := by
      have h1 := hmax (a,k)
      have h2 := hmax (k,r)
      dsimp only [f] at h1 h2
      constructor <;> linarith
    obtain ⟨hr,ha⟩ := hm a r hbounds
    have hgain : c < b a t * Y a t - b r t * Y r t := by
      have hh := herr' a r
      dsimp only [c,f] at hh hε ⊢
      linarith only [hh, mul_le_mul_of_nonneg_left hε hk.le,
        mul_le_mul_of_nonneg_right (hl' a).le (sub_nonneg.2 ha),
        mul_le_mul_of_nonneg_right (hl' r).le (sub_nonneg.2 hr)]
    have hgain' := hgain.trans_le (le_mul_of_one_le_left (hc.trans hgain).le hw)
    dsimp only [df]
    linarith only [hgain']
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [one i j ε he, one j i ε he] with t h1 h2
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith, h1⟩


private theorem transformed_derivative {W z w : ℝ → ℝ} {t Wd wd C g : ℝ}
    (hw : 0 < w t) (hW : 0 < W t)
    (dW : HasDerivAt W Wd t) (dw : HasDerivAt w wd t)
    (dz : HasDerivAt z (-w t * (g + C * z t)) t) :
    HasDerivAt (fun s => W s ^ 2 * z s / w s)
      (-W t ^ 2 * g - W t * ((w t / W t * C - (2 * Wd / W t - wd / w t) / W t) *
        (W t ^ 2 * z t / w t))) t := by
  convert! (((dW.fun_pow 2).fun_mul dz).fun_div dw hw.ne') using 1
  norm_num
  field_simp
  ring

/-- Each product carries an equal share of the limiting total. -/
theorem product_limit (k : J) :
    Tendsto (fun t => d.w k t * d.z k t) atTop (𝓝 (d.T / Fintype.card J)) := by
  let W := d.w k
  let Y := fun i t => W t ^ 2 * d.z i t / d.w i t
  let b := fun i t => d.w i t / W t * d.C i t -
    (2 * d.wd k t / W t - d.wd i t / d.w i t) / W t
  let P := fun t => - W t^2 * d.g t
  let q := fun i t => (d.w i t / W t)^2
  let S := fun t => ∑ i, q i t
  let U := fun t => ∑ i, d.w i t * d.z i t
  let M := fun t => U t / S t
  have Wpos : ∀ᶠ t in atTop, 1 ≤ W t := (each_diverges d k).eventually (eventually_ge_atTop _)
  have blim (i : J) : Tendsto (b i) atTop (𝓝 d.κ) := by
    have h := (((d.wdlim k).const_mul 2).div_atTop (each_diverges d k)).sub
      ((d.wdlim i).div_atTop (each_diverges d i))
    simpa only [one_mul, sub_zero] using
      ((same_scale d i k).mul (d.Clim i)).sub (h.div_atTop (each_diverges d k))
  have qlim (i : J) : Tendsto (q i) atTop (𝓝 1) := by
    simpa only [one_pow] using (same_scale d i k).pow 2
  have Slim : Tendsto S atTop (𝓝 (Fintype.card J : ℝ)) := by
    simpa [S] using tendsto_finsetSum Finset.univ (fun i _ => qlim i)
  have cardinal : 0 < (Fintype.card J : ℝ) :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨k⟩)
  have Spos := Slim.eventually_const_lt cardinal
  have Mlim : Tendsto M atTop (𝓝 (d.T / Fintype.card J)) :=
    d.total.div Slim cardinal.ne'
  have link : ∀ᶠ t in atTop, ∀ i, q i t * Y i t = d.w i t * d.z i t := by
    filter_upwards [d.tail] with t ht
    intro i
    have hw : 0 < d.w i t := lt_of_lt_of_le zero_lt_one (ht.2.2 i).2.1
    have hW : 0 < W t := lt_of_lt_of_le zero_lt_one (ht.2.2 k).2.1
    dsimp [q,Y]
    field_simp
  have cent : ∀ᶠ t in atTop, ∀ i j, (∀ l, Y j t ≤ Y l t ∧ Y l t ≤ Y i t) →
       Y j t ≤ M t ∧ M t ≤ Y i t := by
    filter_upwards [link,Spos] with t ht hs
    intro i j hall
    unfold M
    rw [le_div_iff₀ hs, div_le_iff₀ hs]
    dsimp only [U,S]
    rw [Finset.mul_sum,Finset.mul_sum]
    constructor
    · apply Finset.sum_le_sum
      intro l _
      rw [← ht l, mul_comm (Y j t)]
      exact mul_le_mul_of_nonneg_left (hall l).1 (sq_nonneg _)
    · apply Finset.sum_le_sum
      intro l _
      rw [← ht l, mul_comm (Y i t)]
      exact mul_le_mul_of_nonneg_left (hall l).2 (sq_nonneg _)
  have hd : ∀ᶠ t in atTop, ∀ i,
       HasDerivAt (Y i) (P t - W t * (b i t * Y i t)) t := by
    filter_upwards [d.tail] with t ht
    intro i
    obtain ⟨_, hw, _, dw, dz, _⟩ := ht.2.2 i
    obtain ⟨_, hW, _, dW, _⟩ := ht.2.2 k
    exact transformed_derivative (zero_lt_one.trans_le hw) (zero_lt_one.trans_le hW) dW dw dz
  have diff (i : J) := synchronize Y b W P M d.kpos Wpos blim Mlim cent hd k i
  have sumlim : Tendsto (fun t => ∑ i, q i t * (Y k t - Y i t)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => (qlim i).mul (diff i))
  have lim := (sumlim.add d.total).div Slim cardinal.ne'
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [link,Spos,Wpos] with t ht hs hw
  have eq : (∑ i, q i t * (Y k t - Y i t)) = S t * Y k t - U t := by
    dsimp [S,U]
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_sub,ht i]
  change ((∑ i, q i t * (Y k t - Y i t)) + U t) / S t = _
  rw [eq,sub_add_cancel,mul_div_cancel_left₀ _ hs.ne']
  change W t ^ 2 * d.z k t / W t = W t * d.z k t
  have hW := zero_lt_one.trans_le hw
  field_simp


private theorem slope_limit {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hlim : Tendsto f' atTop (𝓝 a)) :
    Tendsto (fun t => f t / t) atTop (𝓝 a) := by
  have half (g g' : ℝ → ℝ) (u v : ℝ) (hu : u < v)
      (hg : ∀ᶠ t in atTop, HasDerivAt g (g' t) t)
      (hl : Tendsto g' atTop (𝓝 u)) : ∀ᶠ t in atTop, g t / t < v := by
    obtain ⟨b,hb,hv⟩ := exists_between hu
    have aux : ∃ K : ℝ, ∀ᶠ t in atTop, g t - b*t ≤ K := by
      apply upper (d := fun t => g' t - b)
      filter_upwards [hg,hl.eventually_lt_const hb] with t h h'
      refine ⟨?_,sub_nonpos.2 h'.le⟩
      simpa only [mul_one] using h.fun_sub ((hasDerivAt_id' t).const_mul b)
    obtain ⟨K,hK⟩ := aux
    have kl := (tendsto_id (x := atTop)).const_div_atTop K
    filter_upwards [hK,kl.eventually_lt_const (sub_pos.2 hv),eventually_gt_atTop 0] with t hk ht h
    rw [div_lt_iff₀ h]
    have h1 := (div_lt_iff₀ h).1 (show K / t < v - b from ht)
    linarith
  refine tendsto_order.2 ⟨?_,fun b hb => half f f' a b hb hd hlim⟩
  intro b hb
  have h : ∀ᶠ t in atTop, -f t / t < -b :=
    half (fun t => -f t) (fun t => -f' t) (-a) (-b) (neg_lt_neg hb)
      (hd.mono fun _ h => h.neg) hlim.neg
  simpa only [neg_div,neg_lt_neg_iff] using h

/-- The derivative of h³ converges. This gives the cubic rate for w
since w/h tends to one. -/
theorem cubic_rate (j : J) :
    Tendsto (fun t => d.w j t ^ 3 / t) atTop
      (𝓝 (3 * d.κ * d.T ^ 2 / (2 * (Fintype.card J : ℝ) ^ 2))) := by
  let u := fun t => 3 * d.A j t * ((d.w j t * d.z j t) ^ 2 - d.z j t ^ 4)
  have hd : ∀ᶠ t in atTop, HasDerivAt (fun s => d.h j s ^ 3) (u t) t := by
    filter_upwards [d.tail] with t ht
    obtain ⟨_,_,he,_,_,dh,_⟩ := ht.2.2 j
    convert! dh.fun_pow 3 using 1
    norm_num
    rw [he]
    dsimp [u]
    ring
  have hlim := ((d.Alim j).const_mul 3).mul
    (((product_limit d j).pow 2).sub ((d.zlim j).pow 4))
  have hratio : Tendsto (fun t => d.w j t / d.h j t) atTop (𝓝 1) := by
    have hz := ((d.zlim j).pow 2).const_add 1
    norm_num at hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
    · filter_upwards [d.tail] with t ht
      obtain ⟨hh,hw,he,_⟩ := ht.2.2 j
      rw [le_div_iff₀ (zero_lt_one.trans_le hh)]
      nlinarith [sq_nonneg (d.z j t)]
    · filter_upwards [d.tail] with t ht
      obtain ⟨hh,hw,he,_⟩ := ht.2.2 j
      rw [div_le_iff₀ (zero_lt_one.trans_le hh)]
      have h : d.h j t ≤ d.w j t := by nlinarith [sq_nonneg (d.z j t)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ d.w j t + d.h j t - 1 by linarith),
        mul_le_mul_of_nonneg_left hh (sq_nonneg (d.z j t))]
  have hfull := (hratio.pow 3).mul (slope_limit hd hlim)
  have hs : 1 ^ 3 * (3 * (d.κ / 2) * ((d.T / Fintype.card J)^2 - 0 ^ 4)) =
      3 * d.κ * d.T ^ 2 / (2 * (Fintype.card J : ℝ)^2) := by
    rw [div_pow]
    ring
  rw [hs] at hfull
  refine hfull.congr' ?_
  filter_upwards [d.tail] with t ht
  have hp : 0 < d.h j t := zero_lt_one.trans_le (ht.2.2 j).1
  field_simp


/-- The three conclusions for individual units in Theorem 1(ii), in
the original signs. The hypothesis relating Γ and κ is the value of
the limiting curvature at u* = β*/T. -/
theorem individual_rates {Γ : ℝ} (hΓ : |Γ| = d.κ * d.T ^ 2) (j : J) :
    Tendsto (fun t => Real.sign Γ * d.w j t /
      (Real.sign Γ * (3 * |Γ| * t / (2 * (Fintype.card J : ℝ) ^ 2)) ^ ((1:ℝ)/3)))
        atTop (𝓝 1) ∧
    Tendsto (fun t => Real.sign Γ * d.z j t) atTop (𝓝 0) ∧
    Tendsto (fun t => Real.sign Γ * d.w j t * (Real.sign Γ * d.z j t))
      atTop (𝓝 (d.T / Fintype.card J)) := by
  have hκ := d.kpos
  have ht := d.tpos
  have hp : Γ ≠ 0 := abs_pos.1 (hΓ.symm ▸ mul_pos hκ (sq_pos_of_pos ht))
  refine ⟨?_, by simpa using (d.zlim j).const_mul (Real.sign Γ), ?_⟩
  · let a := 3 * d.κ * d.T ^ 2 / (2 * (Fintype.card J : ℝ) ^ 2)
    have cardinal : 0 < (Fintype.card J : ℝ) :=
      Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)
    have ha : 0 < a := by dsimp [a]; positivity
    have hlim : Tendsto (fun t => d.w j t ^ 3 / t / a) atTop (𝓝 1) := by
      simpa only [div_self ha.ne'] using (show Tendsto (fun t => d.w j t ^ 3 / t)
        atTop (𝓝 a) from cubic_rate d j).div_const a
    have hroot := hlim.rpow_const (p := (1:ℝ)/3) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hroot
    refine hroot.congr' ?_
    filter_upwards [d.tail,eventually_gt_atTop 0] with t hf htp
    have hw : 0 < d.w j t := zero_lt_one.trans_le (hf.2.2 j).2.1
    have he : 3 * |Γ| * t / (2 * (Fintype.card J : ℝ)^2) = t*a := by
      dsimp [a]
      rw [hΓ]
      ring
    rw [he,mul_div_mul_left _ _ (mt Real.sign_eq_zero_iff.1 hp),div_div,
      Real.div_rpow (by positivity) (by positivity)]
    congr 1
    simpa only [Nat.cast_ofNat,one_div] using
      Real.pow_rpow_inv_natCast (n := 3) hw.le (by decide)
  · rcases Real.sign_apply_eq_of_ne_zero Γ hp with h|h <;>
      simpa [h] using product_limit d j

end Divergence.Rates
