import Divergence.ReferenceData

/-! From local smoothness to uniform bounds on a small closed product.
The reciprocal coordinate is s, the tangential prediction is z,
and the reference parameter is t₀. -/
open Filter Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceBox
open ReferenceData ReferenceField ReferenceRectangle

variable {T P Y : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

omit [InnerProductSpace ℝ T] [InnerProductSpace ℝ P] [CompleteSpace T] [CompleteSpace P] in
theorem small {t₀ : T} {z₀ : P} {U : T × ℝ × P → Prop}
    (h : ∀ᶠ r in 𝓝 (t₀, (0:ℝ),z₀), U r) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ (t : T) (s : ℝ) (z : P),
    ‖t-t₀‖^2 ≤ d^2 → s ∈ Icc 0 d → ‖z-z₀‖ ≤ d → U (t,s,z) := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  let d := min (r/2) 1
  have h1 : 0 < d := lt_min (by linarith) zero_lt_one
  have h2 : d < r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨d,h1,min_le_right _ _,fun t s z ht hs hz => hb ?_⟩
  rw [Prod.dist_eq,Prod.dist_eq,dist_eq_norm,dist_eq_norm,dist_eq_norm,sub_zero,
    Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact max_lt (by nlinarith) (max_lt (hs.2.trans_lt h2) (hz.trans_lt h2))

/-- An ordinary first and second derivative description of the
extended graph loss. No quantitative bounds occur in this interface. -/
structure Smooth (ε : ℝ) (Q : P → Y) (z₀ : P) (y : Y) where
  p : ℝ × P → P
  g : ℝ × P → ℝ
  A : ℝ × P → P →L[ℝ] P
  B : ℝ × P → P
  cg : ContinuousAt g (0,z₀)
  cp : ContinuousAt p (0,z₀)
  cA : ContinuousAt A (0,z₀)
  cB : ContinuousAt B (0,z₀)
  cn : ContinuousAt (normal ε Q) (0,z₀)
  p0 : ∀ᶠ z in 𝓝 z₀, p (0,z) = z-z₀
  A0 : A (0,z₀) = ContinuousLinearMap.id ℝ P
  jets : ∀ᶠ r in 𝓝 ((0:ℝ),z₀), ∃ j : Jet (G ε Q z₀ y) p r,
    j.g = g r ∧ j.B = B r ∧ j.A = A r

variable {ε : ℝ} {u : T → P} {h : T → Y} {Q : P → Y} {t₀ : T} {z₀ : P} {y : Y}

set_option maxHeartbeats 600000 in
theorem build (su : ContDiff ℝ 2 u) (sh : ContDiff ℝ 2 h) (sQ : ContDiffAt ℝ 2 Q 0)
    (hQ : Q 0 = 0) (dQ : fderiv ℝ Q 0 = 0)
    (sign : ε^2 = 1) (oriented : ε*coefficient Q z₀ y = |coefficient Q z₀ y|)
    (curved : coefficient Q z₀ y ≠ 0)
    (lift : P → T) (lift0 : lift 0 = t₀) (liftC : ContinuousAt lift 0)
    (liftU : ∀ᶠ v in 𝓝 (0:P), u (lift v) = v)
    (graph : h =ᶠ[𝓝 t₀] Q ∘ u)
    (b : Smooth ε Q z₀ y)
    (coercive : ∃ c > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ᶠ w in 𝓝 (t₀,(0:ℝ),z₀), ∀ q,
      let J := fderiv ℝ u w.1
      ‖J.adjoint q‖ ≤ K*‖q‖ ∧ ‖q‖^2 ≤ K*‖J.adjoint q‖^2 ∧
      2*c*‖q‖^2 ≤ ⟪q,b.A w.2 (J (J.adjoint q))⟫) :
    Nonempty (Data u h t₀ z₀ y Q) := by
  obtain ⟨c₀,hc₀,K₀,hK₀,ev⟩ := coercive
  obtain ⟨j,jg,_⟩ := b.jets.self_of_nhds
  have pos : 0 < b.g (0,z₀) := by
    rw [← jg,boundary j sign sQ hQ dQ,oriented]
    exact abs_pos.mpr curved
  let c := min c₀ (b.g (0,z₀)/2)
  have hc : 0 < c := lt_min hc₀ (by linarith)
  have hc' : c < b.g (0,z₀) := (min_le_right _ _).trans_lt (by linarith)
  let m (v : ℝ × P) := |b.g v| + ‖b.B v‖ + ‖b.A v v.2‖ + ‖v.2‖
  let K := K₀ + ‖t₀‖ + m (0,z₀) + 1
  have km : 0 ≤ m (0,z₀) := by unfold m; positivity
  have le : K₀ ≤ K := by unfold K; linarith [norm_nonneg t₀]
  have kt : ‖t₀‖ ≤ K := by unfold K; linarith
  have hK := hK₀.trans le
  have cm : ContinuousAt m ((0:ℝ),z₀) :=
    ((b.cg.abs.add b.cB.norm).add (b.cA.clm_apply continuousAt_snd).norm).add continuousAt_snd.norm
  have ml : m (0,z₀) < K := by unfold K; linarith [norm_nonneg t₀]
  have cs : ContinuousAt (fun v : ℝ × P => 2*K^2*v.1^4*(1+‖b.p v‖)) (0,z₀) :=
    (continuousAt_const.mul (continuousAt_fst.pow 4)).mul (continuousAt_const.add b.cp.norm)
  have ls : 2*K^2*(0:ℝ)^4*(1+‖b.p (0,z₀)‖) < c := by simpa using hc
  have sec : Tendsto (fun w : T × ℝ × P => w.2) (𝓝 (t₀,0,z₀)) (𝓝 (0,z₀)) :=
    continuousAt_snd
  have fst : Tendsto (fun w : T × ℝ × P => w.1) (𝓝 (t₀,0,z₀)) (𝓝 t₀) :=
    continuousAt_fst
  obtain ⟨d,hd,dh,s⟩ := small
    (ev.and ((fst.eventually graph.eventuallyEq_nhds).and (sec.eventually
      (b.jets.and ((b.cg.eventually (lt_mem_nhds hc')).and
      ((cm.eventually (gt_mem_nhds ml)).and ((cs.eventually (gt_mem_nhds ls)).and
      (continuousAt_snd.eventually b.p0))))))))
  refine ⟨⟨ε,sign,oriented,curved,su,sh,sQ,hQ,dQ,lift,lift0,liftC,liftU,d^2,d⁻¹,d,c,K,
    sq_pos_of_pos hd,(one_le_inv₀ hd).mpr dh,hd,dh,hc,hK,kt,?_,?_,b.p,b.g,?_,b.cg,b.cn,?_⟩⟩
  · nlinarith
  · exact fun t ht => (s t 0 z₀ ht (left_mem_Icc.mpr hd.le) (by simpa using hd.le)).2.1
  · exact fun z hz => (s t₀ 0 z (by simp [sq_nonneg]) (left_mem_Icc.mpr hd.le) hz).2.2.2.2.2.2
  intro a z ha hz
  rw [inv_inv] at ha
  obtain ⟨_,_,⟨i,ig,iB,iA⟩,g0,bm,sm,_⟩ := s t₀ a z (by simp [sq_nonneg]) ha hz
  change m (a,z) < K at bm
  unfold m at bm
  change |b.g (a,z)| + ‖b.B (a,z)‖ + ‖b.A (a,z) z‖ + ‖z‖ < K at bm
  have h := norm_nonneg (b.B (a,z))
  have r := norm_nonneg (b.A (a,z) z)
  have n := norm_nonneg z
  have v := abs_nonneg (b.g (a,z))
  refine ⟨i,ig,?_,?_,?_,?_,?_,sm.le,?_⟩
  · rw [ig]; exact g0.le
  · rw [ig]; linarith
  · rw [iB]; linarith
  · rw [iA]; linarith
  · linarith
  intro t ht q
  rw [iA]
  obtain ⟨e1,e2,e3⟩ := (s t a z ht ha hz).1 q
  exact ⟨e1.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)),
    e2.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _)),
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show c ≤ c₀ from min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)) e3⟩

end Divergence.ReferenceBox
