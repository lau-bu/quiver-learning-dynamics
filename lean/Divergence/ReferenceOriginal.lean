import Divergence.ReferenceGram

/-! Returning from tangent and normal coordinates to the original
sample predictions. The projection is an orthogonal projection onto
the range of the derivative of the sampled map, and the objective
is the empirical half sum of squares. -/

open Filter Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Divergence.ReferenceOriginal
open ReferenceCoordinates ReferenceOrthogonal ReferenceRank ReferenceSection
  ReferenceNetwork ReferenceGeneric ReferenceField ReferenceLocal

variable {T X : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {N r : ℕ} {g : T → X → ℝ} {x : Inputs X N} {t : T} {a : Split N r}

def prediction (g : T → X → ℝ) (x : Inputs X N) (t : T) (w : State T) : E N :=
  embed N (coeff w • diff g x t (theta w))

def empirical (g : T → X → ℝ) (x : Inputs X N) (t : T) (y : V N) (w : State T) :=
  (∑ i, (coeff w * (g (theta w) (x i) - g t (x i)) - y i)^2)/2

/-- The span of the sampled parameter derivatives at the reference. -/
def space (g : T → X → ℝ) (x : Inputs X N) (t : T) : Submodule ℝ (E N) :=
  LinearMap.range ((embed N).toContinuousLinearMap.comp
    (fderiv ℝ (fun b => sample g N (x,b)) t)).toLinearMap

def fit (g : T → X → ℝ) (x : Inputs X N) (t : T) (y : V N) :=
  (space g x t).starProjection (embed N y)

theorem projection (ha : Regular (fun b => sample g N (x,b)) t r a) (y : V N) :
    ∃ v, a.z v = a.z y ∧ a.n v = 0 ∧ fit g x t y = embed N v ∧
      ‖fit g x t y - embed N y‖^2 = ‖a.n y‖^2 := by
  obtain ⟨v,hz,hn⟩ := a.split (a.z y) 0
  have he : fit g x t y = embed N v := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · obtain ⟨b,hb⟩ := (ha.ker _).mp hn
      exact ⟨b,congrArg (embed N) hb⟩
    · rintro _ ⟨b,rfl⟩
      let D := fderiv ℝ (fun u => sample g N (x,u)) t
      change ⟪embed N y - embed N v,embed N (D b)⟫ = 0
      have hb : a.n (D b) = 0 := (ha.ker _).mpr ⟨_,rfl⟩
      rw [← map_sub,ReferenceGram.pairing a,map_sub,hz,sub_self,hb,inner_zero_left,inner_zero_right,zero_add]
  refine ⟨v,hz,hn,he,?_⟩
  rw [he,← map_sub,← real_inner_self_eq_norm_sq,ReferenceGram.pairing a,map_sub,hz,sub_self,map_sub,hn,zero_sub,
    inner_zero_left,zero_add,inner_neg_left,inner_neg_right,neg_neg,real_inner_self_eq_norm_sq]

/-- The statement in the original model, with all parameters trained
and the regression labels in the original sample coordinates. -/
def Conclusion [CompleteSpace T] (g : T → X → ℝ) (x : Inputs X N) (t : T) (y : V N) :=
  let L := empirical g x t y
  let p := fit g x t y
  let m := ‖p - embed N y‖^2/2
  (∃ q, L q < m) ∧
  ∃ κ > (0:ℝ), ∃ U : Set (State T), IsOpen U ∧ U.Nonempty ∧
    ∀ b ∈ U, ∃ α : ℝ → State T,
      α 0 = b ∧ (∀ s, 0 ≤ s → HasDerivAt α (-_root_.gradient L (α s)) s) ∧
      Tendsto (fun s => L (α s)) atTop (𝓝 m) ∧
      Tendsto (fun s => prediction g x t (α s)) atTop (𝓝 p) ∧
      Tendsto (fun s => |coeff (α s)| / (3*κ*s)^((1:ℝ)/3)) atTop (𝓝 1)

theorem original [CompleteSpace T]
    (ha : Regular (fun b => sample g N (x,b)) t r a) (y : V N) (hk : k a y ≠ 0)
    (hb : Behavior (tangent g x t a) (normalPart g x t a) (a.z y) (a.n y) (k a y)) :
    Conclusion g x t y := by
  obtain ⟨v,hz,hn,hf,he⟩ := projection ha y
  have hl : ReferenceData.loss (tangent g x t a) (normalPart g x t a) (a.z y) (a.n y) =
      empirical g x t y := funext (empirical_loss g x t a y)
  unfold Behavior at hb
  rw [hl] at hb
  obtain ⟨h0,U,op,ne,h⟩ := hb
  unfold Conclusion
  dsimp only
  rw [he]
  refine ⟨h0,|k a y|,abs_pos.mpr hk,U,op,ne,?_⟩
  intro b hu
  obtain ⟨α,hb,sol,hL,hp,hs⟩ := h b hu
  refine ⟨α,hb,sol,hL,?_,hs⟩
  let w := fun s => coeff (α s) • diff g x t (theta (α s))
  have ht : Tendsto (fun s => a.z (w s)) atTop (𝓝 (a.z y)) := by
    simp only [w,map_smul]
    exact (continuous_fst.tendsto _).comp hp
  have hq : Tendsto (fun s => a.n (w s)) atTop (𝓝 0) := by
    simp only [w,map_smul]
    exact (continuous_snd.tendsto _).comp hp
  have h1 := (((ht.sub_const (a.z v)).norm.pow 2).add ((hq.sub_const (a.n v)).norm.pow 2)).sqrt
  rw [show Real.sqrt (‖a.z y - a.z v‖^2 + ‖(0:E (N-r)) - a.n v‖^2) = 0 by simp [hz,hn]] at h1
  rw [hf]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine h1.congr' (Eventually.of_forall fun s => ?_)
  change Real.sqrt (‖a.z (w s) - a.z v‖^2 + ‖a.n (w s) - a.n v‖^2) =
    ‖embed N (w s) - embed N v‖
  rw [← map_sub,← map_sub,← map_sub,a.orthogonal,
    ← show ‖embed N (w s-v)‖^2 = ∑ i, (w s-v) i ^ 2 from EuclideanSpace.real_norm_sq_eq _,
    Real.sqrt_sq (norm_nonneg _)]

end Divergence.ReferenceOriginal
