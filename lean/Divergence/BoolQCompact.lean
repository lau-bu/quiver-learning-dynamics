import Divergence.BoolQAngularCross
import Divergence.BoolQClosureEnd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The compact BoolQ equations in the original normalized variables.
The angular weight is 1 + α² in the path metric. The root has ordinary
round metric. Differentiating the two ratios cancels the radial term
exactly. At the missing face we work in the original coordinates. -/

open Filter Topology Set Real
noncomputable section
namespace Divergence.BoolQCompact
open BoolQAngular BoolQAngularCross

variable (c : Arc)

/-- The three coordinates of Cr for the reflected root r = (α,β,d). -/
def first (θ α β d : ℝ) := c.m θ * α + k c θ * β - g c θ * d
def second (θ α β d : ℝ) := k c θ * α + c.H * β - c.h * d
def third (θ α β d : ℝ) := -(g c θ * α + c.h * β) + c.J * d
def radial (θ α β d : ℝ) :=
  α * first c θ α β d + β * second c θ α β d + d * third c θ α β d

def angular (θ α β d : ℝ) :=
  α * (c.b θ * α + dk c θ * β - dg c θ * d) / (2*(1+α^2))

/-- The component form of half the orthogonal projection of Cr, and
the normalized angular velocity for the weighted child circle. -/
def Projected (θ α β d : ℝ → ℝ) (t : ℝ) :=
  let u := θ t
  let a := α t
  let b := β t
  let r := d t
  let l := radial c u a b r
  HasDerivAt θ (angular c u a b r) t ∧
  HasDerivAt α ((first c u a b r - a*l)/2) t ∧
  HasDerivAt β ((second c u a b r - b*l)/2) t ∧
  HasDerivAt d ((third c u a b r - r*l)/2) t

variable {θ α β d : ℝ → ℝ} {t : ℝ}

/-- Passage from the actual metric weight to its expression in ratios. -/
theorem angle {u a b r : ℝ} (unit : a^2+b^2+r^2 = 1) (hr : 0 < r) :
    angular c u a b r = (a/r)*factor c u (a/r) (b/r) := by
  have eq : 1+2*(a/r)^2+(b/r)^2 = (1+a^2)/r^2 := by
    field_simp
    linarith only [unit]
  unfold angular factor
  rw [eq]
  have hp : 0 < 1+a^2 := by positivity
  field_simp

/-- The positive-chart differential equations follow by the quotient
rule. Only the angular identity requires the unit constraint. -/
theorem ratios (h : Projected c θ α β d t) (unit : α t ^ 2 + β t ^ 2 + d t ^ 2 = 1)
    (hr : 0 < d t) : solves c θ (fun u => α u/d u) (fun u => β u/d u) t := by
  obtain ⟨ht,ha,hb,hd⟩ := h
  refine ⟨?_,?_,?_⟩
  · rw [angle c unit hr] at ht
    exact ht
  · have h' := ha.div hd hr.ne'
    convert h' using 1 <;> try rfl
    unfold ds first third
    field_simp
    ring
  · have h' := hb.div hd hr.ne'
    convert h' using 1 <;> try rfl
    unfold dw second third
    field_simp
    ring

/-- The root equations at d = 0 contain no singular ratios. -/
theorem face (h : Projected c θ α β d t) (zero : d t = 0) :
    HasDerivAt d (-(g c (θ t) * α t + c.h * β t)/2) t ∧
    (β t = 0 → α t = 1 → HasDerivAt β (k c (θ t)/2) t) := by
  obtain ⟨_,_,hb,hd⟩ := h
  refine ⟨by simpa [third,zero] using hd,?_⟩
  intro e f
  simpa [second,zero,e,f] using hb

/-- A crossing has a strictly negative normal derivative and positive
second coordinate. It is followed immediately by negative d. -/
def Crossing (θ α β d : ℝ → ℝ) : Prop :=
  ∃ t > 0, d t = 0 ∧ (∀ u ∈ Ico 0 t, 0 < d u) ∧
    θ t ∈ Icc left right ∧ 0 ≤ α t ∧ 0 < β t ∧
    (∃ v < 0, HasDerivAt d v t) ∧ ∀ᶠ u in 𝓝[>] t, d u < 0

/-- The positive-chart argument is confined to the time interval
before contact. The global smooth flow itself is given on the spheres. -/
theorem projected_crossing {z a w : ℝ} (hi : BoolQ.init z a w)
    (cb : Continuous c.b)
    (unit : ∀ t, α t ^ 2 + β t ^ 2 + d t ^ 2 = 1)
    (flow : ∀ t, Projected c θ α β d t)
    (h0 : 0 < d 0) (hθ : θ 0 = arctan z)
    (ha : α 0 / d 0 = a * √(1+z^2)) (hb : β 0 / d 0 = w) :
    Crossing θ α β d :=
  BoolQAngularCross.crosses c hi cb
    (continuous_iff_continuousAt.mpr fun t => (flow t).1.continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (flow t).2.1.continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (flow t).2.2.1.continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (flow t).2.2.2.continuousAt)
    h0 hθ ha hb (fun t _ => ratios c (flow t) (unit t)) unit
    (fun t _ h => (face c (flow t) h).1)
    (fun t _ h => (face c (flow t) h).2)


/-- The additive constant E is the empirical squared norm of the data.
An ambient extension gives the differential on all tangent directions,
including at the face. -/
def loss (E u a b r : ℝ) :=
  (E - (c.m u * a^2 + 2*k c u*a*b - 2*g c u*a*r +
    c.H*b^2 - 2*c.h*b*r + c.J*r^2))/4

theorem quadratic (E u a b r : ℝ) :
    loss c E u a b r = (E-radial c u a b r)/4 := by
  unfold loss radial first second third
  ring

/-- A directional derivative in the ambient angle and three root
coordinates. For tangent directions it is intrinsic to the constraint. -/
def variation (E u a b r T A B D : ℝ) :=
  fun s => loss c E (u+s*T) (a+s*A) (b+s*B) (r+s*D)

private theorem dk_eq (u : ℝ) : HasDerivAt (k c) (dk c u) u := by
  have d := ((Real.hasDerivAt_sin u).const_mul c.p).fun_add
    ((Real.hasDerivAt_cos u).const_mul c.q)
  simpa only [k,dk,mul_neg,sub_eq_add_neg] using! d

private theorem dg_eq (u : ℝ) : HasDerivAt (g c) (dg c u) u := by
  have d := ((Real.hasDerivAt_sin u).const_mul c.u).fun_add
    ((Real.hasDerivAt_cos u).const_mul c.v)
  simpa only [g,dg,mul_neg,sub_eq_add_neg] using! d

private theorem linear (x y : ℝ) : HasDerivAt (fun s => x+s*y) y 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x

private theorem chain {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) (v : ℝ) :
    HasDerivAt (fun s => f (x+s*v)) (d*v) 0 := by
  exact (show HasDerivAt f d (x+0*v) from by simpa using h).comp 0 (linear x v)

set_option maxHeartbeats 500000 in
theorem differential (hm : ∀ u, HasDerivAt c.m (2*c.b u) u)
    (E u a b r T A B D : ℝ) :
    HasDerivAt (variation c E u a b r T A B D)
      (-(a*(c.b u*a+dk c u*b-dg c u*r)*T +
          first c u a b r*A + second c u a b r*B + third c u a b r*D)/2) 0 := by
  have da := linear a A
  have db := linear b B
  have dr := linear r D
  have d1 := (chain (hm u) T).mul (da.pow 2)
  have d2 := (((chain (dk_eq c u) T).const_mul 2).mul da).mul db
  have d3 := (((chain (dg_eq c u) T).const_mul 2).mul da).mul dr
  have d4 := (db.pow 2).const_mul c.H
  have d5 := (db.const_mul (2*c.h)).mul dr
  have d6 := (dr.pow 2).const_mul c.J
  have hh := ((((((d1.add d2).sub d3).add d4).sub d5).add d6).const_sub E).div_const 4
  convert hh using 1 <;> try rfl
  simp only [Pi.mul_apply,Pi.pow_apply,zero_mul,add_zero,
    first,second,third]
  ring


/-- Definition of a negative gradient trajectory in the path metric.
The root must have unit length. At each time, for every tangent direction
(T,A,B,D), the directional derivative is minus the metric pairing with
the velocity. The child circle carries weight 1+α² and the root weight 1. -/
structure Flow (E : ℝ) (θ α β d : ℝ → ℝ) : Prop where
  unit : ∀ t, α t ^ 2 + β t ^ 2 + d t ^ 2 = 1
  solve : ∀ t, ∃ i j l n, HasDerivAt θ i t ∧ HasDerivAt α j t ∧
    HasDerivAt β l t ∧ HasDerivAt d n t ∧
    ∀ T A B D, α t*A + β t*B + d t*D = 0 →
      HasDerivAt (variation c E (θ t) (α t) (β t) (d t) T A B D)
        (-((1+α t^2)*i*T + j*A + l*B + n*D)) 0

private theorem tangent (unit : ∀ t, α t ^ 2 + β t ^ 2 + d t ^ 2 = 1)
    {j l n : ℝ} (ha : HasDerivAt α j t) (hb : HasDerivAt β l t) (hd : HasDerivAt d n t) :
    α t*j + β t*l + d t*n = 0 := by
  have h := ((ha.pow 2).add (hb.pow 2)).add (hd.pow 2)
  have e : HasDerivAt (α^2 + β^2 + d^2) (0:ℝ) t := by
    rw [show α^2 + β^2 + d^2 = fun _ => (1:ℝ) from funext unit]
    exact hasDerivAt_const _ _
  have h' := h.unique e
  norm_num at h'
  linarith only [h']

private theorem projected_velocity {a b r F G H j l n : ℝ}
    (unit : a^2+b^2+r^2 = 1) (tan : a*j+b*l+r*n = 0)
    (test : ∀ A B D, a*A+b*B+r*D = 0 → 2*(j*A+l*B+n*D) = F*A+G*B+H*D) :
    let m := a*F+b*G+r*H
    j = (F-a*m)/2 ∧ l = (G-b*m)/2 ∧ n = (H-r*m)/2 := by
  intro m
  unfold m
  refine ⟨?_,?_,?_⟩
  · have h := test (1-a*a) (-a*b) (-a*r) (by linarith only [congrArg (fun x => a*x) unit])
    linarith only [h,congrArg (fun x => a*x) tan]
  · have h := test (-b*a) (1-b*b) (-b*r) (by linarith only [congrArg (fun x => b*x) unit])
    linarith only [h,congrArg (fun x => b*x) tan]
  · have h := test (-r*a) (-r*b) (1-r*r) (by linarith only [congrArg (fun x => r*x) unit])
    linarith only [h,congrArg (fun x => r*x) tan]

/-- No component formula is assumed. Testing the gradient identity on
the angle and three projected coordinate vectors recovers it. -/
theorem field (hm : ∀ u, HasDerivAt c.m (2*c.b u) u)
    {E : ℝ} (f : Flow c E θ α β d) (t : ℝ) : Projected c θ α β d t := by
  obtain ⟨i,j,l,n,hi,hj,hl,hn,test⟩ := f.solve t
  have pair (T A B D) (ht : α t*A + β t*B + d t*D = 0) :=
    (test T A B D ht).unique (differential c hm E (θ t) (α t) (β t) (d t) T A B D)
  have eq : i = angular c (θ t) (α t) (β t) (d t) := by
    unfold angular
    apply (eq_div_iff (by positivity : (2:ℝ)*(1+α t^2) ≠ 0)).mpr
    linarith only [pair 1 0 0 0 (by ring)]
  obtain ⟨ej,el,en⟩ := projected_velocity (F := first c (θ t) (α t) (β t) (d t))
    (G := second c (θ t) (α t) (β t) (d t))
    (H := third c (θ t) (α t) (β t) (d t)) (f.unit t)
    (tangent f.unit hj hl hn) (fun A B D hh => by linarith only [pair 0 A B D hh])
  rw [eq] at hi
  rw [ej] at hj
  rw [el] at hl
  rw [en] at hn
  exact ⟨hi,hj,hl,hn⟩


/-- The fixed chart maps (z,a,w) to a positive unit root. -/
def pivot (z a w : ℝ) := (√(BoolQField.den z a w))⁻¹

theorem normalized (z a w : ℝ) :
    let r := √(1+z^2)
    let p := pivot z a w
    0 < p ∧ p^2 * BoolQField.den z a w = 1 ∧
    (p*a*r)^2 + (p*w)^2 + p^2 = 1 := by
  intro r p
  have hp : 0 < BoolQField.den z a w := by unfold BoolQField.den; positivity
  have he : p^2 * BoolQField.den z a w = 1 := by
    unfold p pivot
    rw [inv_pow,sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨inv_pos.mpr (sqrt_pos.mpr hp),he,?_⟩
  rw [mul_pow,show r^2 = 1+z^2 from sq_sqrt (by positivity)]
  unfold BoolQField.den at he
  linarith only [he]

/-- The same moment functions, in the two parameterizations. -/
structure Compatible (q : BoolQGradient.Profile) : Prop where
  p : q.p = c.p
  x : q.x = c.q
  u : q.u = c.u
  y : q.y = c.v
  H : q.H = c.H
  h : q.h = c.h
  J : q.J = c.J
  m : ∀ z, q.M z = (1+z^2)*c.m (arctan z)

set_option maxHeartbeats 650000 in
/-- At every finite fixed-chart parameter, the compact and Euclidean
loss functions evaluate to the same value after normalization. -/
theorem agrees (q : BoolQGradient.Profile) (same : Compatible c q) (E z a w : ℝ) :
    let r := √(1+z^2)
    let p := pivot z a w
    loss c E (arctan z) (p*a*r) (p*w) p = BoolQLoss.loss q E z a w := by
  intro r p
  have hp : 0 < BoolQField.den z a w := by unfold BoolQField.den; positivity
  have hr : 0 < r := by unfold r; positivity
  have e : r^2 = 1 + z^2 := sq_sqrt (by positivity)
  have h1 : r * k c (arctan z) = c.p*z+c.q := by
    unfold k
    rw [sin_arctan,cos_arctan,one_div]
    change r * (c.p*(z/r) + c.q*r⁻¹) = _
    field_simp
  have h2 : r * g c (arctan z) = c.u*z+c.v := by
    unfold g
    rw [sin_arctan,cos_arctan,one_div]
    change r * (c.u*(z/r) + c.v*r⁻¹) = _
    field_simp
  have he : BoolQGradient.num q z a w / BoolQField.den z a w =
      p^2 * BoolQGradient.num q z a w := by
    rw [div_eq_iff hp.ne']
    linarith only [congrArg (fun s => s * BoolQGradient.num q z a w)
      (show p^2 * BoolQField.den z a w = 1 from (normalized z a w).2.1)]
  unfold BoolQLoss.loss loss
  rw [he]
  unfold BoolQGradient.num
  rw [same.m,same.p,same.x,same.u,same.y,same.H,same.h,same.J,← e,← h1,← h2]
  ring

/-- Initial conditions obtained by normalizing the exact weights. -/
def Starts (z a w : ℝ) (θ α β d : ℝ → ℝ) :=
  θ 0 = arctan z ∧ α 0 = pivot z a w*a*√(1+z^2) ∧
  β 0 = pivot z a w*w ∧ d 0 = pivot z a w

/-- The global metric gradient flow is the only trajectory input.
The compact crossing theorem derives the component equations,
the corridor and the transverse direction at first contact. -/
theorem crosses {z a w E : ℝ} (hi : BoolQ.init z a w)
    (hm : ∀ u, HasDerivAt c.m (2*c.b u) u) (cb : Continuous c.b)
    (f : Flow c E θ α β d) (start : Starts z a w θ α β d) : Crossing θ α β d := by
  obtain ⟨ht,ha,hb,hd⟩ := start
  have hp := (normalized z a w).1
  refine projected_crossing c hi cb f.unit (field c hm f)
    (by rw [hd]; exact hp) ht ?_ ?_
  · rw [ha,hd]
    field_simp
  · rw [hb,hd]
    field_simp

/-- Standard global existence on the compact manifold, expressed
in a continuous angle lift and the original normalized root. -/
def Global (E : ℝ) :=
  ∀ u a b r, a^2+b^2+r^2 = 1 → ∃ θ α β d,
    Flow c E θ α β d ∧ θ 0 = u ∧ α 0 = a ∧ β 0 = b ∧ d 0 = r

def From (E z a w : ℝ) := ∃ θ α β d,
    Flow c E θ α β d ∧ Starts z a w θ α β d ∧ Crossing θ α β d

theorem exists_crossing {z a w E : ℝ} (hi : BoolQ.init z a w)
    (hm : ∀ u, HasDerivAt c.m (2*c.b u) u) (cb : Continuous c.b)
    (global : Global c E) : From c E z a w := by
  obtain ⟨θ,α,β,d,f,init⟩ := global (arctan z) _ _ _ (normalized z a w).2.2
  exact ⟨θ,α,β,d,f,init,crosses c hi hm cb f init⟩

/-- Start 16 and the saved checkpoint, with their exact binary64
coordinates. The finite-time conclusion applies to both. -/
theorem recorded {E : ℝ} (hm : ∀ u, HasDerivAt c.m (2*c.b u) u) (cb : Continuous c.b)
    (global : Global c E) :
    From c E (1718481744673501/18014398509481984) (1533319597989313/2251799813685248)
      (6448872013598217/9007199254740992) ∧
    From c E (1250835146489039/281474976710656) (2162628076653577/1125899906842624)
      (5191295049013661/562949953421312) :=
  ⟨exists_crossing c BoolQ.recorded.1.2 hm cb global,
    exists_crossing c BoolQ.recorded.2.2 hm cb global⟩


/-- Fixing the child leaves a quadratic in the normalized root,
with arbitrary values M,K,G of the angular moment functions. -/
def rootLoss (q : BoolQGradient.Profile) (E M K G a b r : ℝ) :=
  (E - (M*a^2 + 2*K*a*b - 2*G*a*r + q.H*b^2 - 2*q.h*b*r + q.J*r^2))/4

theorem root_eq (q : BoolQGradient.Profile) (same : Compatible c q) (E u a b r : ℝ) :
    rootLoss q E (c.m u) (k c u) (g c u) a b r = loss c E u a b r := by
  unfold rootLoss loss
  rw [same.H,same.h,same.J]

private theorem normal_formula (q : BoolQGradient.Profile) (E M K G a b : ℝ) :
    HasDerivAt (fun t => rootLoss q E M K G (a*cos t) (b*cos t) (-sin t))
      (-(G * a + q.h * b)/2) 0 := by
  have ha : HasDerivAt (fun t => a*cos t) 0 0 := by
    simpa using! (Real.hasDerivAt_cos 0).const_mul a
  have hb : HasDerivAt (fun t => b*cos t) 0 0 := by
    simpa using! (Real.hasDerivAt_cos 0).const_mul b
  have hd : HasDerivAt (fun t => -sin t) (-1) 0 := by
    simpa using! (Real.hasDerivAt_sin 0).neg
  have d1 := (ha.pow 2).const_mul (M)
  have d2 := (ha.const_mul (2*K)).mul hb
  have d3 := (ha.const_mul (2*G)).mul hd
  have d4 := (hb.pow 2).const_mul q.H
  have d5 := (hb.const_mul (2*q.h)).mul hd
  have d6 := (hd.pow 2).const_mul q.J
  have hh := ((((((d1.add d2).sub d3).add d4).sub d5).add d6).const_sub E).div_const 4
  convert hh using 1 <;> try rfl
  simp only [sin_zero,cos_zero]
  ring

/-- Follow the unit-speed great circle into decreasing d at the
missing face. The normal component D of the negative gradient is
exactly the loss derivative along this great circle. -/
theorem normal_derivative (q : BoolQGradient.Profile)
    (E M K G a b : ℝ) (unit : a^2+b^2 = 1) :
    let D := BoolQRoot.D q (M) (K) (G) a b 0
    (∀ t, (a*cos t)^2 + (b*cos t)^2 + (-sin t)^2 = 1) ∧
    (∀ t, (-a*sin t)^2 + (-b*sin t)^2 + (-cos t)^2 = 1) ∧
    HasDerivAt (fun t => a*cos t) 0 0 ∧
    HasDerivAt (fun t => b*cos t) 0 0 ∧
    HasDerivAt (fun t => -sin t) (-1) 0 ∧
    HasDerivAt (fun t => rootLoss q E M K G (a*cos t) (b*cos t) (-sin t)) D 0 ∧
    D = -(G * a + q.h * b)/2 := by
  intro D
  have e : D = -(G * a + q.h * b)/2 := by
    unfold D BoolQRoot.D
    rw [unit]
    ring
  refine ⟨?_,?_,?_,?_,?_,e.symm ▸ normal_formula q E M K G a b,e⟩
  · intro t
    linarith only [Real.sin_sq_add_cos_sq t,congrArg (fun s => s*cos t^2) unit]
  · intro t
    linarith only [Real.sin_sq_add_cos_sq t,congrArg (fun s => s*sin t^2) unit]
  · simpa using! (Real.hasDerivAt_cos 0).const_mul a
  · simpa using! (Real.hasDerivAt_cos 0).const_mul b
  · simpa using! (Real.hasDerivAt_sin 0).neg



/-- The normal derivative identified at each possible face limit in
the Euclidean closure is bounded above by −0.095. Thus the great circle
strictly lowers the loss on a whole positive interval. -/
theorem closure_derivative (q : BoolQGradient.Profile) (E : ℝ) (x : BoolQClosure.K)
    (hx : BoolQClosure.d x = 0) :
    let L := fun t => rootLoss q E (BoolQClosure.m x) (BoolQClosure.k x) (BoolQClosure.g x)
      (BoolQClosure.α x * cos t) (BoolQClosure.β x * cos t) (-sin t)
    HasDerivAt L (BoolQClosureEnd.D q x) 0 ∧ BoolQClosureEnd.D q x ≤ -0.095 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), L t < L 0 := by
  intro L
  obtain ⟨_,_,_,unit,_⟩ := BoolQClosure.bounds x
  rw [hx] at unit
  have h : BoolQClosure.α x ^ 2 + BoolQClosure.β x ^ 2 = 1 := by simpa using unit
  have hd : HasDerivAt L (BoolQClosureEnd.D q x) 0 := by
    unfold BoolQClosureEnd.D
    rw [hx]
    exact (normal_derivative q E _ _ _ _ _ h).2.2.2.2.2.1
  have hb := (BoolQEnd.normal (BoolQClosureEnd.signs q x)).2.1 hx
  refine ⟨hd,hb,?_⟩
  have hn : BoolQClosureEnd.D q x < 0 := by linarith
  filter_upwards [self_mem_nhdsWithin,
    (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually_lt_const hn] with t ht hg
  rw [slope_def_field,sub_zero] at hg
  exact sub_neg.mp ((div_neg_iff.mp hg).resolve_left (fun h => (show 0 < t from ht).not_ge h.2.le)).1

end Divergence.BoolQCompact
