import Divergence.NumReal

/-! The two-layer reconstruction loss, computed on the original
feature rows. The child projects onto (sin θ, cos θ). After componentwise
tanh, the root projects onto (α sin θ, α cos θ, −β, d). -/
open Real
noncomputable section
namespace Divergence.NumLoss
open Num NumReal BoolQAngular

def constant (xs : Rows) :=
  mean xs (fun a => (X a)^2+(Y a)^2+(U a)^2+(V a)^2)

/-- The coefficient of the root projection, including the two features
fed directly to the second vertex. -/
def coefficient (a : Row) (θ α β d : ℝ) :=
  let v := component (X a) (Y a) θ
  α*sin θ*tanh (sin θ*v) + α*cos θ*tanh (cos θ*v) - β*U a + d*V a

/-- Squared reconstruction error averaged over the four coordinates. -/
def mse (a : Row) (θ α β d : ℝ) :=
  let s := coefficient a θ α β d
  ((X a - α*sin θ*s)^2 + (Y a - α*cos θ*s)^2 +
    (U a - (-β)*s)^2 + (V a - d*s)^2)/4

private theorem projection (x y u v s t α β d w : ℝ)
    (h : s^2+t^2 = 1) (unit : α^2+β^2+d^2 = 1) :
    (x-α*s*w)^2 + (y-α*t*w)^2 + (u-(-β)*w)^2 + (v-d*w)^2 =
    x^2+y^2+u^2+v^2 - (2*w*(α*(x*s+y*t)-β*u+d*v) - w^2) := by
  linear_combination w^2 * unit + α^2 * w^2 * h

private theorem reduce (l f u v α β d : ℝ) :
    2*(α*f-β*u+d*v)*(α*l-β*u+d*v) - (α*f-β*u+d*v)^2 =
    (l^2-(l-f)^2)*α^2 - 2*l*u*α*β + 2*l*v*α*d +
      u^2*β^2 - 2*u*v*β*d + v^2*d^2 := by ring

/-- Reduction on a single observation before any averaging. -/
theorem row (a : Row) (θ α β d : ℝ) (unit : α^2+β^2+d^2 = 1) :
    mse a θ α β d =
      ((X a)^2+(Y a)^2+(U a)^2+(V a)^2 -
       (ang (X a) (Y a) θ * α^2 +
         2*(-(X a*U a)*sin θ + -(Y a*U a)*cos θ)*α*β -
         2*(-(X a*V a)*sin θ + -(Y a*V a)*cos θ)*α*d +
         U a*U a*β^2 - 2*(U a*V a)*β*d + V a*V a*d^2))/4 := by
  let l := component (X a) (Y a) θ
  let f := sin θ*tanh (sin θ*l) + cos θ*tanh (cos θ*l)
  have e : coefficient a θ α β d = α*f - β*U a + d*V a := by
    unfold coefficient f l
    ring
  have m : ang (X a) (Y a) θ = l^2 - (l-f)^2 := by
    unfold ang f l
    ring
  unfold mse
  dsimp only
  rw [projection _ _ _ _ _ _ _ _ _ _ (sin_sq_add_cos_sq θ) unit,e,m]
  rw [reduce (X a*sin θ + Y a*cos θ) f (U a) (V a)]
  unfold l component
  ring

private def sum (xs : Rows) (f : Row → ℝ) := (xs.map f).sum

set_option maxHeartbeats 600000 in
private theorem total (xs : Rows) (θ α β d : ℝ) (unit : α^2+β^2+d^2 = 1) :
    sum xs (fun a => mse a θ α β d) =
      (sum xs (fun a => (X a)^2+(Y a)^2+(U a)^2+(V a)^2) -
       (sum xs (fun a => ang (X a) (Y a) θ) * α^2 +
         2*(-sum xs (fun a => X a*U a)*sin θ + -sum xs (fun a => Y a*U a)*cos θ)*α*β -
         2*(-sum xs (fun a => X a*V a)*sin θ + -sum xs (fun a => Y a*V a)*cos θ)*α*d +
         sum xs (fun a => U a*U a)*β^2 - 2*sum xs (fun a => U a*V a)*β*d +
         sum xs (fun a => V a*V a)*d^2))/4 := by
  unfold sum
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,row a θ α β d unit]
    ring

/-- The moment formula is exactly the empirical mean of the squared
reconstruction errors of the nonlinear quiver predictor. -/
theorem empirical (xs : Rows) (c : Arc)
    (hp : c.p = -NumReal.dot xs X U) (hu : c.u = -NumReal.dot xs X V)
    (hq : c.q = -NumReal.dot xs Y U) (hv : c.v = -NumReal.dot xs Y V)
    (hH : c.H = NumReal.dot xs U U) (hh : c.h = NumReal.dot xs U V)
    (hJ : c.J = NumReal.dot xs V V) (hm : c.m = m xs)
    (θ α β d : ℝ) (unit : α^2+β^2+d^2 = 1) :
    BoolQCompact.loss c (constant xs) θ α β d = mean xs (fun a => mse a θ α β d) := by
  unfold BoolQCompact.loss k g
  rw [hp,hu,hq,hv,hH,hh,hJ,hm]
  have h := total xs θ α β d unit
  unfold sum at h
  unfold constant m NumReal.dot mean
  rw [h]
  ring

end Divergence.NumLoss
