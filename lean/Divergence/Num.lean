import Std

/-! Fixed-point interval computation for the four-coordinate reconstruction.
A pair (l,h) represents [l/S,h/S]. All operations use unbounded integers.
NumSound and NumExp prove the enclosures for arbitrary real arguments. -/
namespace Divergence.Num

def S : Int := 2^100
def N : Int := 2^48

structure I where
  l : Int
  h : Int
deriving Repr

def up (x d : Int) := -((-x)/d)
def point (v : Int) : I := ⟨v,v⟩
def number (n : Int) := point (n*S)
def ratio (n d : Int) : I := ⟨n*S/d, up (n*S) d⟩
def milli (n : Int) := ratio n 1000

def plus (a b : I) : I := ⟨a.l+b.l,a.h+b.h⟩
def minus (a b : I) : I := ⟨a.l-b.h,a.h-b.l⟩
def times (a b : I) : I :=
  let x := a.l*b.l
  let y := a.l*b.h
  let z := a.h*b.l
  let w := a.h*b.h
  ⟨(min (min x y) (min z w))/S, up (max (max x y) (max z w)) S⟩

instance : Add I := ⟨plus⟩
instance : Sub I := ⟨minus⟩
instance : Mul I := ⟨times⟩

def recip (a : I) : I := ⟨S*S/a.h, up (S*S) a.l⟩
def divN (a : I) (n : Nat) : I := ⟨a.l/n, up a.h n⟩
def span (a b : I) : I := ⟨a.l,b.h⟩
def enclosed (a : I) (l h d : Int) : Bool := decide (l*S ≤ d*a.l ∧ d*a.h ≤ h*S)
def above (a : I) (n : Int) : Bool := decide (n*S < 1000*a.l)
def below (a : I) (n : Int) : Bool := decide (1000*a.h < n*S)
def pos (a : I) : Bool := decide (0 < a.l)

/-- Repeated squaring with rounding toward minus infinity. -/
def squarings : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => squarings n ((x*x) >>> 100)

def lowerExp (z : Int) : Int := squarings 48 (S + (2*z)/N).toNat
def lowerTanh (z : Int) :=
  let e := lowerExp z
  ((e-S)*S)/(e+S)
def th (a : I) : I := ⟨lowerTanh a.l,-lowerTanh (-a.h)⟩

abbrev Row := Int × Int × Int × Int
abbrev Rows := List Row
def one := number 1
def two := number 2
def r (z : I) := one+z*z

/-- First and second components enclose M and half of its derivative. -/
def pair (z inv x y : I) : I × I :=
  let Y := z*x+y
  let t := Y*inv
  let f := th (z*t)
  let g := th t
  let E := Y-z*f-g
  let dt := (x-two*z*t)*inv
  let dE := x-f-z*(one-f*f)*(t+z*dt)-(one-g*g)*dt
  (Y*Y-E*E,Y*x-E*dE)

def inputs (swap : Bool) (a : Row) : I × I :=
  if swap then (point a.2.1,point a.1) else (point a.1,point a.2.1)

def sums (xs : Rows) (f : Row → I × I) : I × I :=
  xs.foldl (fun b x => let y := f x; (b.1+y.1,b.2+y.2)) (number 0,number 0)

def moments (xs : Rows) (swap : Bool) (z : I) : I × I :=
  let inv := recip (r z)
  let v := sums xs fun a => let p := inputs swap a; pair z inv p.1 p.2
  (divN v.1 xs.length,divN v.2 xs.length)

def dot (xs : Rows) (a b : Row → Int) :=
  divN (xs.foldl (fun s u => s+point (a u)*point (b u)) (number 0)) xs.length

structure Coef where
  p : I
  u : I
  x : I
  y : I
  H : I
  h : I
  J : I
deriving Repr

def coeff (xs : Rows) : Coef :=
  let a := fun x : Row => x.1
  let b := fun x : Row => x.2.1
  let f := fun x : Row => x.2.2.1
  let g := fun x : Row => x.2.2.2
  ⟨number 0-dot xs a f,number 0-dot xs a g,number 0-dot xs b f,number 0-dot xs b g,
    dot xs f f,dot xs f g,dot xs g g⟩

def constants (q : Coef) :=
  enclosed q.p 511628 511630 1000000 && enclosed q.u 199888 199890 1000000 &&
  enclosed q.x 54737 54739 1000000 && enclosed q.y 196771 196773 1000000 &&
  enclosed q.H 1176093 1176095 1000000 && enclosed q.h 470550 470552 1000000 &&
  enclosed q.J 907433 907435 1000000

def covariance (xs : Rows) :=
  let a := fun x : Row => x.1
  let b := fun x : Row => x.2.1
  below (dot xs a a) 1294 && below (dot xs b b) 1294 && enclosed (dot xs a b) (-24) 24 1000

def cell (l h : I) (n i : Nat) :=
  l+(h-l)*span (ratio i n) (ratio (i+1 : Nat) n)

def segment (l h t : I) := l+(h-l)*t

def num (q : Coef) (z M a w : I) :=
  M*a*a+two*a*((q.p*z+q.x)*w-(q.u*z+q.y))+q.H*w*w-two*q.h*w+q.J

def den (z a w : I) := one+a*a*r z+w*w
def Z (q : Coef) (z M P a w : I) :=
  (P*a+(q.p*w-q.u))*den z a w-z*a*num q z M a w
def A (q : Coef) (z M a w : I) :=
  (M*a+(q.p*z+q.x)*w-(q.u*z+q.y))*den z a w-r z*a*num q z M a w
def W (q : Coef) (z M a w : I) :=
  ((q.p*z+q.x)*a+q.H*w-q.h)*den z a w-w*num q z M a w

def cubic (q : Coef) (z M P a w : I) :=
  let c3 := r z*P-z*M
  let c2 := r z*(q.p*w-q.u)-two*z*((q.p*z+q.x)*w-(q.u*z+q.y))
  let c1 := (P-z*q.H)*w*w+two*z*q.h*w+P-z*q.J
  let c0 := (q.p*w-q.u)*(w*w+one)
  c3*a*a*a+c2*a*a+c1*a+c0

def sides (q : Coef) (z M P t : I) :=
  let b := milli 740-milli 700*z
  let u := milli 640+milli 750*z
  let l := milli 665+milli 480*z
  let h := milli 610+milli 2200*z
  let a := segment b u t
  let w := segment l h t
  above (A q z M b w+milli 700*b*Z q z M P b w) 37 &&
  above (milli 750*u*Z q z M P u w-A q z M u w) 354 &&
  above (W q z M a l-milli 480*a*Z q z M P a l) 33 &&
  above (milli 2200*a*Z q z M P a h-W q z M a h) 419 &&
  above (cubic q z M P (span b u) w) 427

def onGrid (l h : I) (n : Nat) (test : I → Bool) :=
  (List.range n).all fun i => test (cell l h n i)

def boxTest (xs : Rows) (q : Coef) (z : I) :=
  let m := moments xs false z
  pos (r z) && onGrid (number 0) one 128 (sides q z m.1 m.2)

def angular (xs : Rows) (swap : Bool) (z : I) :=
  let m := moments xs swap z
  pos (r z) && above (m.1*recip (r z)) 550

def endpoint (xs : Rows) (swap : Bool) (z : I) :=
  let m := moments xs swap z
  let d := m.2 - z*(m.1*recip (r z))
  pos (r z) && above d (if swap then 270 else 80)

def tail (xs : Rows) :=
  let m := moments xs false (milli 700)
  pos (r (milli 700)) &&
  enclosed m.1 116896769 116896770 100000000 &&
  enclosed m.2 84435394 84435395 100000000

def check (xs : Rows) : Bool :=
  let q := coeff xs
  decide (xs.length = 7544) && constants q && covariance xs && tail xs &&
  endpoint xs false (milli 90) && endpoint xs true (number (-1)) &&
  onGrid (milli 90) (milli 700) 128 (boxTest xs q) &&
  onGrid (milli 90) one 128 (angular xs false) &&
  onGrid (number (-1)) one 32 (angular xs true)

def parse (s : String) : Rows :=
  s.trimAscii.toString.splitOn "\n" |>.filterMap fun line =>
    match line.trimAscii.toString.splitOn " " with
    | [a,b,c,d] => some (a.toInt!, b.toInt!, c.toInt!, d.toInt!)
    | _ => none

end Divergence.Num
