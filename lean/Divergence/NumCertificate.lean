import Divergence.NumRegion
import Divergence.NumCharts
import Divergence.NumUpper

/-! Turning a successful integer computation into the real-valued
hypotheses of the BoolQ corollary. There is no data-specific hypothesis
other than the Boolean check on the list of rows. -/
open Set
noncomputable section
namespace Divergence.NumCertificate
open Divergence.NumReal Divergence.NumSound Divergence.NumProfiles
open Divergence.BoolQAngular Divergence.BoolQGradient

variable (xs : Num.Rows)

structure Verified (xs : Num.Rows) : Prop where
  count : xs.length = 7544
  const : BoolQField.Constants (-(dot xs X U)) (-(dot xs X V)) (-(dot xs Y U)) (-(dot xs Y V))
    (dot xs U U) (dot xs U V) (dot xs V V)
  upper : ∀ z ≥ 0.70, M xs false z ≤ 1.32*(1+z^2)
  atM : 1.16896769 ≤ M xs false 0.70 ∧ M xs false 0.70 ≤ 1.16896770
  atP : 0.84435394 ≤ P xs false 0.70 ∧ P xs false 0.70 ≤ 0.84435395
  box : Num.onGrid (Num.milli 90) (Num.milli 700) 128
    (Num.boxTest xs (Num.coeff xs)) = true
  high : ∀ θ, m xs θ < 1.32
  low : ∀ θ ∈ Icc left right, 0.55 < m xs θ
  bl : 0.080 < b xs left
  br : b xs right < -0.270

theorem verify (ok : Num.check xs = true) : Verified xs := by
  simp only [Num.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨cnt,cn⟩,cov⟩,ta⟩,lt⟩,rt⟩,bo⟩,a1⟩,a2⟩ := ok
  have hn : 0 < xs.length := by omega
  have a := NumFaces.decimal 90 0.09 (by norm_num)
  have b0 : Fits (Num.number (-1)) (-1) := by simpa using NumSound.number (-1)
  have e := NumCharts.endpoints xs (NumRegion.endpoint hn a lt) (NumRegion.endpoint hn b0 rt)
  have f := NumCharts.lower xs (NumRegion.arc hn a one (by decide) a1)
    (NumRegion.arc hn b0 one (by decide) a2)
  have t := NumCoefficients.atPivot hn ta
  exact ⟨cnt,NumCoefficients.constants (NumCoefficients.coeff hn) cn,
    NumCoefficients.top hn cov,t.1,t.2,bo,NumUpper.upper hn cov,f,e.1,e.2⟩

variable (ok : Num.check xs = true)

def profile (ok : Num.check xs = true) : Profile where
  p := -dot xs X U
  u := -dot xs X V
  x := -dot xs Y U
  y := -dot xs Y V
  H := dot xs U U
  h := dot xs U V
  J := dot xs V V
  M := M xs false
  P := P xs false
  c := (verify xs ok).const
  cm := (smooth_M xs false).continuous
  cp := (smooth_P xs false).continuous
  top := (verify xs ok).upper
  atM := (verify xs ok).atM
  atP := (verify xs ok).atP

def arc (ok : Num.check xs = true) : Arc where
  p := -dot xs X U
  u := -dot xs X V
  q := -dot xs Y U
  v := -dot xs Y V
  H := dot xs U U
  h := dot xs U V
  J := dot xs V V
  m := m xs
  b := b xs
  hp := (verify xs ok).const.p1
  hq := (verify xs ok).const.p2
  hu := (verify xs ok).const.u1
  hv := (verify xs ok).const.u2
  hH := (verify xs ok).const.first
  hh := (verify xs ok).const.cross
  hJ := (verify xs ok).const.last
  low := (verify xs ok).low
  bl := (verify xs ok).bl
  br := (verify xs ok).br

theorem compatible : BoolQCompact.Compatible (arc xs ok) (profile xs ok) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,NumCharts.chart xs⟩

theorem strict_region : intervals (profile xs ok) ∧
    (∀ z a w, BoolQ.box z a w → 0.427 < Z (profile xs ok) z a w) := by
  have ns := (verify xs ok).count
  have hn : 0 < xs.length := by omega
  exact NumRegion.region hn (NumCoefficients.coeff hn) rfl rfl (verify xs ok).box

theorem region : intervals (profile xs ok) := (strict_region xs ok).1

end Divergence.NumCertificate
