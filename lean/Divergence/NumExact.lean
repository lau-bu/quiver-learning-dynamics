import Divergence.NumCertificate
import Divergence.BoolQBounded

/-! Logical statement of Corollary 9 before specializing to a data file.
The cost, the two coordinate systems and all starts are explicit. -/
open Filter Topology Set
noncomputable section
namespace Divergence.NumExact
open Divergence.BoolQ Divergence.BoolQBoth Divergence.BoolQCompact
open Divergence.BoolQAngular Divergence.BoolQGradient
open Divergence.NumReal Divergence.NumCertificate Divergence.NumProfiles
open Divergence.BoolQEuclidean (E)

def inside (x : E) := box (x 0) (x 1) (x 2) ∨ tail (x 0) (x 1) (x 2)

def Euclidean (q : Profile) (c : Arc) (C : ℝ) := ∀ x : E, inside x →
  ∃ θ : ℝ → E, θ 0 = x ∧
  (∀ t ≥ (0:ℝ), HasDerivAt θ (-gradient (BoolQEuclidean.loss q C) (θ t)) t) ∧
  (∀ (γ : ℝ → E) (T : ℝ), γ 0 = x →
    (∀ r ∈ Icc 0 T, HasDerivAt γ (-gradient (BoolQEuclidean.loss q C) (γ r)) r) →
      EqOn θ γ (Icc 0 T)) ∧
  (∀ t ≥ 0, inside (θ t)) ∧
  (∃ s ≥ (0:ℝ), ∀ t ≥ s, tail (θ t 0) (θ t 1) (θ t 2)) ∧
  Tendsto (fun t => -θ t 2) atTop atBot ∧
  ∀ v, MapClusterPt v atTop (model ∘ θ) → Improves c C v

def Compact (c : Arc) (C : ℝ) :=
  (∀ z a w, init z a w → From c C z a w ∧
    ∀ θ α β d, BoolQCompact.Flow c C θ α β d → Starts z a w θ α β d → Crossing θ α β d) ∧
  From c C (1718481744673501/18014398509481984) (1533319597989313/2251799813685248)
    (6448872013598217/9007199254740992) ∧
  From c C (1250835146489039/281474976710656) (2162628076653577/1125899906842624)
    (5191295049013661/562949953421312)

/-- An arbitrary additive data constant does not affect either flow.
In the reconstruction it is the mean squared norm of the fitting rows. -/
theorem both (xs : Num.Rows) (ok : Num.check xs = true) (C : ℝ)
    (global : Global (arc xs ok) C) :
    Euclidean (profile xs ok) (arc xs ok) C ∧ Compact (arc xs ok) C := by
  let q := profile xs ok
  let c := arc xs ok
  have eq := compatible xs ok
  have hb := BoolQBounded.lower q c eq C (smooth_m xs).continuous
  have sm := BoolQBounded.smooth q C (smooth_M xs false)
  have dh : ∀ t, HasDerivAt c.m (2*c.b t) t := deriv_m xs
  have db : Continuous c.b := continuous_b xs
  obtain ⟨steps,starts⟩ := BoolQBoth.flows q c eq C (deriv_M xs false) dh db
    (NumCertificate.region xs ok) sm hb global
  constructor
  · intro x hx
    obtain ⟨θ,h0,f,huniq⟩ := PeriodicFlow.gradient_global sm hb x
    exact ⟨θ,h0,f,huniq,steps θ f (by rw [h0]; exact hx)⟩
  refine ⟨fun z a w h => ?_,starts⟩
  exact ⟨exists_crossing c h dh db global,
    fun _ _ _ _ sol start => BoolQCompact.crosses c h dh db sol start⟩

end Divergence.NumExact
