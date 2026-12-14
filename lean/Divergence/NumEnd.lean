import Divergence.NumExact
import Divergence.NumLoss
import Divergence.BoolQGlobal

/-! Corollary 9 for the empirical objective. The only input is a successful
check on the actual rows. In particular there are no hypotheses about
the interval bounds, differentiation of the moments, or existence of flows. -/
noncomputable section
namespace Divergence.NumEnd
open BoolQAngular BoolQGradient BoolQCompact BoolQBoth NumExact
open NumReal NumProfiles NumCertificate
open Divergence.BoolQEuclidean (E)

def Conclusion (xs : Num.Rows) : Prop :=
  Verified xs ∧ ∃ (q : Profile) (c : Arc), Compatible c q ∧ intervals q ∧
    (∀ z a w, BoolQ.box z a w → 0.427 < Z q z a w) ∧
    (∀ θ α β d, α^2+β^2+d^2 = 1 →
      loss c (NumLoss.constant xs) θ α β d = mean xs (fun a => NumLoss.mse a θ α β d)) ∧
    (∀ x : E, let v := model x
      BoolQEuclidean.loss q (NumLoss.constant xs) x =
        mean xs (fun a => NumLoss.mse a v.1 v.2.1 v.2.2.1 v.2.2.2)) ∧
    Euclidean q c (NumLoss.constant xs) ∧ Compact c (NumLoss.constant xs)

theorem corollary (xs : Num.Rows) (ok : Num.check xs = true) : Conclusion xs := by
  have empirical := NumLoss.empirical xs (arc xs ok) rfl rfl rfl rfl rfl rfl rfl rfl
  have same := compatible xs ok
  have global := BoolQGlobal.complete (arc xs ok) (E := NumLoss.constant xs)
    (deriv_m xs) (smooth_m xs) (periodic xs)
  refine ⟨verify xs ok,profile xs ok,arc xs ok,same,region xs ok,(strict_region xs ok).2,empirical,?_,
    NumExact.both xs ok (NumLoss.constant xs) global⟩
  intro x
  exact (agrees _ _ same (NumLoss.constant xs) (x 0) (x 1) (x 2)).symm.trans
    (empirical _ _ _ _ (normalized (x 0) (x 1) (x 2)).2.2)

end Divergence.NumEnd
