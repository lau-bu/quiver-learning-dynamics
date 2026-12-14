import Divergence.NumEnd
import BoolQRows

/-! Corollary 9 at the 7,544 fitting rows. See NumEnd.Conclusion for the
statement, BoolQ.recorded for the two rational starts, and BoolQRows.passed
for the single use of the Lean compiler in the numerical calculation. -/
namespace Divergence.BoolQRows

theorem corollary_nine : NumEnd.Conclusion fitting :=
  NumEnd.corollary fitting passed

#print axioms fitting
#print axioms corollary_nine
end Divergence.BoolQRows
