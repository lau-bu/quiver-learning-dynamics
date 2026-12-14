import Divergence.Num

/-! This optional module isolates the single compiler-assisted fact
used by the dataset-specific corollary. It is separate from the
kernel-only proof library. CheckRows.lean can also replay this same
integer calculation as an ordinary Lean program. -/
namespace Divergence.BoolQRows
open Divergence.Num

def fitting : Rows := parse (include_str "verification/boolq/rows.txt")

theorem passed : check fitting = true := by native_decide

#print axioms passed
end Divergence.BoolQRows
