import Divergence.BoxGrid

/-! The only compiler-assisted step in the new probability calculation.
All analytic enclosures are theorems in the kernel-only library. -/
namespace Divergence.BoxCheck

theorem bounds : BoxGrid.passed = true := by native_decide

#print axioms bounds
end Divergence.BoxCheck
