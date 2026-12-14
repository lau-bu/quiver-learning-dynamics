import Divergence.BoxPaperGrid

/-! The arithmetic of the 4,096 cells in Appendix E.3. The earlier
8,192-strip calculation in BoxCheck is a separate check. -/
namespace Divergence.PaperCheck

theorem bounds : BoxPaperGrid.passed = true := by native_decide

#print axioms bounds
end Divergence.PaperCheck
