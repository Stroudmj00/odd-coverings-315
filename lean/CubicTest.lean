import GridCode
namespace Seven.Grid
set_option maxHeartbeats 0
theorem cubic_evaluation :
    cubicScan 1048576 (outer - 1048576) startC ≤ targetC := by native_decide
end Seven.Grid
#print axioms Seven.Grid.cubic_evaluation
