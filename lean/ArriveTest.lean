import TransferData
import CloseCode
namespace Seven.Grid

set_option maxHeartbeats 0

theorem phase_evaluation : stageTest stage inputs = true := by native_decide
theorem jobs_evaluation : jobsOK = true := by native_decide

end Seven.Grid
#print axioms Seven.Grid.phase_evaluation
#print axioms Seven.Grid.jobs_evaluation
