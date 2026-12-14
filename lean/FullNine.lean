import GridTest
import ArriveTest
import ReserveTest
import NineReady

namespace Seven.Grid
theorem confirmed : Confirmed :=
  ⟨high_ok cubic_evaluation grid_evaluation, line_evaluation, phase_evaluation, jobs_evaluation,
    cap_evaluation⟩

theorem forces_nine : Forces 9 := nine confirmed
end Seven.Grid

#check Seven.Grid.forces_nine
#print axioms Seven.Grid.forces_nine
