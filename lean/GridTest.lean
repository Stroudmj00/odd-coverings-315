import CubicTest
import GridFill

set_option maxHeartbeats 0
namespace Seven.Grid

theorem grid_evaluation : checkJoin runThin runThick caps = true := by native_decide

theorem line_evaluation : lines thick caps = true := by native_decide

theorem exact211 {b H : Nat} (hp : 0 < H) (screen : Tower.Screen b 211) :
    ∃ xs, Convex.Needed b H xs ∧ Holds thick caps (Convex.diag xs) ∧
      Lower thick caps (Convex.diag xs) :=
  fill (high_ok cubic_evaluation grid_evaluation H b hp screen) line_evaluation

end Seven.Grid
#print axioms Seven.Grid.exact211
