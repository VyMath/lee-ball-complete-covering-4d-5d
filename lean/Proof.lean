module
import Solution

/-!
Umbrella verification entry point (`lake env lean Proof.lean`) printing the
exact types and axiom dependencies of all three Lean 4.37.1 theorems in `Solution`:
- `LeeCompleteCovering4.exists_complete_covering_4_1`: Positive non-vacuity control at `(4, 1)`.
- `LeeCompleteCovering4.no_complete_covering_4_2`:     No complete covering of `B^4(2)` in `Z^4`.
- `LeeCompleteCovering4.no_complete_covering_4_3`:     No complete covering of `B^4(3)` in `Z^4`.
-/
#check @LeeCompleteCovering4.exists_complete_covering_4_1
#check @LeeCompleteCovering4.no_complete_covering_4_2
#check @LeeCompleteCovering4.no_complete_covering_4_3
#print axioms LeeCompleteCovering4.exists_complete_covering_4_1
#print axioms LeeCompleteCovering4.no_complete_covering_4_2
#print axioms LeeCompleteCovering4.no_complete_covering_4_3
