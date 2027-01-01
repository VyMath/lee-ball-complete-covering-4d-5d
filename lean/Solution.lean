module

public import Core
public import Sanity_4_1
public import Proof_4_2
public import Proof_4_3

@[expose] public section

/-!
# Proved Solution

Re-exports the pure-`Init` Lean 4.37.1 machine-checked proofs of:
- `LeeCompleteCovering4.exists_complete_covering_4_1` (positive non-vacuity control at `r = 1`)
- `LeeCompleteCovering4.no_complete_covering_4_2` (nonexistence for `B^4(2)`)
- `LeeCompleteCovering4.no_complete_covering_4_3` (nonexistence for `B^4(3)`)

with exact type parity against `Challenge.lean`, zero `sorry`, zero `admit`,
zero `native_decide`, and only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

end
