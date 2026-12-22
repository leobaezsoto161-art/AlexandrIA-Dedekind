
import Dedekind.Oddness
import Dedekind.SemanticBridge

namespace FinalProof

/-!
Dedekind.Integration

This module imports the two proof modules
and verifies their composition.

It demonstrates the transition from
independent formal experiments to a
reusable, dependency-checked Lean library.
-/

theorem dedekindZ_odd_on_nat
    (h k : ℕ) (hk : 0 < k) :
    dedekindZ (-(h : ℤ)) k =
      -dedekindNat h k := by

  calc
    dedekindZ (-(h : ℤ)) k
        = -dedekindZ (h : ℤ) k :=
            dedekindZ_odd (h : ℤ) k hk
    _ = -dedekindNat h k := by
          rw [dedekindZ_nat_agrees]

-- The integrated result uses only
-- imported, formally established facts.

#print axioms FinalProof.neg_remainder_formula
#print axioms FinalProof.sawZ_odd
#print axioms FinalProof.dedekindZ_odd
#print axioms FinalProof.remainder_cast_bridge
#print axioms FinalProof.sawZ_nat_agrees
#print axioms FinalProof.dedekindZ_nat_agrees
#print axioms FinalProof.dedekindZ_odd_on_nat

#print FinalProof.dedekindZ_odd_on_nat

end FinalProof
