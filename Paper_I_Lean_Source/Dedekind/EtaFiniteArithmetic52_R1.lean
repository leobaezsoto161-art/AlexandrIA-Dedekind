
import Dedekind.EtaConjugationBridge51

/-!
# DEDEKINDLAB — TEST 52-R1
## Finite arithmetic supporting Paper I, Lemma 5.1

The residue sum is

  J_d(t) = ∑_{r=1}^{d-1} r * (t*r mod d).

The zero term is included in the Finset definition,
since its contribution is zero.

This revision fixes the quotient-remainder identity
in the final theorem using Nat.mod_add_div.

The universal odd-modulus square-parity theorem
is not yet asserted in this module.

No new axioms or unproved assumptions.
-/

namespace FinalProof

/-- Actual finite residue sum. -/
def J52_R1 (d t : ℕ) : ℕ :=
  ∑ r ∈ Finset.range d, r * ((t * r) % d)

/--
The residue sum vanishes at t = 0.
-/
theorem J52_zero_R1 (d : ℕ) :
    J52_R1 d 0 = 0 := by
  simp [J52_R1]

/--
For t = 1, each r is its own least residue
because r < d throughout the summation.
-/
theorem J52_one_R1 (d : ℕ) :
    J52_R1 d 1 =
      ∑ r ∈ Finset.range d, r * r := by

  unfold J52_R1

  apply Finset.sum_congr rfl

  intro r hr

  have hrd : r < d :=
    Finset.mem_range.mp hr

  simp [Nat.mod_eq_of_lt hrd]

/--
Periodicity of the actual finite residue sum.

J_d(u + k*d) = J_d(u).
-/
theorem J52_periodic_R1
    (d u k : ℕ) :
    J52_R1 d (u + k * d) =
      J52_R1 d u := by

  unfold J52_R1

  apply Finset.sum_congr rfl

  intro r hr

  have hmod :
      ((u + k * d) * r) % d =
        (u * r) % d := by

    calc
      ((u + k * d) * r) % d
          = (u * r + (k * r) * d) % d := by
              congr 1
              ring

      _ = (u * r) % d := by
              simp

  rw [hmod]

/--
Canonical-remainder reduction:

J_d(u mod d) = J_d(u).

The proof uses Euclidean division directly.
-/
theorem J52_reduce_argument_R1
    (d u : ℕ) :
    J52_R1 d (u % d) =
      J52_R1 d u := by

  calc
    J52_R1 d (u % d)
        =
      J52_R1 d
        (u % d + (u / d) * d) := by

          exact
            (J52_periodic_R1
              d (u % d) (u / d)).symm

    _ = J52_R1 d u := by

          congr 1

          -- Corrected Test 52 step.
          -- Euclidean quotient-remainder identity.
          simpa [Nat.mul_comm] using
            (Nat.mod_add_div u d)

#print axioms J52_zero_R1
#print axioms J52_one_R1
#print axioms J52_periodic_R1
#print axioms J52_reduce_argument_R1

#print J52_reduce_argument_R1

end FinalProof
