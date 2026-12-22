
import Dedekind.EtaFiniteArithmetic52_R1
import Mathlib.GroupTheory.Perm.Sign

/-!
# DEDEKINDLAB — TEST 52-R5

Paper I, Lemma 5.1.
Finite residue arithmetic supporting the
specialized Newman invariance proof.

This module establishes:

1. Exact mod-2 expansion of the genuine J sum.
2. Complementary parity of opposite residues.
3. Positive permutation sign for squares.

These are unconditional supporting lemmas.

The universal J-square parity identity is
NOT asserted here.

No new axioms or proof escapes.
-/

namespace FinalProof

/--
The genuine finite residue sum satisfies

J_d(t) mod 2 =
  (sum_r (r mod 2) *
    ((t*r mod d) mod 2)) mod 2.

This holds for every natural d and t.
-/
theorem J52_parity_expansion_R5
    (d t : ℕ) :
    J52_R1 d t % 2 =
      (∑ r ∈ Finset.range d,
        (r % 2) * (((t * r) % d) % 2)) % 2 := by

  unfold J52_R1

  calc
    (∑ r ∈ Finset.range d,
        r * ((t * r) % d)) % 2

        =
      (∑ r ∈ Finset.range d,
        (r * ((t * r) % d)) % 2) % 2 := by

          rw [Finset.sum_nat_mod]

    _ =
      (∑ r ∈ Finset.range d,
        ((r % 2) *
          (((t * r) % d) % 2)) % 2) % 2 := by

          -- Remove the common outer modulo.
          congr 1

          -- Now the goal is an equality of sums.
          apply Finset.sum_congr rfl

          intro r hr

          -- Exact modular multiplication identity.
          exact Nat.mul_mod
            r ((t * r) % d) 2

    _ =
      (∑ r ∈ Finset.range d,
        (r % 2) *
          (((t * r) % d) % 2)) % 2 := by

          rw [← Finset.sum_nat_mod]

/--
For odd d, opposite residues have
complementary parity.
-/
theorem opposite_residue_parity_R5
    (d r : ℕ)
    (hd : d % 2 = 1)
    (hr : r ≤ d) :
    (d - r) % 2 = 1 - r % 2 := by

  omega

/--
Every squared finite permutation has sign +1.

Uses Mathlib's actual permutation sign.
-/
theorem permutation_square_sign_R5
    {α : Type*}
    [Fintype α]
    [DecidableEq α]
    (σ : Equiv.Perm α) :
    Equiv.Perm.sign (σ * σ) = 1 := by

  simp [Equiv.Perm.sign_mul]

#print axioms FinalProof.J52_parity_expansion_R5
#print axioms FinalProof.opposite_residue_parity_R5
#print axioms FinalProof.permutation_square_sign_R5

#print FinalProof.J52_parity_expansion_R5
#print FinalProof.opposite_residue_parity_R5
#print FinalProof.permutation_square_sign_R5

end FinalProof
