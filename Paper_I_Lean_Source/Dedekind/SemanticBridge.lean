
import Dedekind.Definitions

namespace FinalProof

/-!
Dedekind.SemanticBridge

This module proves that the natural and
signed representations agree when their
numerator arguments are natural numbers.

It contains no assumption that the two
definitions are equal.
-/

theorem remainder_cast_bridge
    (r k : ℕ) :
    (r : ℤ) % (k : ℤ) =
      ((r % k : ℕ) : ℤ) := by
  exact (Int.natCast_emod r k).symm

theorem sawZ_nat_agrees
    (r k : ℕ) :
    sawZ (r : ℤ) k = sawNat r k := by

  unfold sawZ sawNat
  dsimp only

  rw [remainder_cast_bridge r k]

  simp only [
    Int.cast_natCast,
    Int.natCast_eq_zero
  ]

theorem dedekindZ_nat_agrees
    (h k : ℕ) :
    dedekindZ (h : ℤ) k =
      dedekindNat h k := by

  unfold dedekindZ dedekindNat

  apply Finset.sum_congr rfl
  intro r hr

  have hmul :
      (h : ℤ) * (r : ℤ) =
        ((h * r : ℕ) : ℤ) := by
    norm_cast

  rw [hmul]
  rw [sawZ_nat_agrees r k]
  rw [sawZ_nat_agrees (h * r) k]

end FinalProof
