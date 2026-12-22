
import Dedekind.SignedResidues

namespace FinalProof

/-!
TEST 11B — SIGNED INVERSION AND MATRIX CANCELLATION

All Dedekind sums use the existing canonical
definitions from Dedekind.Definitions.

We use:

  dedekindNat_inversion
  dedekindZ_signed_to_nat
  dedekindZ_odd

These are previously verified theorems.

The aim is to prove a universal signed
inversion theorem and then derive matrix
cancellation without symmetry assumptions.
-/

-- ============================================================
-- LEMMA 1: NATURAL REPRESENTATIVES OF SIGNED RESIDUES
--
-- If x*y = 1 modulo k, the natural-number
-- representatives of x and y also multiply
-- to 1 modulo k.
-- ============================================================

theorem signed_inverse_residue
    (x y : ℤ) (k : ℕ)
    (hk : 0 < k)
    (hxy :
      (x * y) % (k : ℤ) =
        (1 : ℤ) % (k : ℤ)) :

    ((x % (k : ℤ)).toNat *
       (y % (k : ℤ)).toNat) % k =
      1 % k := by

  let rx : ℕ := (x % (k : ℤ)).toNat
  let ry : ℕ := (y % (k : ℤ)).toNat

  have hkZ : (0 : ℤ) < (k : ℤ) := by
    exact_mod_cast hk

  have hxnonneg : 0 ≤ x % (k : ℤ) :=
    Int.emod_nonneg x (by omega)

  have hynonneg : 0 ≤ y % (k : ℤ) :=
    Int.emod_nonneg y (by omega)

  have hx :
      (rx : ℤ) = x % (k : ℤ) := by
    dsimp [rx]
    exact Int.toNat_of_nonneg hxnonneg

  have hy :
      (ry : ℤ) = y % (k : ℤ) := by
    dsimp [ry]
    exact Int.toNat_of_nonneg hynonneg

  have hcast :
      (((rx * ry) % k : ℕ) : ℤ) =
        (((1 % k : ℕ) : ℤ)) := by

    calc
      (((rx * ry) % k : ℕ) : ℤ)
          = ((rx * ry : ℕ) : ℤ) % (k : ℤ) :=
              Int.natCast_emod (rx * ry) k

      _ = ((rx : ℤ) * (ry : ℤ)) % (k : ℤ) := by
            rw [Nat.cast_mul]

      _ = ((x % (k : ℤ)) *
            (y % (k : ℤ))) % (k : ℤ) := by
            rw [hx, hy]

      _ = (x * y) % (k : ℤ) := by
            simp only [Int.mul_emod, Int.emod_emod]

      _ = (1 : ℤ) % (k : ℤ) := hxy

      _ = (((1 % k : ℕ) : ℤ)) :=
            (Int.natCast_emod 1 k).symm

  exact_mod_cast hcast

-- ============================================================
-- THEOREM 2: UNIVERSAL SIGNED INVERSION SYMMETRY
--
-- No signed-inversion hypothesis.
-- Derived from the natural inversion theorem
-- and the signed-to-natural bridge.
-- ============================================================

theorem dedekindZ_inversion
    (x y : ℤ) (k : ℕ)
    (hk : 0 < k)
    (hxy :
      (x * y) % (k : ℤ) =
        (1 : ℤ) % (k : ℤ)) :

    dedekindZ x k = dedekindZ y k := by

  have hunit :
      ((x % (k : ℤ)).toNat *
        (y % (k : ℤ)).toNat) % k =
          1 % k :=
    signed_inverse_residue x y k hk hxy

  calc
    dedekindZ x k
        = dedekindNat
            ((x % (k : ℤ)).toNat) k :=
              dedekindZ_signed_to_nat x k hk

    _ = dedekindNat
          ((y % (k : ℤ)).toNat) k :=
            dedekindNat_inversion
              _ _ k hk hunit

    _ = dedekindZ y k :=
          (dedekindZ_signed_to_nat y k hk).symm

-- ============================================================
-- LEMMA 3: UNIMODULAR DETERMINANT GIVES INVERSE
--
-- ad - bc = 1
-- implies c*(-b) = 1 modulo d.
-- ============================================================

theorem unimodular_inverse
    (a b c : ℤ) (d : ℕ)
    (hdet :
      a * (d : ℤ) - b * c = 1) :

    (c * (-b)) % (d : ℤ) =
      (1 : ℤ) % (d : ℤ) := by

  have heq :
      c * (-b) = 1 - a * (d : ℤ) := by
    nlinarith [hdet]

  rw [heq]

  -- Reduce modular subtraction and multiplication.
  simp only [
    Int.sub_emod,
    Int.mul_emod,
    Int.emod_self,
    mul_zero,
    Int.emod_emod
  ]

  -- Finish the remaining zero-remainder normalization.
  simp

-- ============================================================
-- THEOREM 4: UNIVERSAL MATRIX CANCELLATION
--
-- No assumed inversion symmetry.
-- No assumed oddness.
--
-- Both identities are imported theorems.
-- ============================================================

theorem matrix_dedekind_cancellation
    (a b c : ℤ) (d : ℕ)
    (hd : 0 < d)
    (hdet :
      a * (d : ℤ) - b * c = 1) :

    dedekindZ c d + dedekindZ b d = 0 := by

  have hinverse :
      (c * (-b)) % (d : ℤ) =
        (1 : ℤ) % (d : ℤ) :=
    unimodular_inverse a b c d hdet

  have hs :
      dedekindZ c d = dedekindZ (-b) d :=
    dedekindZ_inversion c (-b) d hd hinverse

  calc
    dedekindZ c d + dedekindZ b d
        = dedekindZ (-b) d + dedekindZ b d := by
            rw [hs]

    _ = 0 := by
          rw [dedekindZ_odd b d hd]
          ring

-- ============================================================
-- COROLLARY 5: INTEGER MATRIX REPRESENTATION
--
-- The matrix entry d itself is an integer.
-- Its positive value is converted to a natural
-- modulus using the established cast semantics.
-- ============================================================

theorem matrix_cancellation_int
    (a b c d : ℤ)
    (hd : 0 < d)
    (hdet : a*d - b*c = 1) :

    dedekindZ c d.toNat +
      dedekindZ b d.toNat = 0 := by

  have hdcast :
      ((d.toNat : ℕ) : ℤ) = d :=
    Int.toNat_of_nonneg (le_of_lt hd)

  have hk : 0 < d.toNat := by
    omega

  apply matrix_dedekind_cancellation
    a b c d.toNat hk

  simpa only [hdcast] using hdet

-- ============================================================
-- REGRESSION 6: CONCRETE MATRIX
--
-- M = [[7,4],[5,3]]
--
-- determinant = 21 - 20 = 1
-- ============================================================

theorem matrix_example :
    dedekindZ 5 3 + dedekindZ 4 3 = 0 := by

  apply matrix_dedekind_cancellation
    7 4 5 3

  · omega
  · norm_num

-- ============================================================
-- AXIOM AUDIT
-- ============================================================

#print axioms FinalProof.signed_inverse_residue
#print axioms FinalProof.dedekindZ_inversion
#print axioms FinalProof.unimodular_inverse
#print axioms FinalProof.matrix_dedekind_cancellation
#print axioms FinalProof.matrix_cancellation_int
#print axioms FinalProof.matrix_example

#check FinalProof.dedekindZ_inversion
#check FinalProof.matrix_dedekind_cancellation
#check FinalProof.matrix_cancellation_int

end FinalProof
