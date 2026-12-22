
import Dedekind.ReciprocityUniversal
import Dedekind.MatrixCancellation

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unusedVariables false

namespace FinalProof

/-!
TEST 13 — UNIVERSAL RADEMACHER TRANSPOSE IDENTITY

Authoritative mathematical reference:
Paper I, November 18, 2026, Lemma 5.11.

For M = [[a,b],[c,d]], with positive entries
and ad-bc=1, define

  Phi(M) = (a+d)/c - 12*s(d,c)

Then the transpose identity is

  Phi(M) + Phi(M.transpose) = 6.

Here s is the canonical finite Dedekind sum
from Dedekind.Definitions.

The proof combines:
- Universal reciprocity from Test 12B
- Matrix cancellation from Test 11B-R1
- The algebraic certificate from Test 06

No reciprocity or cancellation hypothesis
is assumed as an external axiom.

Coprimality is explicit in this first module.
-/

-- ==========================================================
-- 1. CANONICAL POSITIVE-MATRIX PHI
-- ==========================================================

def phiPositive
    (a b c d : ℕ) : ℚ :=
  ((a : ℚ) + (d : ℚ)) / (c : ℚ)
    - 12 * dedekindNat d c

-- ==========================================================
-- 2. TEST 06 POLYNOMIAL CERTIFICATE
--
-- This identity is algebraic.
-- Dedekind sums are not involved yet.
-- ==========================================================

theorem transpose_polynomial_certificate_13
    (a b c d sdc scd sdb sbd : ℚ) :

    d * (
        (a + d) * (b + c)
        - 12 * b * c * (sdc + sdb)
        - 6 * b * c
      )
    =
      (b + c) * (a * d - b * c - 1)

      - b * (
          12 * c * d * (sdc + scd)
          - (d*d + c*c + 1 - 3*c*d)
        )

      - c * (
          12 * b * d * (sdb + sbd)
          - (d*d + b*b + 1 - 3*b*d)
        )

      + 12 * b * c * d * (scd + sbd) := by
  ring

-- ==========================================================
-- 3. RECIPROCITY IN POLYNOMIAL NORMALIZATION
--
-- This derives the polynomial equation
-- from the actual, proved Dedekind reciprocity.
-- ==========================================================

theorem reciprocity_polynomial_13
    (u v : ℕ)
    (hu : 0 < u)
    (hv : 0 < v)
    (hcop : Nat.Coprime u v) :

    (12 : ℚ) * (u : ℚ) * (v : ℚ) *
      (dedekindNat u v + dedekindNat v u)
    =
      (u : ℚ)^2 + (v : ℚ)^2 + 1
        - 3 * (u : ℚ) * (v : ℚ) := by

  have huq : (u : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hu)

  have hvq : (v : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hv)

  have hrec :=
    scaledReciprocity_universal
      u v hcop hu hv

  unfold scaledReciprocity at hrec

  calc
    (12 : ℚ) * (u : ℚ) * (v : ℚ) *
        (dedekindNat u v + dedekindNat v u)
      =
        ((u : ℚ) * (v : ℚ)) *
          ((12 : ℚ) * dedekindNat u v
            + 12 * dedekindNat v u) := by
          ring

    _ =
        ((u : ℚ) * (v : ℚ)) *
          (
            (u : ℚ) / (v : ℚ)
            + (v : ℚ) / (u : ℚ)
            + (1 : ℚ) /
                ((u : ℚ) * (v : ℚ))
            - 3
          ) := by
          rw [hrec]

    _ =
        (u : ℚ)^2 + (v : ℚ)^2 + 1
          - 3 * (u : ℚ) * (v : ℚ) := by
          field_simp

-- ==========================================================
-- 4. MATRIX DETERMINANT AND CANCELLATION
--
-- These are now proved, not assumed.
-- ==========================================================

theorem matrix_nat_cancellation_13
    (a b c d : ℕ)
    (hd : 0 < d)
    (hdet : a*d = b*c + 1) :

    dedekindNat c d + dedekindNat b d = 0 := by

  have hdetZ :
      (a : ℤ) * (d : ℤ)
        - (b : ℤ) * (c : ℤ) = 1 := by

    have hcast :
        (a : ℤ) * (d : ℤ) =
          (b : ℤ) * (c : ℤ) + 1 := by
      exact_mod_cast hdet

    omega

  have hcancel :=
    matrix_dedekind_cancellation
      (a : ℤ) (b : ℤ) (c : ℤ) d hd hdetZ

  calc
    dedekindNat c d + dedekindNat b d
        = dedekindZ (c : ℤ) d
            + dedekindZ (b : ℤ) d := by
          rw [
            dedekindZ_nat_agrees,
            dedekindZ_nat_agrees
          ]

    _ = 0 := hcancel

-- ==========================================================
-- 5. UNIVERSAL TRANSPOSE IDENTITY
--
-- This is the main theorem of Test 13.
-- ==========================================================

theorem phi_transpose_universal_13
    (a b c d : ℕ)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = b*c + 1)
    (hcopC : Nat.Coprime d c)
    (hcopB : Nat.Coprime d b) :

    phiPositive a b c d
      + phiPositive a c b d = 6 := by

  have hbq : (b : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hb)

  have hcq : (c : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hc)

  have hdq : (d : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hd)

  have hdetCast :
      (a : ℚ) * (d : ℚ)
        - (b : ℚ) * (c : ℚ) = 1 := by

    have hcast :
        (a : ℚ) * (d : ℚ) =
          (b : ℚ) * (c : ℚ) + 1 := by
      exact_mod_cast hdet

    linear_combination hcast

  have hrecC :=
    reciprocity_polynomial_13 d c hd hc hcopC

  have hrecB :=
    reciprocity_polynomial_13 d b hd hb hcopB

  have hcancel :=
    matrix_nat_cancellation_13
      a b c d hd hdet

  have hcancelQ :
      dedekindNat c d + dedekindNat b d = 0 :=
    hcancel

  -- The polynomial certificate now has no
  -- unproved mathematical hypothesis.

  have hpoly :
      (d : ℚ) *
        (
          ((a : ℚ) + (d : ℚ)) *
            ((b : ℚ) + (c : ℚ))
          - 12 * (b : ℚ) * (c : ℚ) *
              (dedekindNat d c + dedekindNat d b)
          - 6 * (b : ℚ) * (c : ℚ)
        ) = 0 := by

    have hcert :=
      transpose_polynomial_certificate_13
        (a : ℚ)
        (b : ℚ)
        (c : ℚ)
        (d : ℚ)
        (dedekindNat d c)
        (dedekindNat c d)
        (dedekindNat d b)
        (dedekindNat b d)

    rw [hdetCast] at hcert

    have hrecC' :
        (12 : ℚ) * (c : ℚ) * (d : ℚ) *
          (dedekindNat d c + dedekindNat c d)
        =
          (d : ℚ)^2 + (c : ℚ)^2 + 1
            - 3 * (c : ℚ) * (d : ℚ) := by
      convert hrecC using 1 <;> ring

    have hrecB' :
        (12 : ℚ) * (b : ℚ) * (d : ℚ) *
          (dedekindNat d b + dedekindNat b d)
        =
          (d : ℚ)^2 + (b : ℚ)^2 + 1
            - 3 * (b : ℚ) * (d : ℚ) := by
      convert hrecB using 1 <;> ring

    rw [hrecC', hrecB', hcancelQ] at hcert
    ring_nf at hcert ⊢
    linear_combination hcert

  have htarget :
      ((a : ℚ) + (d : ℚ)) *
          ((b : ℚ) + (c : ℚ))
        - 12 * (b : ℚ) * (c : ℚ) *
            (dedekindNat d c + dedekindNat d b)
        - 6 * (b : ℚ) * (c : ℚ)
      = 0 := by

    rcases mul_eq_zero.mp hpoly with hzero | hzero
    · exact False.elim (hdq hzero)
    · exact hzero

  unfold phiPositive

  -- Normalize fractions with nonzero b and c,
  -- then use the polynomial identity.
  field_simp
  nlinarith [htarget]

-- ==========================================================
-- 6. REGRESSION INSTANCE
--
-- [[7,4],[5,3]] has determinant 1.
-- ==========================================================

theorem transpose_example_13 :
    phiPositive 7 4 5 3
      + phiPositive 7 5 4 3 = 6 := by

  apply phi_transpose_universal_13
    7 4 5 3

  · omega
  · omega
  · omega
  · norm_num
  · norm_num [Nat.Coprime]
  · norm_num [Nat.Coprime]

-- ==========================================================
-- 7. STRICT AXIOM AUDIT
-- ==========================================================

#print axioms FinalProof.transpose_polynomial_certificate_13

#print axioms FinalProof.reciprocity_polynomial_13

#print axioms FinalProof.matrix_nat_cancellation_13

#print axioms FinalProof.phi_transpose_universal_13

#print axioms FinalProof.transpose_example_13

#check FinalProof.phi_transpose_universal_13

end FinalProof
