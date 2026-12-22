
import Dedekind.CocycleSymmetry

namespace FinalProof

/-!
DEDEKIND PAPER I — TEST 18

THE ELEMENTARY SHEAR GENERATORS

Let

  M = [[a,b],[c,d]], c>0,

and let

  T^n = [[1,n],[0,1]].

The product matrices are

  M*T^n =
    [[a,b+a*n],[c,d+c*n]]

and

  T^n*M =
    [[a+n*c,b+n*d],[c,d]].

We formally prove

  s(d+c*n,c)=s(d,c),

  Phi(M*T^n)=Phi(M)+n,

  Phi(T^n*M)=Phi(M)+n.

We also prove the two-sided version.

No global Rademacher multiplication law
is assumed or proved in this test.
-/

-- ==========================================================
-- 1. DEDEKIND PERIODICITY
--
-- Dedekind sums depend only on the first
-- argument modulo the second argument.
--
-- This theorem connects the external
-- formally proved modular congruence
-- to our canonical natural-number sum.
-- ==========================================================

theorem dedekindNat_shear_periodic_18
    (d c n : ℕ) :
    dedekindNat (d+c*n) c
      = dedekindNat d c := by

  rw [
    dedekindNat_external,
    dedekindNat_external
  ]

  apply DedekindSum.ded_congr

  apply (Int.modEq_iff_add_fac).2

  refine ⟨-(n : ℤ), ?_⟩

  push_cast
  ring

-- ==========================================================
-- 2. RIGHT SHEAR
--
-- Phi(M*T^n)=Phi(M)+n.
--
-- The changed lower-right entry is
-- d+c*n, so periodicity applies.
-- ==========================================================

theorem phi_right_shear_18
    (a b c d n : ℕ)
    (hc : 0 < c) :
    phiPositive
      a (b+a*n) c (d+c*n)
      =
    phiPositive a b c d + (n : ℚ) := by

  have hcq : (c : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hc)

  unfold phiPositive

  rw [dedekindNat_shear_periodic_18]

  push_cast

  field_simp
  ring

-- ==========================================================
-- 3. LEFT SHEAR
--
-- Phi(T^n*M)=Phi(M)+n.
--
-- Here c and d are unchanged,
-- so the Dedekind sum is identical.
-- ==========================================================

theorem phi_left_shear_18
    (a b c d n : ℕ)
    (hc : 0 < c) :
    phiPositive
      (a+n*c) (b+n*d) c d
      =
    phiPositive a b c d + (n : ℚ) := by

  have hcq : (c : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hc)

  unfold phiPositive

  push_cast

  field_simp
  ring

-- ==========================================================
-- 4. TWO-SIDED SHEAR
--
-- Phi(T^m*M*T^n) = Phi(M)+m+n.
--
-- This follows by composing the
-- two verified generator identities.
-- ==========================================================

theorem phi_two_sided_shear_18
    (a b c d m n : ℕ)
    (hc : 0 < c) :
    phiPositive
      (a+m*c)
      (b+m*d+(a+m*c)*n)
      c
      (d+c*n)
    =
      phiPositive a b c d
        + (m : ℚ) + (n : ℚ) := by

  calc
    phiPositive
        (a+m*c)
        (b+m*d+(a+m*c)*n)
        c
        (d+c*n)
      =
        phiPositive
          (a+m*c)
          (b+m*d)
          c d
          + (n : ℚ) := by
            exact phi_right_shear_18
              (a+m*c) (b+m*d) c d n hc

    _ =
        phiPositive a b c d
          + (m : ℚ) + (n : ℚ) := by
            rw [phi_left_shear_18 a b c d m hc]

-- ==========================================================
-- 5. A CONCRETE EXACT EXAMPLE
--
-- M = [[2,1],[1,1]]
-- det(M) = 1
--
-- T^3 right multiplication produces
-- [[2,7],[1,4]].
--
-- Phi(M*T^3) = Phi(M)+3.
-- ==========================================================

theorem shear_example_18 :
    phiPositive 2 7 1 4
      =
    phiPositive 2 1 1 1 + 3 := by

  exact phi_right_shear_18
    2 1 1 1 3 (by norm_num)

-- ==========================================================
-- 6. STRICT AXIOM AUDIT
-- ==========================================================

#print axioms FinalProof.dedekindNat_shear_periodic_18

#print axioms FinalProof.phi_right_shear_18

#print axioms FinalProof.phi_left_shear_18

#print axioms FinalProof.phi_two_sided_shear_18

#print axioms FinalProof.shear_example_18

#check FinalProof.phi_two_sided_shear_18

end FinalProof
