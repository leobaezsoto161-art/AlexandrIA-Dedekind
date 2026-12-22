
import External.DedekindSum
import Dedekind.ReciprocityFoundation

namespace FinalProof

/-!
DEDEKIND PAPER I — TEST 12B

Universal reciprocity integration.

External mathematical proof:
  Carles Marín, DedekindSum.lean, Apache-2.0.

We do not simply identify the names of two sums.

We prove that the external sawtooth definition
agrees with our canonical signed sawtooth,
and that the corresponding finite sums agree.

Only then do we transfer the universal
external reciprocity theorem into our
own established mathematical dictionary.
-/

-- ==========================================================
-- 1. EXACT SAWTOOTH DEFINITION BRIDGE
-- ==========================================================

theorem sawZ_external
    (n : ℤ) (k : ℕ) :
    sawZ n k = DedekindSum.saw k n := by
  rfl

-- ==========================================================
-- 2. EXACT SIGNED DEDEKIND-SUM BRIDGE
-- ==========================================================

theorem dedekindZ_external
    (h : ℤ) (k : ℕ) :
    dedekindZ h k = DedekindSum.ded h k := by

  unfold dedekindZ DedekindSum.ded

  apply Finset.sum_congr rfl
  intro r hr

  rw [sawZ_external, sawZ_external]

-- ==========================================================
-- 3. NATURAL-NUMBER DEDEKIND-SUM BRIDGE
-- ==========================================================

theorem dedekindNat_external
    (h k : ℕ) :
    dedekindNat h k =
      DedekindSum.ded (h : ℤ) k := by

  calc
    dedekindNat h k
        = dedekindZ (h : ℤ) k :=
            (dedekindZ_nat_agrees h k).symm

    _ = DedekindSum.ded (h : ℤ) k :=
          dedekindZ_external (h : ℤ) k

-- ==========================================================
-- 4. UNIVERSAL CLASSICAL RECIPROCITY
--
-- This is a real universal theorem about
-- our canonical finite Dedekind sum.
-- ==========================================================

theorem classicalReciprocity_universal
    (h k : ℕ)
    (hc : Nat.Coprime h k)
    (hh : 0 < h)
    (hk : 0 < k) :
    classicalReciprocity h k := by

  have hhq : (h : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hh)

  have hkq : (k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)

  have hrec :=
    DedekindSum.ded_reciprocity hc hh hk

  unfold classicalReciprocity

  rw [
    dedekindNat_external h k,
    dedekindNat_external k h
  ]

  rw [hrec]

  field_simp
  ring

-- ==========================================================
-- 5. UNIVERSAL SCALED RECIPROCITY
--
-- This is the normalization required by
-- our Rademacher/Dedekind calculations.
-- ==========================================================

theorem scaledReciprocity_universal
    (h k : ℕ)
    (hc : Nat.Coprime h k)
    (hh : 0 < h)
    (hk : 0 < k) :
    scaledReciprocity h k := by

  exact
    (reciprocity_normalization_equiv h k).mp
      (classicalReciprocity_universal h k hc hh hk)

-- ==========================================================
-- 6. COMPLETE AXIOM AUDIT
-- ==========================================================

#print axioms FinalProof.sawZ_external

#print axioms FinalProof.dedekindZ_external

#print axioms FinalProof.dedekindNat_external

#print axioms DedekindSum.ded_reciprocity

#print axioms FinalProof.classicalReciprocity_universal

#print axioms FinalProof.scaledReciprocity_universal

#check FinalProof.classicalReciprocity_universal

#check FinalProof.scaledReciprocity_universal

end FinalProof
