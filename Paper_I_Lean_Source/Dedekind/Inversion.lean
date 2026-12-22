
import Dedekind.Integration

namespace FinalProof

/-!
TEST 10 — UNIVERSAL INVERSION SYMMETRY

The classical Dedekind sum is represented
by dedekindNat, defined in
Dedekind.Definitions.

The central theorem is:

    (h * hinv) % k = 1 % k
       =>
    dedekindNat h k = dedekindNat hinv k

for k > 0.

The proof uses the bijection of residue
classes induced by multiplication by h.
-/

-- ==========================================================
-- 1. SAWTOOTH DEPENDS ONLY ON RESIDUE
-- ==========================================================

theorem sawNat_mod
    (r k : ℕ) :
    sawNat (r % k) k = sawNat r k := by
  unfold sawNat
  simp only [Nat.mod_mod]

-- ==========================================================
-- 2. MODULAR INVERSE: LEFT COMPOSITION
-- ==========================================================

theorem modular_inverse_left
    (a b k r : ℕ)
    (hab : (a * b) % k = 1 % k) :
    (b * ((a * r) % k)) % k = r % k := by

  have hcong :
      Nat.ModEq k (a * b) 1 := hab

  have hr :
      ((a * b) * r) % k = r % k := by
    have ht := hcong.mul_right r
    simpa only [Nat.ModEq, one_mul] using ht

  calc
    (b * ((a * r) % k)) % k
        = (b * (a * r)) % k := by
            simp only [Nat.mul_mod, Nat.mod_mod]
    _ = ((a * b) * r) % k := by
          congr 1
          ring
    _ = r % k := hr

-- ==========================================================
-- 3. MODULAR INVERSE: RIGHT COMPOSITION
-- ==========================================================

theorem modular_inverse_right
    (a b k r : ℕ)
    (hab : (a * b) % k = 1 % k) :
    (a * ((b * r) % k)) % k = r % k := by

  have hba :
      (b * a) % k = 1 % k := by
    simpa only [mul_comm] using hab

  exact modular_inverse_left b a k r hba

-- ==========================================================
-- 4. SAWTOOTH INVERSE SUBSTITUTION
-- ==========================================================

theorem sawNat_inverse_substitution
    (a b k r : ℕ)
    (hab : (a * b) % k = 1 % k) :
    sawNat (b * ((a * r) % k)) k =
      sawNat r k := by

  calc
    sawNat (b * ((a * r) % k)) k
        = sawNat
            ((b * ((a * r) % k)) % k)
            k := (sawNat_mod _ k).symm
    _ = sawNat (r % k) k := by
          rw [modular_inverse_left a b k r hab]
    _ = sawNat r k := sawNat_mod r k

-- ==========================================================
-- 5. UNIVERSAL INVERSION THEOREM
--
-- Uses Finset.sum_bij' to rearrange the
-- k residue classes, explicitly using
-- the inverse map.
-- ==========================================================

theorem dedekindNat_inversion
    (h hinv k : ℕ)
    (hk : 0 < k)
    (hunit : (h * hinv) % k = 1 % k) :
    dedekindNat h k = dedekindNat hinv k := by

  unfold dedekindNat

  apply Finset.sum_bij'
    (fun r _ => (h * r) % k)
    (fun r _ => (hinv * r) % k)

  -- The forward map remains in range.
  · intro r hr
    simp only [Finset.mem_range]
    exact Nat.mod_lt _ hk

  -- The inverse map remains in range.
  · intro r hr
    simp only [Finset.mem_range]
    exact Nat.mod_lt _ hk

  -- Inverse after forward = identity.
  · intro r hr
    have hrlt : r < k :=
      Finset.mem_range.mp hr

    have hcancel :=
      modular_inverse_left h hinv k r hunit

    simpa [Nat.mod_eq_of_lt hrlt] using hcancel

  -- Forward after inverse = identity.
  · intro r hr
    have hrlt : r < k :=
      Finset.mem_range.mp hr

    have hcancel :=
      modular_inverse_right h hinv k r hunit

    simpa [Nat.mod_eq_of_lt hrlt] using hcancel

  -- Corresponding summands agree.
  · intro r hr

    have hfirst :
        sawNat ((h * r) % k) k =
          sawNat (h * r) k :=
      sawNat_mod (h * r) k

    have hsecond :
        sawNat (hinv * ((h * r) % k)) k =
          sawNat r k :=
      sawNat_inverse_substitution h hinv k r hunit

    rw [hfirst, hsecond]
    ring

-- ==========================================================
-- 6. REGRESSION EXAMPLE
--
-- 2 * 3 = 6 congruent to 1 modulo 5.
-- ==========================================================

theorem inversion_example :
    dedekindNat 2 5 = dedekindNat 3 5 := by

  apply dedekindNat_inversion 2 3 5
  · omega
  · norm_num

-- ==========================================================
-- 7. AXIOM AUDIT
-- ==========================================================

#print axioms FinalProof.sawNat_mod
#print axioms FinalProof.modular_inverse_left
#print axioms FinalProof.modular_inverse_right
#print axioms FinalProof.sawNat_inverse_substitution
#print axioms FinalProof.dedekindNat_inversion
#print axioms FinalProof.inversion_example

#check FinalProof.dedekindNat_inversion

end FinalProof
