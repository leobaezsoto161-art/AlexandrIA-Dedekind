
import Dedekind.Inversion

namespace FinalProof

/-!
TEST 11A — SIGNED RESIDUE BRIDGE

Authoritative meaning:

sawZ(z,k) is the rational sawtooth using
the integer remainder z % k.

dedekindZ(h,k) is the finite Dedekind sum
built from sawZ.

For every positive k, the signed sum agrees
with its natural-number residue representative.

These are mathematical bridge theorems,
not additional assumptions.
-/

-- ============================================================
-- 1. SAWTOOTH CONGRUENCE
-- ============================================================

theorem sawZ_congr
    (z w : ℤ) (k : ℕ)
    (hcong :
      z % (k : ℤ) = w % (k : ℤ)) :
    sawZ z k = sawZ w k := by

  unfold sawZ
  rw [hcong]

-- ============================================================
-- 2. SAWTOOTH PERIODICITY
-- ============================================================

theorem sawZ_mod
    (z : ℤ) (k : ℕ) :
    sawZ (z % (k : ℤ)) k = sawZ z k := by

  apply sawZ_congr

  exact Int.emod_emod z (k : ℤ)

-- ============================================================
-- 3. MULTIPLICATIVE RESIDUE CONGRUENCE
-- ============================================================

theorem mul_residue_congr
    (h r : ℤ) (k : ℕ) :
    ((h % (k : ℤ)) * r) % (k : ℤ) =
      (h * r) % (k : ℤ) := by

  simp only [
    Int.mul_emod,
    Int.emod_emod
  ]

-- ============================================================
-- 4. UNIVERSAL DEDEKIND PERIODICITY
-- ============================================================

theorem dedekindZ_mod
    (h : ℤ) (k : ℕ) :
    dedekindZ (h % (k : ℤ)) k =
      dedekindZ h k := by

  unfold dedekindZ

  apply Finset.sum_congr rfl

  intro r hr

  have heq :
      sawZ
        ((h % (k : ℤ)) * (r : ℤ)) k =
      sawZ (h * (r : ℤ)) k := by

    apply sawZ_congr
    exact mul_residue_congr h (r : ℤ) k

  rw [heq]

-- ============================================================
-- 5. SIGNED-TO-NATURAL DEDekind SUM BRIDGE
--
-- The old canonical definitions are unchanged.
-- ============================================================

theorem dedekindZ_signed_to_nat
    (h : ℤ) (k : ℕ) (hk : 0 < k) :

    dedekindZ h k =
      dedekindNat
        ((h % (k : ℤ)).toNat) k := by

  have hkZ : (0 : ℤ) < (k : ℤ) := by
    exact_mod_cast hk

  have hnonneg :
      0 ≤ h % (k : ℤ) :=
    Int.emod_nonneg h (by omega)

  let r : ℕ := (h % (k : ℤ)).toNat

  have hr :
      (r : ℤ) = h % (k : ℤ) := by
    dsimp [r]
    exact Int.toNat_of_nonneg hnonneg

  calc
    dedekindZ h k
        = dedekindZ (h % (k : ℤ)) k :=
            (dedekindZ_mod h k).symm

    _ = dedekindZ (r : ℤ) k := by
          rw [hr]

    _ = dedekindNat r k :=
          dedekindZ_nat_agrees r k

-- ============================================================
-- 6. NUMERICAL REGRESSION CASES
-- ============================================================

theorem signed_example_1 :
    dedekindZ (-2) 3 =
      dedekindNat 1 3 := by

  have h :=
    dedekindZ_signed_to_nat (-2) 3 (by omega)

  norm_num at h ⊢
  exact h

theorem signed_example_2 :
    dedekindZ (-4) 7 =
      dedekindNat 3 7 := by

  have h :=
    dedekindZ_signed_to_nat (-4) 7 (by omega)

  norm_num at h ⊢
  exact h

-- ============================================================
-- 7. AXIOM AUDIT
-- ============================================================

#print axioms FinalProof.sawZ_congr
#print axioms FinalProof.sawZ_mod
#print axioms FinalProof.mul_residue_congr
#print axioms FinalProof.dedekindZ_mod
#print axioms FinalProof.dedekindZ_signed_to_nat
#print axioms FinalProof.signed_example_1
#print axioms FinalProof.signed_example_2

#check FinalProof.dedekindZ_signed_to_nat

end FinalProof
