
import Newman.GeneralizedZolotarev
import Mathlib.Tactic

-- Test 92-R3: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Equiv

namespace FinalProof.Newman76E

set_option maxHeartbeats 800000

-- Canonical natural representative of a signed numerator.

def normalizedNumerator
    (u : ℤ) (n : ℕ) : ℕ :=
  (u % (n : ℤ)).toNat

theorem normalizedNumerator_cast
    (u : ℤ) (n : ℕ)
    (hn : 0 < n) :
    (normalizedNumerator u n : ℤ) =
      u % (n : ℤ) := by
  unfold normalizedNumerator
  apply Int.toNat_of_nonneg
  apply Int.emod_nonneg
  exact_mod_cast (Nat.ne_of_gt hn)

theorem normalizedNumerator_coprime
    (u : ℤ) (n : ℕ)
    (hn : 0 < n)
    (hc : u.gcd (n : ℤ) = 1) :
    (normalizedNumerator u n).Coprime n := by
  change Nat.gcd (normalizedNumerator u n) n = 1
  have h :
      (normalizedNumerator u n : ℤ).gcd
        (n : ℤ) = 1 := by
    rw [normalizedNumerator_cast u n hn]
    first
    | simpa only [Int.gcd_emod_left] using hc
    | simpa only [Int.gcd_emod] using hc
    | exact (by
        simpa using hc)
  simpa using h

-- The actual signed permutation uses the canonical
-- representative and the certified modular permutation.

noncomputable def signedModularPermutation
    (u : ℤ) (n : ℕ)
    (hn : 0 < n)
    (hc : u.gcd (n : ℤ) = 1) :
    Equiv.Perm (Fin n) :=
  FinalProof.Newman76C.modularPermutation
    (normalizedNumerator u n)
    n hn
    (normalizedNumerator_coprime u n hn hc)

-- Verify that its action really is signed multiplication,
-- not merely an abstract permutation with the same sign.

theorem signedModularPermutation_val
    (u : ℤ) (n : ℕ)
    (hn : 0 < n)
    (hc : u.gcd (n : ℤ) = 1)
    (x : Fin n) :
    (((signedModularPermutation u n hn hc) x).val : ℤ) =
      (u * (x.val : ℤ)) % (n : ℤ) := by

  unfold signedModularPermutation

  rw [FinalProof.Newman76C.modularPermutation_val]

  push_cast

  rw [normalizedNumerator_cast u n hn]

  first
  | exact Int.emod_mul_emod _ _ _
  | rw [Int.mul_emod, Int.emod_emod]
    exact (Int.mul_emod u (x.val : ℤ) (n : ℤ)).symm
  | omega

-- Transfer generalized Zolotarev to arbitrary integers.

theorem generalized_zolotarev_signed
    (u : ℤ) (n : ℕ)
    (hn : 0 < n)
    (ho : Odd n)
    (hc : u.gcd (n : ℤ) = 1) :
    ((signedModularPermutation u n hn hc).sign : ℤ) =
      jacobiSym u n := by

  unfold signedModularPermutation

  rw [
    FinalProof.Newman76D.generalized_zolotarev
      (normalizedNumerator u n)
      n hn ho
      (normalizedNumerator_coprime u n hn hc)
  ]

  rw [normalizedNumerator_cast u n hn]

  first
  | exact jacobiSym.mod_left u n
  | exact (jacobiSym.mod_left u n).symm

end FinalProof.Newman76E
