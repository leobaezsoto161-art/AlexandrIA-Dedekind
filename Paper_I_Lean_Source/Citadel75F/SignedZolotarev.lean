import Citadel75E.SignedDomain
import Citadel75C.Zolotarev
import Mathlib.Tactic

-- Test 92-R3: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
open FinalProof
open FinalProof.Citadel75B
open FinalProof.Citadel75C
open FinalProof.Citadel75E
namespace FinalProof.Citadel75F

theorem normalizedNumerator_cast
    (u : ℤ) (r : ℕ) (hr : 0 < r) :
    (normalizedNumerator u r : ℤ) = u % (r : ℤ) := by
  have hrz : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  unfold normalizedNumerator
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hrz))

theorem normalizedNumerator_coprime
    (u : ℤ) (r : ℕ) (hr : 0 < r)
    (hc : Int.gcd u (r : ℤ) = 1) :
    (normalizedNumerator u r).Coprime r := by
  have hv := normalizedNumerator_cast u r hr
  change Nat.gcd (normalizedNumerator u r) r = 1
  calc
    Nat.gcd (normalizedNumerator u r) r =
        Int.gcd (normalizedNumerator u r : ℤ) (r : ℤ) := by simp
    _ = Int.gcd (u % (r : ℤ)) (r : ℤ) := by rw [hv]
    _ = Int.gcd u (r : ℤ) := by
      first
      | exact Int.gcd_emod_left _ _
      | exact Int.gcd_emod_left _ _ |>.symm
      | exact?
      | simp [Int.gcd_comm, Int.gcd_emod]
    _ = 1 := hc

theorem normalizedNumerator_legendre
    (u : ℤ) (p : ℕ) [hp : Fact (Nat.Prime p)] :
    legendreSym p (normalizedNumerator u p : ℤ) = legendreSym p u := by
  rw [normalizedNumerator_cast u p hp.out.pos]
  first
  | exact legendreSym.mod p u
  | exact (legendreSym.mod p u).symm
  | exact?
  | simp [legendreSym]

theorem paperI_zolotarev_signed
    (u : ℤ) (p : ℕ) [hp : Fact (Nat.Prime p)]
    (hodd : Odd p) (hc : Int.gcd u (p : ℤ) = 1) :
    (-1 : ℤ) ^ signedInversionCount u p = legendreSym p u := by
  have hv : (normalizedNumerator u p).Coprime p :=
    normalizedNumerator_coprime u p hp.out.pos hc
  calc
    (-1 : ℤ) ^ signedInversionCount u p =
        (-1 : ℤ) ^ modularInversionCount (normalizedNumerator u p) p := by
      rw [signed_inversion_count_eq u p hp.out.pos]
    _ = legendreSym p (normalizedNumerator u p : ℤ) :=
      paperI_zolotarev (normalizedNumerator u p) p hodd hv
    _ = legendreSym p u := normalizedNumerator_legendre u p
end FinalProof.Citadel75F
