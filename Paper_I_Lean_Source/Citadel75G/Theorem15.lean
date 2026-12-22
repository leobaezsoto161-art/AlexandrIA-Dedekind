import Citadel75D.Meyer
import Citadel75F.SignedZolotarev
open FinalProof
open FinalProof.Citadel75B
open FinalProof.Citadel75D
open FinalProof.Citadel75E
open FinalProof.Citadel75F
namespace FinalProof.Citadel75G

theorem paperI_meyer_signed
    (u : ℤ) (r : ℕ) (hr : 0 < r)
    (hc : Int.gcd u (r : ℤ) = 1) :
    (signedInversionCount u r : ℚ) =
      -3 * (r : ℚ) * dedekindZ u r +
      ((r : ℚ) - 1) * ((r : ℚ) - 2) / 4 := by
  have hv : (normalizedNumerator u r).Coprime r :=
    normalizedNumerator_coprime u r hr hc
  rw [signed_inversion_count_eq u r hr]
  rw [signed_dedekind_eq u r hr]
  exact paperI_meyer (normalizedNumerator u r) r hr hv

theorem paperI_theorem_1_5 :
    (∀ (u : ℤ) (r : ℕ),
      0 < r → Int.gcd u (r : ℤ) = 1 →
      (signedInversionCount u r : ℚ) =
        -3 * (r : ℚ) * dedekindZ u r +
        ((r : ℚ) - 1) * ((r : ℚ) - 2) / 4)
    ∧
    (∀ (u : ℤ) (p : ℕ) [Fact (Nat.Prime p)],
      Odd p → Int.gcd u (p : ℤ) = 1 →
      (-1 : ℤ) ^ signedInversionCount u p = legendreSym p u) := by
  constructor
  · intro u r hr hc
    exact paperI_meyer_signed u r hr hc
  · intro u p hp hodd hc
    exact paperI_zolotarev_signed u p hodd hc
end FinalProof.Citadel75G
