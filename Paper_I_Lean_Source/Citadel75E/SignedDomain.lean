import Citadel75B.InversionSign
import Citadel75C.Zolotarev
import Dedekind.SignedResidues
import Dedekind.ReciprocityUniversal
import Mathlib.Tactic

-- Test 92-R3: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.deprecated false
open Finset
open scoped BigOperators
open FinalProof
open FinalProof.Citadel75B
namespace FinalProof.Citadel75E

def normalizedNumerator (u : ℤ) (r : ℕ) : ℕ :=
  (u % (r : ℤ)).toNat

def signedResidue (u : ℤ) (r k : ℕ) : ℤ :=
  (u * (k : ℤ)) % (r : ℤ)

def signedInversionCount (u : ℤ) (r : ℕ) : ℕ :=
  ∑ i : Fin r,
    if i.val = 0 then 0 else
      ((Finset.Ioi i).filter
        (fun j =>
          signedResidue u r j.val <
          signedResidue u r i.val)).card

theorem signed_residue_eq
    (u : ℤ) (r k : ℕ) (hr : 0 < r) :
    signedResidue u r k =
      (((normalizedNumerator u r * k) % r : ℕ) : ℤ) := by
  have hrz : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  have hnonneg : 0 ≤ u % (r : ℤ) := Int.emod_nonneg _ (ne_of_gt hrz)
  have hv : ((normalizedNumerator u r : ℕ) : ℤ) = u % (r : ℤ) := by
    unfold normalizedNumerator
    exact Int.toNat_of_nonneg hnonneg
  unfold signedResidue
  push_cast
  rw [hv]
  calc
    (u * (k : ℤ)) % (r : ℤ) =
        ((u % (r : ℤ)) * ((k : ℤ) % (r : ℤ))) % (r : ℤ) := by
      exact Int.mul_emod _ _ _
    _ = ((u % (r : ℤ)) * (k : ℤ)) % (r : ℤ) := by
      symm
      calc
        ((u % (r : ℤ)) * (k : ℤ)) % (r : ℤ) =
            (((u % (r : ℤ)) % (r : ℤ)) * ((k : ℤ) % (r : ℤ))) % (r : ℤ) :=
          Int.mul_emod _ _ _
        _ = _ := by rw [Int.emod_emod]

theorem signed_inversion_count_eq
    (u : ℤ) (r : ℕ) (hr : 0 < r) :
    signedInversionCount u r =
      modularInversionCount (normalizedNumerator u r) r := by
  classical
  unfold signedInversionCount modularInversionCount
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : i.val = 0
  · rw [if_pos hz]
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    rw [hz, Nat.mul_zero, Nat.zero_mod] at h
    omega
  · rw [if_neg hz]
    congr 1
    apply Finset.filter_congr
    intro j hj
    rw [signed_residue_eq u r j.val hr, signed_residue_eq u r i.val hr]
    exact_mod_cast
      (show
        (((normalizedNumerator u r * j.val) % r : ℕ) : ℤ) <
        (((normalizedNumerator u r * i.val) % r : ℕ) : ℤ)
          ↔
        (normalizedNumerator u r * j.val) % r <
        (normalizedNumerator u r * i.val) % r
       from by exact_mod_cast Iff.rfl)

theorem signed_dedekind_eq
    (u : ℤ) (r : ℕ) (hr : 0 < r) :
    dedekindZ u r = dedekindZ (normalizedNumerator u r : ℤ) r := by
  calc
    dedekindZ u r = dedekindNat (normalizedNumerator u r) r := by
      exact dedekindZ_signed_to_nat u r hr
    _ = dedekindZ (normalizedNumerator u r : ℤ) r := by
      exact (dedekindZ_nat_agrees (normalizedNumerator u r) r).symm
end FinalProof.Citadel75E
