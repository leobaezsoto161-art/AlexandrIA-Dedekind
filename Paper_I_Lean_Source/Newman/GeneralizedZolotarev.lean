
import Newman.MultiplicationSign
import Citadel75C.Zolotarev
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

-- Test 92-R3: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.style.haveILetI false

open Equiv
open scoped BigOperators

namespace FinalProof.Newman76D

set_option maxHeartbeats 800000

-- Exact compatibility of the two certified representations.

theorem modularPermutation_compatibility
    (u n : ℕ)
    (hn : 0 < n)
    (hc : u.Coprime n) :
    FinalProof.Newman76C.modularPermutation u n hn hc =
      FinalProof.Citadel75B.modularPermutation u n hn hc := by
  apply Equiv.ext
  intro x
  apply Fin.ext
  rw [
    FinalProof.Newman76C.modularPermutation_val,
    FinalProof.Citadel75B.modularPermutation_apply
  ]

-- Transfer the historical prime theorem without
-- changing its mathematical hypotheses.

theorem prime_sign_jacobi
    (u p : ℕ)
    [hp : Fact (Nat.Prime p)]
    (ho : Odd p)
    (hc : u.Coprime p) :
    ((FinalProof.Newman76C.modularPermutation
      u p hp.out.pos hc).sign : ℤ) =
        jacobiSym (u : ℤ) p := by

  rw [
    modularPermutation_compatibility,
    FinalProof.Citadel75B.modular_inversion_sign
  ]

  calc
    _ = legendreSym p (u : ℤ) :=
      FinalProof.Citadel75C.paperI_zolotarev u p ho hc
    _ = jacobiSym (u : ℤ) p :=
      jacobiSym.legendreSym.to_jacobiSym p (u : ℤ)

-- Universal generalized Zolotarev identity.
-- Includes prime powers and arbitrary odd composites.

theorem generalized_zolotarev
    (u n : ℕ)
    (hn : 0 < n)
    (ho : Odd n)
    (hc : u.Coprime n) :
    ((FinalProof.Newman76C.modularPermutation
      u n hn hc).sign : ℤ) =
        jacobiSym (u : ℤ) n := by

  classical

  induction n using Nat.strong_induction_on with
  | ind n ih =>

    by_cases h1 : n = 1

    · subst n

      have hperm :
          FinalProof.Newman76C.modularPermutation
            u 1 hn hc = 1 := by
        apply Equiv.ext
        intro x
        exact Subsingleton.elim _ _

      rw [hperm, map_one]
      simp

    by_cases hp : Nat.Prime n

    · letI : Fact (Nat.Prime n) := ⟨hp⟩
      exact prime_sign_jacobi u n ho hc

    -- Select a prime divisor and complementary factor.
    -- These factors need not be relatively prime.

    let a := n.minFac

    have hpa : Nat.Prime a :=
      Nat.minFac_prime h1

    have hadvd : a ∣ n :=
      Nat.minFac_dvd n

    obtain ⟨b, hab⟩ := hadvd

    have ha : 0 < a := hpa.pos

    have ha2 : 2 ≤ a := hpa.two_le

    have hb : 0 < b := by
      by_contra h
      have hz : b = 0 := by omega
      rw [hz, mul_zero] at hab
      omega

    have hb1 : b ≠ 1 := by
      intro h
      rw [h, mul_one] at hab
      exact hp (hab.symm ▸ hpa)

    have hoa : Odd a := by
      have h := ho
      rw [hab] at h
      exact (Nat.odd_mul.mp h).1

    have hob : Odd b := by
      have h := ho
      rw [hab] at h
      exact (Nat.odd_mul.mp h).2

    have hal : a < n := by
      have hb2 : 2 ≤ b := by omega
      nlinarith

    have hbl : b < n := by
      nlinarith

    have hcab : u.Coprime (a*b) := by
      rw [← hab]
      exact hc

    have hca : u.Coprime a :=
      (Nat.coprime_mul_iff_right.mp hcab).1

    have hcb : u.Coprime b :=
      (Nat.coprime_mul_iff_right.mp hcab).2

    have hsa :=
      ih a hal ha hoa hca

    have hsb :=
      ih b hbl hb hob hcb

    have hm :=
      FinalProof.Newman76C.modular_sign_mul
        u a b ha hb hoa hob hcab

    have hmInt :
        ((FinalProof.Newman76C.modularPermutation
          u (a*b) (Nat.mul_pos ha hb) hcab).sign : ℤ) =
          ((FinalProof.Newman76C.modularPermutation
            u a ha hca).sign : ℤ) *
          ((FinalProof.Newman76C.modularPermutation
            u b hb hcb).sign : ℤ) := by

      exact congrArg (fun x : ℤˣ => (x : ℤ)) hm

    have hj :
        jacobiSym (u : ℤ) (a*b) =
          jacobiSym (u : ℤ) a *
          jacobiSym (u : ℤ) b :=
      jacobiSym.mul_right'
        (u : ℤ)
        (Nat.ne_of_gt ha)
        (Nat.ne_of_gt hb)

    have hresult :
        ((FinalProof.Newman76C.modularPermutation
          u (a*b) (Nat.mul_pos ha hb) hcab).sign : ℤ) =
            jacobiSym (u : ℤ) (a*b) := by
      rw [hmInt, hsa, hsb, hj]

    -- Transport along the exact factorization n = a*b.

    revert hn ho hc

    rw [hab]

    intro hn' ho' hc'

    exact hresult

end FinalProof.Newman76D
