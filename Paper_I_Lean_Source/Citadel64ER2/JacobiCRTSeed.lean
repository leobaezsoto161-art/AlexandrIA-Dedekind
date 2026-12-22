
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ChineseRemainder

-- Test 92-R3: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unusedTactic false

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.deprecated false
set_option linter.style.haveILetI false

open Finset
open scoped BigOperators

namespace FinalProof.Citadel64ER2

set_option maxHeartbeats 1500000 in
theorem jacobi_crt_seed
    (q : ℕ)
    (hq : 1 < q)
    (ho : Odd q)
    (hns : ¬ ∃ m : ℕ, q = m^2) :
    ∃ a : ℕ,
      a.Coprime (4*q) ∧
      a % 4 = 1 ∧
      jacobiSym (a : ℤ) q = -1 := by

  classical

  have hq0 : q ≠ 0 := by omega

  -- Nonsquare q has a prime factor with odd exponent.

  have hns' : ¬ IsSquare q := by
    intro hs
    obtain ⟨m, hm⟩ := hs
    exact hns ⟨m, by simpa [pow_two] using hm⟩

  have hnall :
      ¬ ∀ p : ℕ, p.Prime →
        Even (q.factorization p) := by
    intro hall
    exact hns'
      (Nat.isSquare_iff_even_factorization.mpr hall)

  push Not at hnall

  obtain ⟨p, hp, he⟩ := hnall

  have hpdiv : p ∣ q := by
    by_contra h
    have hz : q.factorization p = 0 :=
      (Nat.factorization_eq_zero_iff q p).2
        (Or.inr (Or.inl h))
    have hzodd : Odd (0 : ℕ) := by
      simpa only [hz] using he
    exact (by decide : ¬ Odd (0 : ℕ)) hzodd

  have hpmem : p ∈ q.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hp, hpdiv, hq0⟩

  have hp2 : p ≠ 2 :=
    ho.ne_two_of_dvd_nat hpdiv

  have heodd : Odd (q.factorization p) := he

  letI : Fact p.Prime := ⟨hp⟩

  -- Choose a nonresidue modulo the selected prime.

  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2

  have hnon :
      ∃ b : ZMod p, ¬ IsSquare b := by
    first
    | exact FiniteField.exists_nonsquare hchar
    | exact FiniteField.exists_nonsquare
        (F := ZMod p) hchar
    | exact?

  obtain ⟨b, hb⟩ := hnon

  have hJb :
      jacobiSym (b.val : ℤ) p = -1 := by

    apply
      ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr

    first
    | simpa using hb
    | simpa only [
        Int.cast_natCast,
        ZMod.natCast_zmod_val
      ] using hb
    | exact?

  -- The CRT moduli are the distinct prime divisors
  -- of q, together with 4.

  let S : Finset ℕ := insert 4 q.primeFactors

  let res : ℕ → ℕ :=
    fun r => if r = p then b.val else 1

  have cop4
      (r : ℕ)
      (hr : r.Prime)
      (hr2 : r ≠ 2) :
      Nat.Coprime 4 r := by

    have h : Nat.Coprime 2 r :=
      (Nat.coprime_primes
        (by decide : Nat.Prime 2) hr).mpr
          hr2.symm

    change Nat.Coprime (2*2) r

    first
    | exact h.mul_left h
    | exact Nat.Coprime.mul_left h h
    | exact?

  have hS0 : ∀ r ∈ S, r ≠ 0 := by

    intro r hr

    have hr' :
        r = 4 ∨ r ∈ q.primeFactors := by
      simpa [S] using hr

    rcases hr' with rfl | hr'

    · decide
    · exact
        (Nat.mem_primeFactors.mp hr').1.ne_zero

  have hpair :
      Set.Pairwise (↑S : Set ℕ)
        (Function.onFun Nat.Coprime id) := by

    intro x hx y hy hxy

    change x ∈ S at hx
    change y ∈ S at hy
    change Nat.Coprime x y

    have hx' :
        x = 4 ∨ x ∈ q.primeFactors := by
      simpa [S] using hx

    have hy' :
        y = 4 ∨ y ∈ q.primeFactors := by
      simpa [S] using hy

    rcases hx' with rfl | hx'

    · rcases hy' with rfl | hy'

      · exact (hxy rfl).elim

      · have hyP := Nat.mem_primeFactors.mp hy'

        exact cop4 y hyP.1
          (ho.ne_two_of_dvd_nat hyP.2.1)

    · rcases hy' with rfl | hy'

      · have hxP := Nat.mem_primeFactors.mp hx'

        exact
          (cop4 x hxP.1
            (ho.ne_two_of_dvd_nat hxP.2.1)).symm

      · exact
          (Nat.coprime_primes
            (Nat.mem_primeFactors.mp hx').1
            (Nat.mem_primeFactors.mp hy').1).mpr
              hxy

  -- One simultaneous CRT construction.

  obtain ⟨a, ha⟩ :=
    Nat.chineseRemainderOfFinset
      res id S hS0 hpair

  change ∀ r ∈ S, a ≡ res r [MOD r] at ha

  have hp4 : p ≠ 4 := by
    intro h
    have hprime4 : Nat.Prime 4 := h ▸ hp
    exact (by decide : ¬ Nat.Prime 4) hprime4

  have ha4 : a % 4 = 1 := by

    have hm := ha 4 (by simp [S])

    have hr4 : res 4 = 1 := by
      simp [res, hp4.symm]

    rw [hr4] at hm

    change a % 4 = 1 % 4 at hm

    simpa using hm

  -- Jacobi symbols depend only on the numerator
  -- residue modulo their denominator.

  have jacobi_congr
      (x y n : ℕ)
      (h : x ≡ y [MOD n]) :
      jacobiSym (x : ℤ) n =
        jacobiSym (y : ℤ) n := by

    apply jacobiSym.mod_left'

    change x % n = y % n at h

    first
    | exact_mod_cast h
    | simpa using congrArg
        (fun z : ℕ => (z : ℤ)) h

  have hJprime :
      ∀ r ∈ q.primeFactors,
        jacobiSym (a : ℤ) r =
          if r = p then -1 else 1 := by

    intro r hr

    have hmem : r ∈ S := by
      simp [S, hr]

    have hm := jacobi_congr
      a (res r) r (ha r hmem)

    by_cases hrp : r = p

    · subst r
      have hres : res p = b.val := by
        simp only [res, if_pos rfl]
      rw [hres] at hm
      rw [if_pos rfl]
      exact hm.trans hJb

    · simpa [
        res, hrp,
        jacobiSym.one_left
      ] using hm

  -- Apply multiplicativity across the finite
  -- prime-power factorization of q.
  --
  -- This induction is local to the target theorem.
  -- It introduces no new global declaration.

  have hprod :
      ∀ s : Finset ℕ,
        s ⊆ q.primeFactors →
        jacobiSym (a : ℤ)
          (∏ r ∈ s, r ^ q.factorization r) =
        ∏ r ∈ s,
          (jacobiSym (a : ℤ) r) ^
            q.factorization r := by

    intro s

    induction s using Finset.induction_on with

    | empty =>

      intro hs

      simp [jacobiSym.one_right]

    | @insert r s hrs ih =>

      intro hs

      have hr : r ∈ q.primeFactors :=
        hs (Finset.mem_insert_self r s)

      have hs' : s ⊆ q.primeFactors := by
        intro x hx
        exact hs (Finset.mem_insert_of_mem hx)

      have hr0 : r ≠ 0 :=
        (Nat.mem_primeFactors.mp hr).1.ne_zero

      have hpow0 :
          r ^ q.factorization r ≠ 0 :=
        pow_ne_zero _ hr0

      have hrest0 :
          (∏ x ∈ s,
            x ^ q.factorization x) ≠ 0 := by

        apply Finset.prod_ne_zero_iff.mpr

        intro x hx

        exact pow_ne_zero _
          (Nat.mem_primeFactors.mp
            (hs' hx)).1.ne_zero

      simp only [Finset.prod_insert hrs]

      rw [
        jacobiSym.mul_right' _ hpow0 hrest0,
        jacobiSym.pow_right,
        ih hs'
      ]

  have hqfac :
      q = ∏ r ∈ q.primeFactors,
        r ^ q.factorization r :=
    Nat.prod_primeFactors_pow_factorization hq0

  have hJfactor :
      jacobiSym (a : ℤ) q =
        ∏ r ∈ q.primeFactors,
          (jacobiSym (a : ℤ) r) ^
            q.factorization r := by

    calc

      jacobiSym (a : ℤ) q =
          jacobiSym (a : ℤ)
            (∏ r ∈ q.primeFactors,
              r ^ q.factorization r) :=
        congrArg (jacobiSym (a : ℤ)) hqfac

      _ = _ :=
        hprod q.primeFactors
          (fun _ h => h)

  -- All prime factors except p contribute 1.
  -- The selected prime contributes (-1)^odd = -1.

  have hsingle :
      (∏ r ∈ q.primeFactors,
        (jacobiSym (a : ℤ) r) ^
          q.factorization r) =
      (jacobiSym (a : ℤ) p) ^
        q.factorization p := by

    apply Finset.prod_eq_single p

    · intro r hr hrp
      rw [hJprime r hr, if_neg hrp, one_pow]

    · intro h
      exact (h hpmem).elim

  have hJp : jacobiSym (a : ℤ) p = -1 := by
    simpa using hJprime p hpmem

  have hnegpow :
      (-1 : ℤ) ^ q.factorization p = -1 := by

    first
    | exact heodd.neg_one_pow
    | obtain ⟨k, hk⟩ := heodd
      rw [hk, pow_add, pow_mul]
      norm_num

  have hJ : jacobiSym (a : ℤ) q = -1 := by

    rw [hJfactor, hsingle, hJp, hnegpow]

  -- Coprimality follows from the nonzero Jacobi value.

  have hg :
      (a : ℤ).gcd (q : ℤ) = 1 := by

    by_contra hbad

    have hz :
        jacobiSym (a : ℤ) q = 0 :=
      jacobiSym.eq_zero_iff.mpr
        ⟨hq0, hbad⟩

    rw [hJ] at hz

    norm_num at hz

  have haq : a.Coprime q := by

    first
    | simpa [
        Nat.Coprime,
        Int.gcd_natCast_natCast
      ] using hg
    | exact?

  have hac4 : a.Coprime 4 := by

    rw [Nat.coprime_comm]

    change Nat.gcd 4 a = 1

    first
    | rw [Nat.gcd_rec, ha4] <;> decide
    | exact?

  exact ⟨a, hac4.mul_right haq, ha4, hJ⟩

end FinalProof.Citadel64ER2
