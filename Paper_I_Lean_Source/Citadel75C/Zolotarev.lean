import Citadel75B.InversionSign
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

-- Test 92-R3: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unnecessarySeqFocus false

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unreachableTactic false

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unusedTactic false

open Finset
open scoped BigOperators

namespace FinalProof.Citadel75C

open FinalProof.Citadel75B

set_option maxHeartbeats 600000

/-- Zolotarev's lemma for the actual finite modular
    inversion count.

    The proof uses the existing Vandermonde
    permutation identity and Euler's criterion.

    All intermediate representation identities
    are local to this theorem. -/
theorem paperI_zolotarev
    (u p : ℕ)
    [hp : Fact (Nat.Prime p)]
    (hodd : Odd p)
    (hc : u.Coprime p) :
    (-1 : ℤ) ^ modularInversionCount u p =
      legendreSym p (u : ℤ) := by

  classical

  have hp0 : 0 < p := hp.out.pos

  have hp2 : 2 < p := by
    have hprime := hp.out.two_le
    obtain ⟨k, hk⟩ := hodd
    omega

  let σ : Equiv.Perm (Fin p) :=
    modularPermutation u p hp0 hc

  let a : ZMod p := (u : ZMod p)

  let x : Fin p → ZMod p :=
    fun i => (i.val : ZMod p)

  -- ========================================================
  -- 1. The residue embedding is injective.
  -- ========================================================

  have hx : Function.Injective x := by

    intro i j hij

    have hm :
        i.val ≡ j.val [MOD p] :=
      (ZMod.natCast_eq_natCast_iff
        i.val j.val p).mp hij

    apply Fin.ext

    change i.val % p = j.val % p at hm

    simpa only [
      Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt
    ] using hm

  -- ========================================================
  -- 2. The certified permutation is multiplication by a.
  -- ========================================================

  have hσ (i : Fin p) :
      x (σ i) = a * x i := by

    change
      (((modularPermutation u p hp0 hc i).val
        : ℕ) : ZMod p) =
      (u : ZMod p) * (i.val : ZMod p)

    rw [modularPermutation_apply]

    push_cast

    simp

  -- ========================================================
  -- 3. The exact Vandermonde product.
  -- ========================================================

  let V : ZMod p :=
    ∏ i : Fin p,
      ∏ j ∈ Finset.Ioi i,
        (x j - x i)

  have hV : V ≠ 0 := by

    unfold V

    apply Finset.prod_ne_zero_iff.mpr

    intro i hi

    apply Finset.prod_ne_zero_iff.mpr

    intro j hj

    apply sub_ne_zero.mpr

    intro h

    have hji : j = i := hx h

    have hij : i < j :=
      Finset.mem_Ioi.mp hj

    exact hij.ne hji.symm

  have hanti (i j : Fin p) :
      x j - x i = -(x i - x j) := by
    ring

  have hVsign :
      (∏ i : Fin p,
        ∏ j ∈ Finset.Ioi i,
          (x (σ j) - x (σ i))) =
      ((σ.sign : ℤ) : ZMod p) * V := by

    exact
      Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod
        σ
        (f := fun i j => x j - x i)
        hanti

  -- ========================================================
  -- 4. Count the triangular product's factors.
  --
  -- Work locally with the exact cardinalities
  -- of the upper intervals in Fin n.
  -- ========================================================

  have hcard :
      ∀ n : ℕ,
        2 * (∑ i : Fin n, (Finset.Ioi i).card) =
          n * (n - 1) := by
    intro n

    have hIoi (i : Fin n) :
        (Finset.Ioi i).card =
          n - (i.val + 1) := by
      simp [Fin.card_Ioi] <;> omega

    have hsum :
        ∀ m : ℕ,
          2 * (∑ i : Fin m, (m - (i.val + 1))) =
            m * (m - 1) := by
      intro m
      induction m with
      | zero =>
          simp
      | succ m ih =>
          rw [Fin.sum_univ_succ]
          simp only [
            Fin.val_zero,
            Fin.val_succ,
            Nat.zero_add
          ]
          have htail :
              (∑ i : Fin m,
                (m + 1 - (i.val + 1 + 1))) =
              ∑ i : Fin m,
                (m - (i.val + 1)) := by
            apply Finset.sum_congr rfl
            intro i hi
            omega
          rw [htail]
          have hzero : m + 1 - 1 = m := by
            omega
          rw [hzero]
          rw [Nat.mul_add, ih]
          cases m with
          | zero =>
              simp
          | succ k =>
              simp only [Nat.succ_sub_one]
              ring

    simpa only [hIoi] using hsum n

  have hcount :
      (∑ i : Fin p, (Finset.Ioi i).card) =
        p * (p / 2) := by
    have hh := hcard p

    have hsplit : 2 * (p / 2) = p - 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega

    have hmul :
        2 * (p * (p / 2)) = p * (p - 1) := by
      rw [← hsplit]
      ring

    omega

  have hfactor (i j : Fin p) :
      x (σ j) - x (σ i) =
        a * (x j - x i) := by
    rw [hσ, hσ]
    ring

  have hVscale :
      (∏ i : Fin p,
        ∏ j ∈ Finset.Ioi i,
          (x (σ j) - x (σ i))) =
        a ^ (p * (p / 2)) * V := by
    simp_rw [
      hfactor,
      Finset.prod_mul_distrib,
      Finset.prod_const
    ]
    rw [Finset.prod_pow_eq_pow_sum, hcount] <;> rfl

  have hsign :
      ((σ.sign : ℤ) : ZMod p) =
        a ^ (p * (p / 2)) := by
    apply mul_right_cancel₀ hV
    exact hVsign.symm.trans hVscale

  have hfrob (b : ZMod p) :
      b ^ p = b := by
    first
    | exact ZMod.pow_card b
    | exact ZMod.pow_card p b
    | simpa [ZMod.card] using FiniteField.pow_card b
    | exact?

  have hpower :
      a ^ (p * (p / 2)) =
        a ^ (p / 2) := by
    rw [Nat.mul_comm p (p / 2), pow_mul]
    exact hfrob _

  have heuler :
      ((legendreSym p (u : ℤ) : ℤ) : ZMod p) =
        a ^ (p / 2) := by
    simpa [a] using legendreSym.eq_pow p (u : ℤ)

  have hfield :
      ((σ.sign : ℤ) : ZMod p) =
        ((legendreSym p (u : ℤ) : ℤ) : ZMod p) := by
    exact hsign.trans (hpower.trans heuler.symm)

  have ha : a ≠ 0 := by
    intro hz
    have hd : p ∣ u := by
      exact (ZMod.natCast_eq_zero_iff u p).mp hz
    have hg : Nat.gcd u p = p := by
      first
      | exact Nat.gcd_eq_right hd
      | exact?
    have hc1 : Nat.gcd u p = 1 := hc
    omega

  have hu : ((u : ℤ) : ZMod p) ≠ 0 := by
    simpa [a] using ha

  have hleg :
      legendreSym p (u : ℤ) = 1 ∨
        legendreSym p (u : ℤ) = -1 := by
    exact legendreSym.eq_one_or_neg_one p hu

  have hinv :
      (σ.sign : ℤ) =
        (-1 : ℤ) ^ modularInversionCount u p := by
    exact modular_inversion_sign u p hp0 hc

  have hsgn :
      (σ.sign : ℤ) = 1 ∨
        (σ.sign : ℤ) = -1 := by
    rw [hinv]
    exact neg_one_pow_eq_or ℤ _

  have hdistinct :
      (1 : ZMod p) ≠ -1 := by
    exact ZMod.ne_neg_self hodd one_ne_zero

  have hint :
      (σ.sign : ℤ) =
        legendreSym p (u : ℤ) := by
    rcases hsgn with hs | hs <;>
      rcases hleg with hl | hl
    · rw [hs, hl]
    · exfalso
      rw [hs, hl] at hfield
      exact hdistinct (by simpa using hfield)
    · exfalso
      rw [hs, hl] at hfield
      exact hdistinct (by simpa using hfield.symm)
    · rw [hs, hl]

  exact hinv.symm.trans hint

end FinalProof.Citadel75C
