
import Dedekind.Definitions

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace FinalProof

/-!
Dedekind.Oddness

Universal oddness of the signed sawtooth
and classical finite Dedekind sum.

For every h : ℤ and positive k : ℕ,

    dedekindZ (-h) k = -dedekindZ h k

The mathematical laws are proved from definitions.
No oddness hypothesis is assumed.
-/

theorem neg_remainder_formula
    (z : ℤ) (k : ℕ) (hk : 0 < k) :

    (-z) % (k : ℤ) =
      if z % (k : ℤ) = 0 then
        0
      else
        (k : ℤ) - z % (k : ℤ) := by

  have hkZ : (0 : ℤ) < (k : ℤ) := by
    exact_mod_cast hk

  have hr0 :
      0 ≤ z % (k : ℤ) :=
    Int.emod_nonneg z (by omega)

  have hrlt :
      z % (k : ℤ) < (k : ℤ) :=
    Int.emod_lt_of_pos z hkZ

  by_cases hz : z % (k : ℤ) = 0

  · simp only [hz, if_pos rfl]

    calc
      (-z) % (k : ℤ)
          = ((k : ℤ) - z) % (k : ℤ) :=
              Int.neg_emod_eq_sub_emod
      _ = ((k : ℤ) - z % (k : ℤ))
            % (k : ℤ) := by
              exact (
                Int.sub_emod_emod
                  (k : ℤ) z (k : ℤ)
              ).symm
      _ = 0 := by
            simp [hz]

  · simp only [hz, if_neg]

    calc
      (-z) % (k : ℤ)
          = ((k : ℤ) - z) % (k : ℤ) :=
              Int.neg_emod_eq_sub_emod
      _ = ((k : ℤ) - z % (k : ℤ))
            % (k : ℤ) := by
              exact (
                Int.sub_emod_emod
                  (k : ℤ) z (k : ℤ)
              ).symm
      _ = (k : ℤ) - z % (k : ℤ) := by
            apply Int.emod_eq_of_lt
            · omega
            · omega

theorem sawZ_odd
    (z : ℤ) (k : ℕ) (hk : 0 < k) :
    sawZ (-z) k = -sawZ z k := by

  have hneg :=
    neg_remainder_formula z k hk

  have hkZ : (0 : ℤ) < (k : ℤ) := by
    exact_mod_cast hk

  have hr0 :
      0 ≤ z % (k : ℤ) :=
    Int.emod_nonneg z (by omega)

  have hrlt :
      z % (k : ℤ) < (k : ℤ) :=
    Int.emod_lt_of_pos z hkZ

  by_cases hz : z % (k : ℤ) = 0

  · have hnegzero :
        (-z) % (k : ℤ) = 0 := by
      simpa [hz] using hneg

    simp [sawZ, hz, hnegzero]

  · have hnegvalue :
        (-z) % (k : ℤ) =
          (k : ℤ) - z % (k : ℤ) := by
      simpa [hz] using hneg

    have hnegnonzero :
        (-z) % (k : ℤ) ≠ 0 := by
      rw [hnegvalue]
      omega

    have hkQ : (k : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hk)

    dsimp [sawZ]
    rw [if_neg hnegnonzero, if_neg hz]
    rw [hnegvalue]
    push_cast
    field_simp
    ring

theorem dedekindZ_odd
    (h : ℤ) (k : ℕ) (hk : 0 < k) :
    dedekindZ (-h) k = -dedekindZ h k := by

  unfold dedekindZ
  rw [← Finset.sum_neg_distrib]

  apply Finset.sum_congr rfl
  intro r hr

  have hmul :
      (-h) * (r : ℤ) =
        -(h * (r : ℤ)) := by
    ring

  rw [hmul, sawZ_odd _ _ hk]
  ring

end FinalProof
