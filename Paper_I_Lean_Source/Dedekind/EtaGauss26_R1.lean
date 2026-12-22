
import Dedekind.EtaObstructions25
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod

set_option maxHeartbeats 2000000

namespace FinalProof

/-!
TEST 26-R1 — POWER SERIES GAUSS LEMMA, PAPER I LEMMA 5.5.
External mathematical reference:
  Marco Streng (2023), Annales Henri Lebesgue 6, 95–116,
  Lemma 4.4, Corollary 4.5 and Proposition 4.6.

Here only the purely ALGEBRAIC implication is formalized:

  F in Q[[X]], bounded denominators, F^2 in Z[[X]]
    --> F in Z[[X]].

PowerSeries.map and ZMod p are actual Mathlib constructions.
No analytic modular-unit theorem is imported, asserted, or axiomatized.

R1 fixes three proof-script problems from failed Test 26.
The eight theorem statements and arithmetic definitions are unchanged.
This remains a CANDIDATE until the Lean kernel verifies it.
-/

noncomputable def liftRat26 : PowerSeries ℤ →+* PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ)

noncomputable def reduce26 (p : ℕ) :
    PowerSeries ℤ →+* PowerSeries (ZMod p) :=
  PowerSeries.map (Int.castRingHom (ZMod p))

/-- Entire series has integral coefficients, with the actual integer series as witness. -/
def IntegralSeries26 (F : PowerSeries ℚ) : Prop :=
  ∃ A : PowerSeries ℤ, liftRat26 A = F

/-- A single positive integer clears *all* denominators. -/
def ClearsDenominators26 (D : ℕ) (F : PowerSeries ℚ) : Prop :=
  ∃ A : PowerSeries ℤ, liftRat26 A = (D : PowerSeries ℚ) * F

def BoundedDenominators26 (F : PowerSeries ℚ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ClearsDenominators26 D F

/-- The scalar-extension embedding of integer formal series is injective. -/
theorem rat_lift_injective_26 : Function.Injective liftRat26 := by
  exact PowerSeries.map_injective (Int.castRingHom ℚ) (by
    intro a b h
    have hcast : (a : ℚ) = (b : ℚ) := by
      simpa using h
    exact_mod_cast hcast)

/-- Zero square in the prime characteristic image forces zero series. -/
theorem reduced_square_zero_26
    (p : ℕ) (hp : Nat.Prime p) (A : PowerSeries ℤ)
    (hsq : reduce26 p (A * A) = 0) :
    reduce26 p A = 0 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hh : (reduce26 p A) * (reduce26 p A) = 0 := by
    simpa only [map_mul] using hsq
  rcases mul_eq_zero.mp hh with h | h
  · exact h
  · exact h

/-- If reduction modulo p vanishes, every integer coefficient is a multiple of p. -/
theorem reduced_zero_coeff_divisible_26
    (p : ℕ) (A : PowerSeries ℤ)
    (hz : reduce26 p A = 0) :
    ∀ n : ℕ, (p : ℤ) ∣ PowerSeries.coeff n A := by
  intro n
  have hcoeff := congrArg (PowerSeries.coeff n) hz
  have hcast : ((PowerSeries.coeff n A : ℤ) : ZMod p) = 0 := by
    simpa [reduce26] using hcoeff
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd
    (PowerSeries.coeff n A) p).mp hcast

/-- Divide the entire integer series by p using coefficient witnesses. -/
theorem integer_series_divisible_26
    (p : ℕ) (A : PowerSeries ℤ)
    (hcoeff : ∀ n : ℕ, (p : ℤ) ∣ PowerSeries.coeff n A) :
    ∃ B : PowerSeries ℤ, A = (p : PowerSeries ℤ) * B := by
  classical
  have hwitness : ∀ n : ℕ, ∃ b : ℤ,
      PowerSeries.coeff n A = (p : ℤ) * b := by
    intro n
    obtain ⟨b, hb⟩ := hcoeff n
    exact ⟨b, hb⟩
  choose b hb using hwitness
  refine ⟨PowerSeries.mk b, ?_⟩
  apply PowerSeries.ext
  intro n
  simpa only [PowerSeries.coeff_natCast_mul, PowerSeries.coeff_mk]
    using hb n

/-- Clearing a denominator and knowing that the square is integral
    yields an integer-series identity before reducing modulo p. -/
theorem cleared_square_identity_26
    (D : ℕ) (F : PowerSeries ℚ) (A B : PowerSeries ℤ)
    (hA : liftRat26 A = (D : PowerSeries ℚ) * F)
    (hSq : liftRat26 B = F * F) :
    A * A = (D : PowerSeries ℤ)^2 * B := by
  apply rat_lift_injective_26
  calc
    liftRat26 (A * A) = liftRat26 A * liftRat26 A := by
      exact map_mul liftRat26 A A
    _ = ((D : PowerSeries ℚ) * F) * ((D : PowerSeries ℚ) * F) := by
      rw [hA]
    _ = (D : PowerSeries ℚ)^2 * (F * F) := by ring
    _ = liftRat26 ((D : PowerSeries ℤ)^2 * B) := by
      rw [← hSq]
      simp only [map_mul, map_pow, map_natCast]

/-- One prime factor of any denominator can be removed, by reducing
    the cleared square identity modulo that prime. -/
theorem remove_prime_denominator_26
    (D p : ℕ) (F : PowerSeries ℚ)
    (hp : Nat.Prime p) (hpD : p ∣ D)
    (hclear : ClearsDenominators26 D F)
    (hSq : IntegralSeries26 (F * F)) :
    ∃ k : ℕ, D = p * k ∧ ClearsDenominators26 k F := by
  obtain ⟨A, hA⟩ := hclear
  obtain ⟨B, hB⟩ := hSq
  obtain ⟨k, hk⟩ := hpD
  have hAA : A * A = (D : PowerSeries ℤ)^2 * B :=
    cleared_square_identity_26 D F A B hA hB
  have hDmod : reduce26 p (D : PowerSeries ℤ) = 0 := by
    have hzero : (D : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff D p).mpr ⟨k, hk⟩
    calc
      reduce26 p (D : PowerSeries ℤ)
          = (D : PowerSeries (ZMod p)) := by
              exact map_natCast (reduce26 p) D
      _ = PowerSeries.C (D : ZMod p) := by
              exact (map_natCast (PowerSeries.C : ZMod p →+* PowerSeries (ZMod p)) D).symm
      _ = 0 := by simp [hzero]
  have hmodsquare : reduce26 p (A * A) = 0 := by
    have hm := congrArg (fun X : PowerSeries ℤ => reduce26 p X) hAA
    simpa only [map_mul, map_pow, hDmod, zero_pow,
                pow_two, zero_mul] using hm
  have hmodA : reduce26 p A = 0 :=
    reduced_square_zero_26 p hp A hmodsquare
  obtain ⟨Bsmall, hBsmall⟩ := integer_series_divisible_26 p A
    (reduced_zero_coeff_divisible_26 p A hmodA)
  have hcancel : (p : PowerSeries ℚ) * liftRat26 Bsmall =
      (p : PowerSeries ℚ) * ((k : PowerSeries ℚ) * F) := by
    calc
      (p : PowerSeries ℚ) * liftRat26 Bsmall
          = liftRat26 ((p : PowerSeries ℤ) * Bsmall) := by
            simp only [map_mul, map_natCast]
      _ = liftRat26 A := by rw [← hBsmall]
      _ = (D : PowerSeries ℚ) * F := hA
      _ = (p : PowerSeries ℚ) * ((k : PowerSeries ℚ) * F) := by
        rw [hk]
        push_cast
        ring
  have hpne : (p : PowerSeries ℚ) ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (PowerSeries.coeff 0) hzero
    have hprime : p ≠ 0 := hp.ne_zero
    simp at hcoeff
    exact hprime (by exact_mod_cast hcoeff)
  have hsmall : liftRat26 Bsmall = (k : PowerSeries ℚ) * F :=
    mul_left_cancel₀ hpne hcancel
  exact ⟨k, hk, Bsmall, hsmall⟩

/-- Full arithmetic Gauss lemma needed by Paper I, Lemma 5.5.
    This removes Test 25's arbitrary bounded-denominator-to-integrality
    premise; no analytic statement is claimed. -/
theorem gauss_square_integrality_26
    (F : PowerSeries ℚ)
    (hBounded : BoundedDenominators26 F)
    (hSq : IntegralSeries26 (F * F)) :
    IntegralSeries26 F := by
  obtain ⟨D, hDpos, hclear⟩ := hBounded
  have aux : ∀ D : ℕ, 0 < D →
      ∀ F : PowerSeries ℚ, ClearsDenominators26 D F →
      IntegralSeries26 (F * F) → IntegralSeries26 F := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro hDpos F hclear hSq
      by_cases hD1 : D = 1
      · obtain ⟨A, hA⟩ := hclear
        refine ⟨A, ?_⟩
        simpa [hD1] using hA
      · obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd hD1
        obtain ⟨k, hk, hksmall⟩ :=
          remove_prime_denominator_26 D p F hp hpD hclear hSq
        have hkpos : 0 < k := by
          by_contra hh
          have : k = 0 := by omega
          simp [this] at hk
          omega
        have hklt : k < D := by
          have hpk : 1 * k < p * k :=
            mul_lt_mul_of_pos_right hp.one_lt hkpos
          simpa [hk] using hpk
        exact ih k hklt hkpos F hksmall hSq
  exact aux D hDpos F hclear hSq

/-- Coefficient formulation of the full Gauss lemma. -/
theorem gauss_square_coefficients_26
    (F : PowerSeries ℚ)
    (hBounded : BoundedDenominators26 F)
    (hSq : IntegralSeries26 (F * F)) :
    ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n F = (z : ℚ) := by
  obtain ⟨A, hA⟩ := gauss_square_integrality_26 F hBounded hSq
  intro n
  refine ⟨PowerSeries.coeff n A, ?_⟩
  have hh := congrArg (PowerSeries.coeff n) hA
  simpa [liftRat26] using hh.symm

#print axioms FinalProof.rat_lift_injective_26
#print axioms FinalProof.reduced_square_zero_26
#print axioms FinalProof.reduced_zero_coeff_divisible_26
#print axioms FinalProof.integer_series_divisible_26
#print axioms FinalProof.cleared_square_identity_26
#print axioms FinalProof.remove_prime_denominator_26
#print axioms FinalProof.gauss_square_integrality_26
#print axioms FinalProof.gauss_square_coefficients_26

#check FinalProof.gauss_square_integrality_26
#check FinalProof.gauss_square_coefficients_26

end FinalProof

