import Mathlib

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unusedTactic false

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.style.haveILetI false
set_option linter.unreachableTactic false

/-!
# Theorem 1.11 (Paper I V2): Gauss lemma for bounded-denominator power series
(Streng, Annales Henri Lebesgue 6 (2023), Corollary 4.5.)

Let `A B ∈ ℚ⟦X⟧` have constant coefficient `1` and bounded denominators.
If `A * B ∈ ℤ⟦X⟧`, then `A, B ∈ ℤ⟦X⟧`.

Proof (Mathlib-only): descent on the product of denominator-clearing integers.
Reduction modulo a prime `p` lands in `(ZMod p)⟦X⟧`, an integral domain.
-/

open PowerSeries

namespace FinalProof.GaussLemma

/-- `f ∈ ℤ[[q]]`: every coefficient is an integer. -/
def IntegralSeries (f : ℚ⟦X⟧) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff (R := ℚ) n f = (z : ℚ)

/-- Bounded denominators: a nonzero integer `d` with `d f ∈ ℤ[[q]]`. -/
def BoundedDenominators (f : ℚ⟦X⟧) : Prop :=
  ∃ d : ℤ, d ≠ 0 ∧ ∀ n : ℕ, ∃ z : ℤ,
    (d : ℚ) * PowerSeries.coeff (R := ℚ) n f = (z : ℚ)

abbrev toQ : ℤ →+* ℚ := Int.castRingHom ℚ

lemma coeff_map_toQ (F : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (R := ℚ) n (PowerSeries.map toQ F) =
      ((PowerSeries.coeff (R := ℤ) n F : ℤ) : ℚ) := by
  rw [PowerSeries.coeff_map]
  first | rfl | simp

lemma exists_lift_of_integral {f : ℚ⟦X⟧} (hf : IntegralSeries f) :
    ∃ g : ℤ⟦X⟧, PowerSeries.map toQ g = f := by
  choose z hz using hf
  refine ⟨PowerSeries.mk z, ?_⟩
  ext n
  rw [coeff_map_toQ, hz n, PowerSeries.coeff_mk]

lemma integral_of_lift {f : ℚ⟦X⟧} {g : ℤ⟦X⟧}
    (h : PowerSeries.map toQ g = f) : IntegralSeries f := by
  intro n
  refine ⟨PowerSeries.coeff (R := ℤ) n g, ?_⟩
  rw [← h, coeff_map_toQ]

lemma lift_of_bounded {f : ℚ⟦X⟧} (hf : BoundedDenominators f) :
    ∃ (D : ℕ) (F : ℤ⟦X⟧), 0 < D ∧
      PowerSeries.map toQ F = PowerSeries.C (R := ℚ) (D : ℚ) * f := by
  obtain ⟨d, hd, h⟩ := hf
  have key : ∀ n : ℕ, ∃ w : ℤ,
      ((d.natAbs : ℕ) : ℚ) * PowerSeries.coeff (R := ℚ) n f = (w : ℚ) := by
    intro n
    obtain ⟨z, hz⟩ := h n
    rcases Int.natAbs_eq d with hd' | hd'
    · refine ⟨z, ?_⟩
      have hzabs : d = (d.natAbs : ℤ) := by
        simpa only [Int.natCast_natAbs] using hd'
      have h2 : (d : ℚ) = ((d.natAbs : ℕ) : ℚ) := by
        calc
          (d : ℚ) = ((d.natAbs : ℤ) : ℚ) :=
            congrArg (fun x : ℤ => (x : ℚ)) hzabs
          _ = ((d.natAbs : ℕ) : ℚ) := by
            simp
      rw [← h2]; exact hz
    · refine ⟨-z, ?_⟩
      have h2 : (d : ℚ) = -((d.natAbs : ℕ) : ℚ) := by exact_mod_cast hd'
      rw [h2] at hz
      push_cast
      linarith
  choose w hw using key
  refine ⟨d.natAbs, PowerSeries.mk w, Int.natAbs_pos.2 hd, ?_⟩
  ext n
  rw [coeff_map_toQ, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hw n]

/-- Core domain argument: reduction mod `p` in the integral domain `(ZMod p)⟦X⟧`. -/
lemma prime_dvd_coeffs_of_mul (p : ℕ) [Fact p.Prime] (F G : ℤ⟦X⟧)
    (h : ∀ n, (p : ℤ) ∣ PowerSeries.coeff (R := ℤ) n (F * G)) :
    (∀ n, (p : ℤ) ∣ PowerSeries.coeff (R := ℤ) n F) ∨
      (∀ n, (p : ℤ) ∣ PowerSeries.coeff (R := ℤ) n G) := by
  have hmap : ∀ S : ℤ⟦X⟧, (∀ n, (p : ℤ) ∣ PowerSeries.coeff (R := ℤ) n S) ↔
      PowerSeries.map (Int.castRingHom (ZMod p)) S = 0 := by
    intro S
    constructor
    · intro hS
      ext n
      rw [PowerSeries.coeff_map]
      have h1 := (CharP.intCast_eq_zero_iff (ZMod p) p
        (PowerSeries.coeff (R := ℤ) n S)).2 (hS n)
      simpa using h1
    · intro hS n
      have h1 := congrArg (PowerSeries.coeff (R := ZMod p) n) hS
      rw [PowerSeries.coeff_map] at h1
      have h2 : ((PowerSeries.coeff (R := ℤ) n S : ℤ) : ZMod p) = 0 := by
        simpa using h1
      exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 h2
  have h0 : PowerSeries.map (Int.castRingHom (ZMod p)) (F * G) = 0 := (hmap _).1 h
  rw [map_mul] at h0
  rcases mul_eq_zero.1 h0 with h' | h'
  · exact Or.inl ((hmap F).2 h')
  · exact Or.inr ((hmap G).2 h')

lemma exists_div_of_dvd (p : ℕ) (F : ℤ⟦X⟧)
    (h : ∀ n, (p : ℤ) ∣ PowerSeries.coeff (R := ℤ) n F) :
    ∃ F1 : ℤ⟦X⟧, ∀ n, PowerSeries.coeff (R := ℤ) n F =
      (p : ℤ) * PowerSeries.coeff (R := ℤ) n F1 := by
  choose c hc using h
  exact ⟨PowerSeries.mk c, fun n => by rw [PowerSeries.coeff_mk]; exact hc n⟩

/-- One descent step: if `p` divides every coefficient of `F = D • A`, then `p ∣ D`
and `F / p` clears the smaller denominator `D / p`. -/
lemma divide_step (A : ℚ⟦X⟧) (hA0 : PowerSeries.coeff (R := ℚ) 0 A = 1)
    (p D : ℕ) (hp : p.Prime) (hD : 0 < D) (F : ℤ⟦X⟧)
    (hF : PowerSeries.map toQ F = PowerSeries.C (R := ℚ) (D : ℚ) * A)
    (hdiv : ∀ n, (p : ℤ) ∣ PowerSeries.coeff (R := ℤ) n F) :
    ∃ (D1 : ℕ) (F1 : ℤ⟦X⟧), D = p * D1 ∧ 0 < D1 ∧
      PowerSeries.map toQ F1 = PowerSeries.C (R := ℚ) (D1 : ℚ) * A := by
  have hF0 : PowerSeries.coeff (R := ℤ) 0 F = (D : ℤ) := by
    have h := congrArg (PowerSeries.coeff (R := ℚ) 0) hF
    rw [coeff_map_toQ, PowerSeries.coeff_C_mul, hA0, mul_one] at h
    exact_mod_cast h
  have hpD : (p : ℤ) ∣ (D : ℤ) := by rw [← hF0]; exact hdiv 0
  have hpD' : p ∣ D := by exact_mod_cast hpD
  obtain ⟨D1, hD1⟩ := hpD'
  have hD1pos : 0 < D1 := by
    rcases Nat.eq_zero_or_pos D1 with h0 | h0
    · rw [h0, mul_zero] at hD1; omega
    · exact h0
  obtain ⟨F1, hF1⟩ := exists_div_of_dvd p F hdiv
  refine ⟨D1, F1, hD1, hD1pos, ?_⟩
  ext n
  have h := congrArg (PowerSeries.coeff (R := ℚ) n) hF
  rw [coeff_map_toQ, PowerSeries.coeff_C_mul, hF1 n] at h
  rw [coeff_map_toQ, PowerSeries.coeff_C_mul]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hDq : (D : ℚ) = (p : ℚ) * (D1 : ℚ) := by exact_mod_cast hD1
  push_cast at h
  rw [hDq] at h
  apply mul_left_cancel₀ hp0
  linear_combination h

/-- Descent on `D * E`: conclusion is integrality of both series. -/
theorem descent (A B : ℚ⟦X⟧) (H : ℤ⟦X⟧)
    (hH : PowerSeries.map toQ H = A * B)
    (hA0 : PowerSeries.coeff (R := ℚ) 0 A = 1)
    (hB0 : PowerSeries.coeff (R := ℚ) 0 B = 1) :
    ∀ (k D E : ℕ) (F G : ℤ⟦X⟧), D * E = k → 0 < D → 0 < E →
      PowerSeries.map toQ F = PowerSeries.C (R := ℚ) (D : ℚ) * A →
      PowerSeries.map toQ G = PowerSeries.C (R := ℚ) (E : ℚ) * B →
      (∃ F' : ℤ⟦X⟧, PowerSeries.map toQ F' = A) ∧
        (∃ G' : ℤ⟦X⟧, PowerSeries.map toQ G' = B) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro D E F G hk hD hE hF hG
    by_cases h1 : D * E = 1
    · have hD1 : D = 1 := Nat.dvd_one.1 ⟨E, h1.symm⟩
      have hE1 : E = 1 := Nat.dvd_one.1 ⟨D, by rw [mul_comm]; exact h1.symm⟩
      subst hD1
      subst hE1
      refine ⟨⟨F, ?_⟩, ⟨G, ?_⟩⟩
      · rw [hF]; simp
      · rw [hG]; simp
    · obtain ⟨p, hp, hpDE⟩ := Nat.exists_prime_and_dvd h1
      haveI : Fact p.Prime := ⟨hp⟩
      have hFG : ∀ n, PowerSeries.coeff (R := ℤ) n (F * G) =
          ((D * E : ℕ) : ℤ) * PowerSeries.coeff (R := ℤ) n H := by
        intro n
        have e1 : PowerSeries.map toQ (F * G) =
            PowerSeries.C (R := ℚ) ((D * E : ℕ) : ℚ) * PowerSeries.map toQ H := by
          rw [map_mul, hF, hG, hH, Nat.cast_mul, map_mul]
          ring
        have e2 := congrArg (PowerSeries.coeff (R := ℚ) n) e1
        rw [coeff_map_toQ, PowerSeries.coeff_C_mul, coeff_map_toQ] at e2
        exact_mod_cast e2
      have hdiv : ∀ n, (p : ℤ) ∣ PowerSeries.coeff (R := ℤ) n (F * G) := by
        intro n
        rw [hFG n]
        have hp' : (p : ℤ) ∣ ((D * E : ℕ) : ℤ) := by exact_mod_cast hpDE
        exact Dvd.dvd.mul_right hp' _
      rcases prime_dvd_coeffs_of_mul p F G hdiv with hdF | hdG
      · obtain ⟨D1, F1, hDD, hD1, hF1⟩ := divide_step A hA0 p D hp hD F hF hdF
        have hlt : D1 * E < k := by
          rw [← hk, hDD]
          nlinarith [hp.two_le, Nat.mul_pos hD1 hE]
        exact ih (D1 * E) hlt D1 E F1 G rfl hD1 hE hF1 hG
      · obtain ⟨E1, G1, hEE, hE1, hG1⟩ := divide_step B hB0 p E hp hE G hG hdG
        have hlt : D * E1 < k := by
          rw [← hk, hEE]
          nlinarith [hp.two_le, Nat.mul_pos hD hE1]
        exact ih (D * E1) hlt D E1 F G1 rfl hD hE1 hF hG1

/-- **Theorem 1.11 (Paper I V2; Streng, Cor. 4.5).** -/
theorem gauss_lemma_bounded_denominators (A B : ℚ⟦X⟧)
    (hA0 : PowerSeries.coeff (R := ℚ) 0 A = 1)
    (hB0 : PowerSeries.coeff (R := ℚ) 0 B = 1)
    (hAb : BoundedDenominators A) (hBb : BoundedDenominators B)
    (hAB : IntegralSeries (A * B)) :
    IntegralSeries A ∧ IntegralSeries B := by
  obtain ⟨H, hH⟩ := exists_lift_of_integral hAB
  obtain ⟨D, F, hD, hF⟩ := lift_of_bounded hAb
  obtain ⟨E, G, hE, hG⟩ := lift_of_bounded hBb
  obtain ⟨⟨F', hF'⟩, ⟨G', hG'⟩⟩ :=
    descent A B H hH hA0 hB0 (D * E) D E F G rfl hD hE hF hG
  exact ⟨integral_of_lift hF', integral_of_lift hG'⟩

end FinalProof.GaussLemma
