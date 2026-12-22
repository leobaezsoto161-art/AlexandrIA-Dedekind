/-
  Formalization of Paper I (AI-assisted development).
  Module: Concordance91C.GaussPow              (round 3)

  STATUS: Included in the successful R19 clean-source build.
  Imports: GaussLemma (certified Theorem 1.11), Mathlib.

  CONTENT
   * `bd_of_R3`: the conclusion shape of Batch85G.paperI_theorem_1_10_analytic
     gives GaussLemma.BoundedDenominators.
   * `bd_mul`, `bd_pow`: bounded denominators are closed under products and powers.
   * `integral_of_pow_integral`: if H has constant coefficient 1 and bounded
     denominators, and H^v is integral, then H is integral. This is the
     certified Gauss lemma applied with A = H, B = H^(v-1).
-/
import GaussLemma
import Mathlib

namespace FinalProof.Concordance91C

open PowerSeries FinalProof.GaussLemma

theorem bd_of_R3 (H : PowerSeries ℚ)
    (h : ∃ D : ℕ, D ≠ 0 ∧ ∀ n : ℕ, ∃ a : ℤ, (D : ℚ) * H.coeff n = (a : ℚ)) :
    BoundedDenominators H := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨(D : ℤ), by exact_mod_cast hD, fun n => ?_⟩
  obtain ⟨a, ha⟩ := h n
  exact ⟨a, by push_cast; exact ha⟩

theorem bd_mul {A B : PowerSeries ℚ} (hA : BoundedDenominators A)
    (hB : BoundedDenominators B) : BoundedDenominators (A * B) := by
  obtain ⟨d1, hd1, h1⟩ := hA
  obtain ⟨d2, hd2, h2⟩ := hB
  choose a ha using h1
  choose b hb using h2
  refine ⟨d1 * d2, mul_ne_zero hd1 hd2, fun n =>
    ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2, ?_⟩⟩
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  rw [← ha p.1, ← hb p.2]
  ring

theorem bd_one : BoundedDenominators (1 : PowerSeries ℚ) := by
  refine ⟨1, one_ne_zero, fun n => ?_⟩
  by_cases hn : n = 0
  · exact ⟨1, by rw [hn, PowerSeries.coeff_one, ite_eq_left rfl]; norm_num⟩
  · exact ⟨0, by rw [PowerSeries.coeff_one, ite_eq_right hn]; norm_num⟩

theorem bd_pow {A : PowerSeries ℚ} (hA : BoundedDenominators A) (k : ℕ) :
    BoundedDenominators (A ^ k) := by
  induction k with
  | zero => simpa using bd_one
  | succ k ih => rw [pow_succ]; exact bd_mul ih hA

theorem coeff_zero_pow_of_one (H : PowerSeries ℚ)
    (h0 : PowerSeries.coeff 0 H = 1) (k : ℕ) : PowerSeries.coeff 0 (H ^ k) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, one_pow]

/-- Integrality of a series from integrality of its `v`-th power plus bounded denominators. -/
theorem integral_of_pow_integral (H : PowerSeries ℚ) (v : ℕ) (hv : 0 < v)
    (h0 : PowerSeries.coeff 0 H = 1) (hbd : BoundedDenominators H)
    (hint : IntegralSeries (H ^ v)) : IntegralSeries H := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
  have hAB : IntegralSeries (H * H ^ k) := by
    rw [← pow_succ']
    exact hint
  exact (gauss_lemma_bounded_denominators H (H ^ k) h0 (coeff_zero_pow_of_one H h0 k)
    hbd (bd_pow hbd k) hAB).1

end FinalProof.Concordance91C
