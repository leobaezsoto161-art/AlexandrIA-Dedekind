import Concordance91C.GenEtaBridge
import Newman.NewmanTheorem

noncomputable section
open scoped BigOperators Real
namespace FinalProof.Batch87
open Concordance91C Newman76H

/-- Convert the five manuscript conditions to the integer Newman hypotheses. -/
theorem integer_conditions (N : ℕ) (r : ℕ → ℚ)
    (hi : CondI N r) (hii : CondII N r) (hiii : CondIII N r)
    (hiv : CondIV N r) (hv : CondV N r) :
    ∃ e : ℕ → ℤ, (∀ δ ∈ N.divisors, r δ = (e δ : ℚ)) ∧
      24 ∣ firstSum N e ∧ 24 ∣ secondSum N e ∧
      exponentSum N e = 0 ∧ IsSquare (∏ δ ∈ N.divisors, (δ : ℚ) ^ e δ) := by
  classical
  let e : ℕ → ℤ := fun δ => if h : δ ∈ N.divisors then Classical.choose (hi δ h) else 0
  have he : ∀ δ ∈ N.divisors, r δ = (e δ : ℚ) := by
    intro δ hδ
    simpa only [e, dite_eq_left hδ] using Classical.choose_spec (hi δ hδ)
  have hA : (firstSum N e : ℚ) = ∑ δ ∈ N.divisors, (δ : ℚ) * r δ := by
    simp only [firstSum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro δ hδ
    rw [he δ hδ]
  have hB : (secondSum N e : ℚ) = ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℚ) * r δ := by
    simp only [secondSum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro δ hδ
    rw [he δ hδ]
  have hR : (exponentSum N e : ℚ) = ∑ δ ∈ N.divisors, r δ := by
    simp only [exponentSum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro δ hδ
    exact (he δ hδ).symm
  obtain ⟨a, ha⟩ := hii
  obtain ⟨b, hb⟩ := hiii
  have hAi : firstSum N e = 24*a := by exact_mod_cast hA.trans ha
  have hBi : secondSum N e = 24*b := by exact_mod_cast hB.trans hb
  have hRi : exponentSum N e = 0 := by exact_mod_cast hR.trans hiv
  obtain ⟨q, hq⟩ := hv
  have hprod : ((∏ δ ∈ N.divisors, (δ : ℚ) ^ e δ : ℚ) : ℝ) =
      ∏ δ ∈ N.divisors, (δ : ℝ) ^ ((r δ : ℚ) : ℝ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro δ hδ
    rw [he δ hδ]
    simp only [Rat.cast_intCast, Real.rpow_intCast]
  have hs : (∏ δ ∈ N.divisors, (δ : ℚ) ^ e δ) = q*q := by
    have h := hprod.trans hq
    rw [pow_two] at h
    exact_mod_cast h
  exact ⟨e, he, ⟨a,hAi⟩, ⟨b,hBi⟩, hRi, ⟨q,hs⟩⟩

end FinalProof.Batch87
