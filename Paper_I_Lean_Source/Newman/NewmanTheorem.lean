import Newman.CuspExtension
import Newman.Holomorphy
import Newman.Dirichlet
import Mathlib.Tactic

open scoped BigOperators
open FinalProof.Newman76H FinalProof.Newman76I FinalProof.Newman76J
open FinalProof.Newman76K FinalProof.Newman76L FinalProof.Newman76M FinalProof.Newman76S
namespace FinalProof.Newman76T
set_option maxHeartbeats 8000000

/-- Newman criterion: explicit analytic and arithmetic formulation. -/
theorem paperI_theorem_1_8 (N : ℕ) (r : ℕ → ℤ) (k : ℤ)
    (hN : 1 < N) (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r)
    (hR : exponentSum N r = 2*k) :
    ∃ χ : DirichletCharacter ℤ N,
      AnalyticOnNhd ℂ (etaQuotient N r) UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, etaQuotient N r z ≠ 0) ∧
      (∀ (a b c d : ℤ), (N : ℤ) ∣ c → a*d-b*c=1 → ∀ z : ℂ, 0 < z.im →
        etaQuotient N r (((a : ℂ)*z+(b : ℂ))/((c : ℂ)*z+(d : ℂ))) =
          (χ (d : ZMod N) : ℂ)*((c : ℂ)*z+(d : ℂ))^k*etaQuotient N r z) ∧
      (∀ (a b c d : ℤ), (N : ℤ) ∣ c → (d : ZMod N) = 1 → a*d-b*c=1 →
        ∀ z : ℂ, 0 < z.im →
          etaQuotient N r (((a : ℂ)*z+(b : ℂ))/((c : ℂ)*z+(d : ℂ))) =
            ((c : ℂ)*z+(d : ℂ))^k*etaQuotient N r z) ∧
      (∀ (e : ℕ), N.Coprime e → Odd e → χ (e : ZMod N) = jacobiSym (characterNumerator N r k) e) ∧
      ((characterNumerator N r k : ℚ) =
        ((-1 : ℚ)^k * ∏ δ ∈ N.divisors, (δ : ℚ)^r δ) *
          (∏ δ ∈ N.divisors, (δ : ℚ)^(-r δ).toNat)^2) ∧
      (∀ (a b c d : ℤ), a*d-b*c=1 → ∃ m : ℕ, ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
        ∀ z : ℂ, 0 < z.im → H (Function.Periodic.qParam (N : ℝ) z) =
          Function.Periodic.qParam (N : ℝ) z ^ m * slash N r k a b c d z) ∧
      (IsSquare ((-1 : ℚ)^k * ∏ δ ∈ N.divisors, (δ : ℚ)^r δ) → χ = 1) ∧
      (k = 0 → IsSquare (∏ δ ∈ N.divisors, (δ : ℚ)^r δ) →
        ∀ (a b c d : ℤ), (N : ℤ) ∣ c → a*d-b*c=1 → ∀ z : ℂ, 0 < z.im →
          etaQuotient N r (((a : ℂ)*z+(b : ℂ))/((c : ℂ)*z+(d : ℂ))) = etaQuotient N r z) := by
  classical
  have hp : 0 < N := by omega
  let : NeZero N := ⟨ne_of_gt hp⟩
  let χ := etaCharacter N r k hp hA hB hR
  have han := eta_quotient_analytic_nonzero N r
  refine ⟨χ, han.1, han.2, ?_, ?_, ?_, character_square_class N r k, ?_, ?_, ?_⟩
  · intro a b c d hc hd z hz
    exact (bundled_transform N r k hp hA hB hR a b c d hc hd z hz).2
  · intro a b c d hc h1 hd z hz
    have ht := (bundled_transform N r k hp hA hB hR a b c d hc hd z hz).2
    rw [h1, map_one, Int.cast_one, one_mul] at ht
    exact ht
  · intro e he ho
    have hg : (e : ℤ).gcd (N : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast, Nat.gcd_comm]; exact he
    change etaCharacter N r k hp hA hB hR (e : ZMod N) = _
    rw [← Int.cast_natCast, etaCharacter_intCast N r k hp hA hB hR (e : ℤ) hg,
      signed_character_nat N e r k hp he hA hB hR]
    exact level_character_odd N e r k he ho
  · intro a b c d hd
    exact cusp_finite_pole N r k a b c d hp hA hB hR hd
  · exact rational_square_principal N r k hp hA hB hR
  · intro hk hs a b c d hc hd z hz
    have hs' : IsSquare ((-1 : ℚ)^k * ∏ δ ∈ N.divisors, (δ : ℚ)^r δ) := by
      simpa [hk] using hs
    obtain ⟨v,hv⟩ := hc
    have hg : d.gcd (N : ℤ) = 1 := by
      apply bezout_gcd d (N : ℤ) a (b*v)
      have hd' := hd
      rw [hv] at hd'
      linear_combination hd'
    have hj := square_numerator_unit N r k hp hA hB hR (rational_square_numerator N r k hp hs') d hg
    have ht := (bundled_transform N r k hp hA hB hR a b c d ⟨v,hv⟩ hd z hz).2
    rw [etaCharacter_intCast N r k hp hA hB hR d hg, hj, Int.cast_one, one_mul, hk, zpow_zero, one_mul] at ht
    exact ht

end FinalProof.Newman76T
