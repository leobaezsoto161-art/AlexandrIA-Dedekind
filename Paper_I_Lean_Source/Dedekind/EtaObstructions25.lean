import Dedekind.IntegralKuralNormalization

set_option maxHeartbeats 1800000

namespace FinalProof

/-!
TEST 25 — PAPER I, THEOREMS 5.4 AND 5.6 (ALGEBRAIC OBSTRUCTIONS)

Proposition 3.9 of Curco-Iranzo contains an integral-exponent NECESSARY
condition for a generalized eta quotient to define a modular function
on X_0(N) over C. Our candidate root uses exponents -1/2, +1/2.

Independently, the normalized Fourier series H_N with H_N(0)=1
and H_N(q)^2=R_N(q), where R_N(q)=1+q+O(q^2), has H_N(1)=1/2.
It therefore cannot have all integer coefficients.

THE BOUNDARY IS EXPLICIT:
The 'modular' and 'trivialCharacter' propositions below are arbitrary
propositions. 'hCriterion' and 'hDescent' are HYPOTHESES, not established
published-theorem formalizations. No unconditional modular-character
nontriviality is claimed in this module.
-/

-- The two eta exponents are represented independently of character theory.
-- All unused divisor exponents are zero.
def etaExponent25 (N d : Nat) : Rat :=
  if d = 1 then (-(1 : Rat) / 2)
  else if d = N then ((1 : Rat) / 2)
  else 0

-- Integral eta exponents are impossible at d=1 (for every N).
theorem eta_half_exponent_not_integral_25 (N : Nat) (_hN : 1 < N) :
    ¬ ∃ z : Int, etaExponent25 N 1 = (z : Rat) := by
  rintro ⟨z, hz⟩
  have hrat : (z : Rat) = -(1 : Rat) / 2 := by
    simpa [etaExponent25] using hz.symm
  have hdouble : (2 : Rat) * (z : Rat) = -1 := by
    rw [hrat]
    norm_num
  have hint : (2 : Int) * z = -1 := by
    exact_mod_cast hdouble
  omega

-- This is the exact LOGICAL USE of Curco-Iranzo's necessary condition.
-- hCriterion is deliberately explicit and is NOT an axiom/theorem here.
theorem eta_modularity_obstructed_if_criterion_25
    (N : Nat) (hN : 1 < N) (modularOnX0 : Prop)
    (hCriterion : modularOnX0 →
      ∀ d : Nat, d ∣ N → ∃ z : Int, etaExponent25 N d = (z : Rat)) :
    ¬ modularOnX0 := by
  intro hMod
  exact eta_half_exponent_not_integral_25 N hN (hCriterion hMod 1 (Nat.one_dvd N))

-- This is the full DEPENDENCY SKELETON of Paper I, Theorem 5.4.
-- Both imported analytic bridges remain visible premises.
theorem eta_character_nontrivial_if_analytic_bridges_25
    (N : Nat) (hN : 1 < N) (trivialCharacter modularOnX0 : Prop)
    (hDescent : trivialCharacter → modularOnX0)
    (hCriterion : modularOnX0 →
      ∀ d : Nat, d ∣ N → ∃ z : Int, etaExponent25 N d = (z : Rat)) :
    ¬ trivialCharacter := by
  intro hTrivial
  exact eta_modularity_obstructed_if_criterion_25
    N hN modularOnX0 hCriterion (hDescent hTrivial)

-- Coefficient of q in H(q)^2 equals h_0*h_1+h_1*h_0.
-- The product series R_N has constant coefficient 1 and first
-- coefficient 1 when N>1. We keep those coefficient facts explicit.
theorem eta_root_first_coefficient_25
    (h : Nat → Rat) (r : Nat → Int)
    (h0 : h 0 = 1)
    (r1 : r 1 = 1)
    (hsq1 : h 0 * h 1 + h 1 * h 0 = (r 1 : Rat)) :
    h 1 = (1 : Rat) / 2 := by
  have hlin : h 1 + h 1 = (1 : Rat) := by
    simpa [h0, r1] using hsq1
  linarith

-- Hence H_N cannot have an integral coefficient at q^1.
theorem eta_root_first_coefficient_nonintegral_25
    (h : Nat → Rat) (r : Nat → Int)
    (h0 : h 0 = 1)
    (r1 : r 1 = 1)
    (hsq1 : h 0 * h 1 + h 1 * h 0 = (r 1 : Rat)) :
    ¬ ∃ z : Int, h 1 = (z : Rat) := by
  intro hz
  obtain ⟨z, hz⟩ := hz
  have hhalf := eta_root_first_coefficient_25 h r h0 r1 hsq1
  have hrat : (z : Rat) = (1 : Rat) / 2 := by
    calc
      (z : Rat) = h 1 := hz.symm
      _ = (1 : Rat) / 2 := hhalf
  have hdouble : (2 : Rat) * (z : Rat) = 1 := by
    rw [hrat]
    norm_num
  have hint : (2 : Int) * z = 1 := by
    exact_mod_cast hdouble
  omega

-- Conditional Gauss/bounded-denominator transfer; hIntegralFromBD
-- is EXPLICIT because the required theorem is not yet formalized.
theorem eta_no_bounded_denominators_if_gauss_25
    (h : Nat → Rat) (r : Nat → Int)
    (h0 : h 0 = 1)
    (r1 : r 1 = 1)
    (hsq1 : h 0 * h 1 + h 1 * h 0 = (r 1 : Rat))
    (boundedDenominators : Prop)
    (hIntegralFromBD : boundedDenominators →
      ∀ n : Nat, ∃ z : Int, h n = (z : Rat)) :
    ¬ boundedDenominators := by
  intro hBounded
  exact eta_root_first_coefficient_nonintegral_25
    h r h0 r1 hsq1 (hIntegralFromBD hBounded 1)

#print axioms FinalProof.eta_half_exponent_not_integral_25
#print axioms FinalProof.eta_modularity_obstructed_if_criterion_25
#print axioms FinalProof.eta_character_nontrivial_if_analytic_bridges_25
#print axioms FinalProof.eta_root_first_coefficient_25
#print axioms FinalProof.eta_root_first_coefficient_nonintegral_25
#print axioms FinalProof.eta_no_bounded_denominators_if_gauss_25

#check FinalProof.eta_character_nontrivial_if_analytic_bridges_25
#check FinalProof.eta_no_bounded_denominators_if_gauss_25

end FinalProof
