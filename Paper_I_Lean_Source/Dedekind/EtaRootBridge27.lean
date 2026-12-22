import Dedekind.EtaGauss26_R1

set_option maxHeartbeats 2000000

namespace FinalProof

/-!
TEST 27 — PAPER I, BOUNDED-DENOMINATOR OBSTRUCTION.

Strong, unconditional FORMAL ALGEBRAIC target:
  H ∈ ℚ[[X]], H(0)=1, H² ∈ ℤ[[X]], [X] H²=1
  implies H has unbounded denominators.

We import the actual Lean power-series Gauss lemma from Test 26-R1.
There are no analytic claims or custom axioms in this file.

Separately, a conditional bridge makes the remaining analytic premise
EXPLICIT. Published Streng Proposition 4.6 says that congruence modular
units with rational q-expansions have bounded denominators; that result,
eta modularity, and descent from trivial multiplier are NOT formalized here.
-/

/-- Direct calculation in the actual rational power-series ring. -/
theorem eta_root_first_coefficient_27
    (H : PowerSeries ℚ)
    (h0 : PowerSeries.coeff 0 H = 1)
    (hSq1 : PowerSeries.coeff 1 (H * H) = 1) :
    PowerSeries.coeff 1 H = (1 : ℚ) / 2 := by
  have hc : PowerSeries.constantCoeff H = (1 : ℚ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h0
  have hmul := PowerSeries.coeff_one_mul H H
  rw [hc] at hmul
  linarith

/-- An integral first coefficient contradicts the half-integer obstruction. -/
theorem eta_root_linear_nonintegral_27
    (H : PowerSeries ℚ)
    (h0 : PowerSeries.coeff 0 H = 1)
    (hSq1 : PowerSeries.coeff 1 (H * H) = 1) :
    ¬ ∃ z : ℤ, PowerSeries.coeff 1 H = (z : ℚ) := by
  intro hz
  obtain ⟨z, hz⟩ := hz
  have hhalf := eta_root_first_coefficient_27 H h0 hSq1
  have hrat : (z : ℚ) = (1 : ℚ) / 2 := by
    calc
      (z : ℚ) = PowerSeries.coeff 1 H := hz.symm
      _ = (1 : ℚ) / 2 := hhalf
  have htwo : (2 : ℚ) * (z : ℚ) = 1 := by
    rw [hrat]
    norm_num
  have hint : (2 : ℤ) * z = 1 := by
    exact_mod_cast htwo
  omega

/-- The new unconditional obstruction: no bounded denominators are possible.
    This DOES NOT rely on the external modular-unit theorem. -/
theorem eta_root_unbounded_denominators_27
    (H : PowerSeries ℚ)
    (h0 : PowerSeries.coeff 0 H = 1)
    (hSqIntegral : IntegralSeries26 (H * H))
    (hSq1 : PowerSeries.coeff 1 (H * H) = 1) :
    ¬ BoundedDenominators26 H := by
  intro hBounded
  have hIntCoeffs := gauss_square_coefficients_26 H hBounded hSqIntegral
  exact eta_root_linear_nonintegral_27 H h0 hSq1 (hIntCoeffs 1)

/-- Alternate formulation with an independently supplied integral square R. -/
theorem eta_root_integral_square_obstruction_27
    (H R : PowerSeries ℚ)
    (h0 : PowerSeries.coeff 0 H = 1)
    (hSquare : H * H = R)
    (hRIntegral : IntegralSeries26 R)
    (hR1 : PowerSeries.coeff 1 R = 1) :
    ¬ BoundedDenominators26 H := by
  have hSqInt : IntegralSeries26 (H * H) := by
    rw [hSquare]
    exact hRIntegral
  have hSqOne : PowerSeries.coeff 1 (H * H) = 1 := by
    rw [hSquare]
    exact hR1
  exact eta_root_unbounded_denominators_27 H h0 hSqInt hSqOne

/-- CONDiTIONAL analytic bridge. The premise is the actual missing
    modular-unit-bounded-denominator theorem, not an axiom or a proof of it.
    'trivialCharacter' is not itself an eta character formalization. -/
theorem eta_character_nontrivial_if_modular_unit_bd_27
    (H R : PowerSeries ℚ)
    (trivialCharacter : Prop)
    (h0 : PowerSeries.coeff 0 H = 1)
    (hSquare : H * H = R)
    (hRIntegral : IntegralSeries26 R)
    (hR1 : PowerSeries.coeff 1 R = 1)
    (hAnalyticBridge : trivialCharacter → BoundedDenominators26 H) :
    ¬ trivialCharacter := by
  intro htriv
  have hNoBD := eta_root_integral_square_obstruction_27
    H R h0 hSquare hRIntegral hR1
  exact hNoBD (hAnalyticBridge htriv)

#print axioms FinalProof.eta_root_first_coefficient_27
#print axioms FinalProof.eta_root_linear_nonintegral_27
#print axioms FinalProof.eta_root_unbounded_denominators_27
#print axioms FinalProof.eta_root_integral_square_obstruction_27
#print axioms FinalProof.eta_character_nontrivial_if_modular_unit_bd_27

#check FinalProof.eta_root_unbounded_denominators_27
#check FinalProof.eta_character_nontrivial_if_modular_unit_bd_27

end FinalProof
