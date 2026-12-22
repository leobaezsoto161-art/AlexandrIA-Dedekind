
import Dedekind.EtaPositiveMultiplier50
import Dedekind.ActualGamma0Action44_R3

/-!
# TEST 51 — ETA CONJUGATION BRIDGE

Paper I, Lemma 5.1.
Astra's first formalization obligation.

This module connects the certified positive-matrix
eta transformation to the scaled companion matrix.

No Newman invariance or phase congruence is assumed.

STATUS: Requires successful Lean compilation.
-/

open Complex
open scoped Real

namespace FinalProof

/--
TEST 51 — Scaled action identity.

K_N(gamma)(N*z) = N*gamma(z).
-/
theorem eta_scaled_action_51
    (N a b c d : ℕ) (z : ℂ) :
    (N : ℂ) *
        (((a : ℂ) * z + b) /
          (((N * c : ℕ) : ℂ) * z + d)) =
      (((a : ℂ) * ((N : ℂ) * z) +
          ((N * b : ℕ) : ℂ)) /
        ((c : ℂ) * ((N : ℂ) * z) + d)) := by
  push_cast
  ring

/--
TEST 51 — Equality of square-root factors.

Both companion transformations use exactly the same
automorphy denominator.
-/
theorem eta_sqrt_match_51
    (N c d : ℕ) (z : ℂ) :
    Complex.sqrt
        (((N * c : ℕ) : ℂ) * z + d) =
      Complex.sqrt
        ((c : ℂ) * ((N : ℂ) * z) + d) := by
  congr 1
  push_cast
  ring

/--
TEST 51 — Apply the verified Test 50-R1 theorem
to the two companion matrices:

gamma = [[a,b],[N*c,d]]

K_N   = [[a,N*b],[c,d]].

Both have determinant one.
-/
theorem eta_conjugate_pair_51
    (N a b c d : ℕ)
    (hN : 0 < N)
    (hc : 0 < c)
    (hdet : a * d = N * b * c + 1)
    (z : ℂ)
    (hz : 0 < z.im) :
    EtaPhase48 a b (N * c) d z ∧
      EtaPhase48 a (N * b) c d
        ((N : ℂ) * z) := by

  have hNc : 0 < N * c :=
    Nat.mul_pos hN hc

  have hdetGamma :
      a * d = b * (N * c) + 1 := by
    nlinarith [hdet]

  have hdetK :
      a * d = (N * b) * c + 1 := by
    nlinarith [hdet]

  have hNreal : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast hN

  have hzN :
      0 < (((N : ℂ) * z).im) := by
    simpa [Complex.mul_im] using
      (mul_pos hNreal hz)

  constructor

  · exact eta_positive_matrix_50
      a b (N * c) d
      hNc hdetGamma z hz

  · exact eta_positive_matrix_50
      a (N * b) c d
      hc hdetK ((N : ℂ) * z) hzN

#print axioms eta_scaled_action_51
#print axioms eta_sqrt_match_51
#print axioms eta_conjugate_pair_51

end FinalProof
