
import Dedekind.EtaEuler28_R1

set_option maxHeartbeats 2000000

namespace FinalProof

/-!
DEDEKIND PAPER I — TEST 29-R1

Universal coefficient stabilization for the
finite Euler products introduced in Test 28-R1.

The original Test 29 contained an incorrectly
resolved reference to Finset.antidiagonal.

This version uses PowerSeries.coeff_mul and
Finset.HasAntidiagonal.mem_antidiagonal.

The analytic identification with the eta function
is not established in this test.

The eta-character and modular-unit descent
remain separate mathematical obligations.
-/


/--
A geometric factor has no nonconstant terms
below its first positive exponent.
-/
theorem etaFactor28_high_zero_29
    (N k n : ℕ)
    (hpos : 0 < n)
    (hn : n < k + 1) :
    PowerSeries.coeff n
      (etaFactor28 N k) = 0 := by

  have hmod :
      n % (k + 1) = n :=
    Nat.mod_eq_of_lt hn

  have hne : n ≠ 0 :=
    Nat.ne_of_gt hpos

  simp [etaFactor28, hmod, hne]


/--
Multiplication by a sufficiently late
Euler factor preserves the coefficient
of degree n.
-/
theorem etaFactor28_preserves_low_coeff_29
    (N k n : ℕ)
    (hN : 1 < N)
    (hn : n < k + 1)
    (P : PowerSeries ℤ) :
    PowerSeries.coeff n
      (P * etaFactor28 N k) =
    PowerSeries.coeff n P := by

  classical

  calc

    PowerSeries.coeff n
        (P * etaFactor28 N k) =
      PowerSeries.coeff n P *
        PowerSeries.coeff 0
          (etaFactor28 N k) := by

        rw [PowerSeries.coeff_mul]

        apply Finset.sum_eq_single (n, 0)

        · intro p hp hne

          have hsum :
              p.1 + p.2 = n :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp hp

          have hpos :
              0 < p.2 := by

            by_contra hnot

            have hz : p.2 = 0 :=
              Nat.eq_zero_of_not_pos hnot

            have hx : p.1 = n := by
              omega

            exact hne (Prod.ext hx hz)

          have hlt :
              p.2 < k + 1 := by
            omega

          have hz :=
            etaFactor28_high_zero_29
              N k p.2 hpos hlt

          simp [hz]

        · intro hnot

          have hmem :
              (n, 0) ∈
                Finset.HasAntidiagonal.antidiagonal n :=
            Finset.HasAntidiagonal.mem_antidiagonal.mpr
              (by simp)

          exact (hnot hmem).elim

    _ = PowerSeries.coeff n P := by

      rw [etaFactor28_coeff_zero N k hN]

      ring


/--
Adding the next Euler factor preserves
all coefficients below degree K+1.
-/
theorem etaPartial28_stability_step_29
    (N K n : ℕ)
    (hN : 1 < N)
    (hn : n < K + 1) :
    PowerSeries.coeff n
      (etaPartial28 N (K + 1)) =
    PowerSeries.coeff n
      (etaPartial28 N K) := by

  rw [etaPartial28_succ]

  exact etaFactor28_preserves_low_coeff_29
    N K n hN hn
    (etaPartial28 N K)


/--
Universal coefficient stabilization.

Once at least n+1 factors are present,
the coefficient of degree n never changes.
-/
theorem etaPartial28_stabilizes_29
    (N n K : ℕ)
    (hN : 1 < N)
    (hK : n + 1 ≤ K) :
    PowerSeries.coeff n
      (etaPartial28 N K) =
    PowerSeries.coeff n
      (etaPartial28 N (n + 1)) := by

  induction K, hK using Nat.le_induction with

  | base =>
      rfl

  | succ K hbound ih =>

      calc

        PowerSeries.coeff n
            (etaPartial28 N (K + 1)) =
          PowerSeries.coeff n
            (etaPartial28 N K) :=
          etaPartial28_stability_step_29
            N K n hN (by omega)

        _ = PowerSeries.coeff n
              (etaPartial28 N (n + 1)) := ih


/--
Every sufficiently long finite product
agrees with the diagonal power series
at the selected coefficient.
-/
theorem etaPartial28_eq_diagonal_coeff_29
    (N n K : ℕ)
    (hN : 1 < N)
    (hK : n + 1 ≤ K) :
    PowerSeries.coeff n
      (etaPartial28 N K) =
    PowerSeries.coeff n
      (etaDiagonal28 N) := by

  simpa [etaDiagonal28] using
    (etaPartial28_stabilizes_29
      N n K hN hK)


/--
If K ≤ L, the first K coefficients of
the two finite Euler products agree.
-/
theorem etaPartial28_prefix_agreement_29
    (N K L : ℕ)
    (hN : 1 < N)
    (hKL : K ≤ L) :
    ∀ n, n < K →
      PowerSeries.coeff n
        (etaPartial28 N K) =
      PowerSeries.coeff n
        (etaPartial28 N L) := by

  intro n hn

  have hk : n + 1 ≤ K := by
    omega

  have hl : n + 1 ≤ L := by
    omega

  calc

    PowerSeries.coeff n
        (etaPartial28 N K) =
      PowerSeries.coeff n
        (etaPartial28 N (n + 1)) :=
      etaPartial28_stabilizes_29
        N n K hN hk

    _ = PowerSeries.coeff n
          (etaPartial28 N L) :=
      (etaPartial28_stabilizes_29
        N n L hN hl).symm


#check FinalProof.etaPartial28_stabilizes_29
#check FinalProof.etaPartial28_prefix_agreement_29

#print axioms FinalProof.etaFactor28_high_zero_29
#print axioms FinalProof.etaFactor28_preserves_low_coeff_29
#print axioms FinalProof.etaPartial28_stability_step_29
#print axioms FinalProof.etaPartial28_stabilizes_29
#print axioms FinalProof.etaPartial28_eq_diagonal_coeff_29
#print axioms FinalProof.etaPartial28_prefix_agreement_29

end FinalProof
