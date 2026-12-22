
import Dedekind.EtaRootBridge27

set_option maxHeartbeats 2000000

namespace FinalProof

/-!
DEDEKIND PAPER I — TEST 28-R1

Finite Euler-product factors and their diagonal
power series.

The two power-series definitions requiring
noncomputable infrastructure are now explicitly
declared noncomputable.

This does not introduce mathematical axioms.

The analytic eta-product identification and
modular-unit theorems remain unformalized.
-/

/-- Exact coefficientwise geometric polynomial. -/
def etaFactor28 (N k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n =>
    if n % (k + 1) = 0 ∧ n / (k + 1) < N
    then (1 : ℤ)
    else 0)

/-- Every factor has constant coefficient one. -/
theorem etaFactor28_coeff_zero
    (N k : ℕ) (hN : 1 < N) :
    PowerSeries.coeff 0 (etaFactor28 N k) = 1 := by

  have hpos : 0 < N := by omega
  simp [etaFactor28, hpos]

/-- The first geometric factor contains X. -/
theorem etaFactor28_coeff_one_first
    (N : ℕ) (hN : 1 < N) :
    PowerSeries.coeff 1 (etaFactor28 N 0) = 1 := by

  simp [etaFactor28, hN]

/-- Later factors have no linear term. -/
theorem etaFactor28_coeff_one_later
    (N k : ℕ) :
    PowerSeries.coeff 1
      (etaFactor28 N (k + 1)) = 0 := by

  have hlt : 1 < (k + 1) + 1 := by omega

  have hmod :
      1 % ((k + 1) + 1) = 1 :=
    Nat.mod_eq_of_lt hlt

  simp [etaFactor28, hmod]

/--
Finite product of integer geometric factors.

R1 CORRECTION:
PowerSeries multiplication uses noncomputable
Mathlib infrastructure.
-/
noncomputable def etaPartial28
    (N K : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range K, etaFactor28 N k

/-- Recursion for successive finite products. -/
theorem etaPartial28_succ
    (N K : ℕ) :
    etaPartial28 N (K + 1) =
      etaPartial28 N K * etaFactor28 N K := by

  simp [etaPartial28, Finset.prod_range_succ]

/-- Every finite product has constant coefficient one. -/
theorem etaPartial28_constant
    (N K : ℕ) (hN : 1 < N) :
    PowerSeries.constantCoeff
      (etaPartial28 N K) = 1 := by

  induction K with

  | zero =>
      simp [etaPartial28]

  | succ k ih =>

      have hf :
          PowerSeries.constantCoeff
            (etaFactor28 N k) = 1 := by

        rw [
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply
        ]

        exact etaFactor28_coeff_zero N k hN

      rw [
        etaPartial28_succ,
        map_mul,
        ih,
        hf
      ]

      norm_num

/--
Every nonempty partial product has
linear coefficient one.
-/
theorem etaPartial28_coeff_one
    (N K : ℕ) (hN : 1 < N) :
    PowerSeries.coeff 1
      (etaPartial28 N (K + 1)) = 1 := by

  induction K with

  | zero =>

      simpa [etaPartial28] using
        (etaFactor28_coeff_one_first N hN)

  | succ k ih =>

      rw [
        etaPartial28_succ,
        PowerSeries.coeff_one_mul
      ]

      have hf :
          PowerSeries.constantCoeff
            (etaFactor28 N (k + 1)) = 1 := by

        rw [
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply
        ]

        exact etaFactor28_coeff_zero
          N (k + 1) hN

      have hp :
          PowerSeries.constantCoeff
            (etaPartial28 N (k + 1)) = 1 :=
        etaPartial28_constant N (k + 1) hN

      rw [
        ih,
        hf,
        hp,
        etaFactor28_coeff_one_later N k
      ]

      norm_num

/--
Formal diagonal-series candidate.

Coefficient n is taken from the product of
the first n+1 geometric factors.

R1 CORRECTION:
PowerSeries.coeff is noncomputable.
-/
noncomputable def etaDiagonal28
    (N : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n =>
    PowerSeries.coeff n
      (etaPartial28 N (n + 1)))

/-- The diagonal series has constant coefficient one. -/
theorem etaDiagonal28_coeff_zero
    (N : ℕ) (hN : 1 < N) :
    PowerSeries.coeff 0
      (etaDiagonal28 N) = 1 := by

  have h :=
    etaPartial28_constant N 1 hN

  rw [
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply
  ] at h

  simpa [etaDiagonal28] using h

/-- The diagonal series has linear coefficient one. -/
theorem etaDiagonal28_coeff_one
    (N : ℕ) (hN : 1 < N) :
    PowerSeries.coeff 1
      (etaDiagonal28 N) = 1 := by

  have h :=
    etaPartial28_coeff_one N 1 hN

  simpa [etaDiagonal28] using h

/--
Any normalized rational square root of
the explicit integral diagonal series
has unbounded denominators.

This does not assert the existence of a root.
-/
theorem etaDiagonal28_root_unbounded
    (N : ℕ)
    (hN : 1 < N)
    (H : PowerSeries ℚ)
    (h0 : PowerSeries.coeff 0 H = 1)
    (hSquare :
      H * H = liftRat26 (etaDiagonal28 N)) :
    ¬ BoundedDenominators26 H := by

  have hint :
      IntegralSeries26
        (liftRat26 (etaDiagonal28 N)) := by

    exact ⟨etaDiagonal28 N, rfl⟩

  have hfirst :
      PowerSeries.coeff 1
        (liftRat26 (etaDiagonal28 N)) =
          (1 : ℚ) := by

    have hh :
        ((PowerSeries.coeff 1
          (etaDiagonal28 N) : ℤ) : ℚ) = 1 := by

      exact_mod_cast
        (etaDiagonal28_coeff_one N hN)

    simpa [
      liftRat26,
      PowerSeries.coeff_map
    ] using hh

  exact eta_root_integral_square_obstruction_27
    H
    (liftRat26 (etaDiagonal28 N))
    h0
    hSquare
    hint
    hfirst

#print axioms FinalProof.etaFactor28_coeff_zero
#print axioms FinalProof.etaFactor28_coeff_one_first
#print axioms FinalProof.etaFactor28_coeff_one_later
#print axioms FinalProof.etaPartial28_succ
#print axioms FinalProof.etaPartial28_constant
#print axioms FinalProof.etaPartial28_coeff_one
#print axioms FinalProof.etaDiagonal28_coeff_zero
#print axioms FinalProof.etaDiagonal28_coeff_one
#print axioms FinalProof.etaDiagonal28_root_unbounded

#check FinalProof.etaDiagonal28_root_unbounded

end FinalProof
