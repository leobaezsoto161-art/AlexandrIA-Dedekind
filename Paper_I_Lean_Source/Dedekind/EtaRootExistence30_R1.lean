
import Dedekind.EtaStabilization29_R1
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution

set_option maxHeartbeats 2000000

namespace FinalProof

/-!
TEST 30-R1 — FORMAL ETA ROOT.

For a rational power series R with constant coefficient 1,
we construct its normalized square root using Mathlib's
formal binomial series.

We then specialize this construction to etaDiagonal28,
prove uniqueness, establish the coefficient 1/2,
and apply the previously verified denominator obstruction.

The complex analytic eta quotient and modular-unit
descent remain separate mathematical obligations.
-/

/-- Formal normalized square root. -/
noncomputable def formalSqrt30
    (R : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.subst (R - 1)
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))


/-- The formal square root has constant coefficient one. -/
theorem formalSqrt30_coeff_zero
    (R : PowerSeries ℚ)
    (hR : PowerSeries.constantCoeff R = 1) :
    PowerSeries.coeff 0 (formalSqrt30 R) = 1 := by

  have hz :
      PowerSeries.constantCoeff (R - 1) = 0 := by
    simp [hR]

  have hz' :
      MvPowerSeries.constantCoeff (R - 1) = 0 := by
    simpa only [PowerSeries.constantCoeff_eq] using hz

  have hsub :
      MvPowerSeries.constantCoeff
        (PowerSeries.subst (R - 1)
          (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) = 1 := by

    simpa using
      (PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        hz'
        (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)))

  simpa only [
    PowerSeries.coeff_zero_eq_constantCoeff_apply,
    formalSqrt30,
    PowerSeries.constantCoeff_eq
  ] using hsub


/-- The constructed formal root squares exactly to R. -/
theorem formalSqrt30_square
    (R : PowerSeries ℚ)
    (hR : PowerSeries.constantCoeff R = 1) :
    formalSqrt30 R * formalSqrt30 R = R := by

  let A : PowerSeries ℚ := R - 1

  let B : PowerSeries ℚ :=
    PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)

  have hA0 :
      PowerSeries.constantCoeff A = 0 := by
    dsimp [A]
    simp [hR]

  have hA : PowerSeries.HasSubst A :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hA0

  have hB :
      B * B = (1 + PowerSeries.X : PowerSeries ℚ) := by

    dsimp [B]

    calc
      PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) *
          PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
        PowerSeries.binomialSeries ℚ
          ((1 / 2 : ℚ) + (1 / 2 : ℚ)) :=

          (PowerSeries.binomialSeries_add
            (A := ℚ)
            (1 / 2 : ℚ)
            (1 / 2 : ℚ)).symm

      _ = PowerSeries.binomialSeries ℚ (1 : ℚ) := by
        norm_num

      _ = (1 + PowerSeries.X : PowerSeries ℚ) := by
        simpa using
          (PowerSeries.binomialSeries_nat
            (R := ℚ) (A := ℚ) 1)

  have hOne :
      PowerSeries.subst A (1 : PowerSeries ℚ) = 1 := by

    simpa using
      (PowerSeries.subst_C (a := A) (1 : ℚ))

  calc

    formalSqrt30 R * formalSqrt30 R =
        PowerSeries.subst A (B * B) := by

      simpa only [formalSqrt30, A, B] using
        (PowerSeries.subst_mul hA B B).symm

    _ = PowerSeries.subst A
          ((1 : PowerSeries ℚ) +
           (PowerSeries.X : PowerSeries ℚ)) := by

      rw [hB]

    _ = 1 + A := by

      rw [
        PowerSeries.subst_add hA
          (1 : PowerSeries ℚ)
          (PowerSeries.X : PowerSeries ℚ)
      ]

      rw [hOne, PowerSeries.subst_X hA]

    _ = R := by
      dsimp [A]
      ring


/-- Normalized square roots are unique. -/
theorem normalized_square_root_unique30
    (R H K : PowerSeries ℚ)
    (hH0 : PowerSeries.coeff 0 H = 1)
    (hK0 : PowerSeries.coeff 0 K = 1)
    (hH : H * H = R)
    (hK : K * K = R) :
    H = K := by

  have hdifference :
      (H - K) * (H + K) = 0 := by

    calc
      (H - K) * (H + K) =
          H * H - K * K := by ring

      _ = 0 := by
        rw [hH, hK]
        ring

  rcases mul_eq_zero.mp hdifference with
    hzero | hsum

  · exact sub_eq_zero.mp hzero

  · have hconstant :
        PowerSeries.coeff 0 (H + K) = (2 : ℚ) := by

      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]

      have hhc :
          PowerSeries.constantCoeff H = 1 := by

        rw [
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply
        ]

        exact hH0

      have hkc :
          PowerSeries.constantCoeff K = 1 := by

        rw [
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply
        ]

        exact hK0

      simp only [map_add, hhc, hkc]
      norm_num

    have hbad : (2 : ℚ) = 0 := by

      calc
        (2 : ℚ) =
            PowerSeries.coeff 0 (H + K) :=
          hconstant.symm

        _ = 0 := by
          rw [hsum]
          simp

    norm_num at hbad


/-- The specific formal square root of our Euler series. -/
noncomputable def etaRoot30
    (N : ℕ) : PowerSeries ℚ :=

  formalSqrt30
    (liftRat26 (etaDiagonal28 N))


/-- The eta root is normalized. -/
theorem etaRoot30_coeff_zero
    (N : ℕ)
    (hN : 1 < N) :
    PowerSeries.coeff 0 (etaRoot30 N) = 1 := by

  have hR0 :
      PowerSeries.constantCoeff
        (liftRat26 (etaDiagonal28 N)) = 1 := by

    rw [
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply
    ]

    have h :=
      congrArg
        (fun z : ℤ => (z : ℚ))
        (etaDiagonal28_coeff_zero N hN)

    simpa [liftRat26, PowerSeries.coeff_map] using h

  exact formalSqrt30_coeff_zero
    (liftRat26 (etaDiagonal28 N)) hR0


/-- The eta root squares to the integral Euler series. -/
theorem etaRoot30_square
    (N : ℕ)
    (hN : 1 < N) :
    etaRoot30 N * etaRoot30 N =
      liftRat26 (etaDiagonal28 N) := by

  have hR0 :
      PowerSeries.constantCoeff
        (liftRat26 (etaDiagonal28 N)) = 1 := by

    rw [
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply
    ]

    have h :=
      congrArg
        (fun z : ℤ => (z : ℚ))
        (etaDiagonal28_coeff_zero N hN)

    simpa [liftRat26, PowerSeries.coeff_map] using h

  exact formalSqrt30_square
    (liftRat26 (etaDiagonal28 N)) hR0


/-- The first nonconstant coefficient is 1/2. -/
theorem etaRoot30_first_coefficient
    (N : ℕ)
    (hN : 1 < N) :
    PowerSeries.coeff 1 (etaRoot30 N) =
      (1 : ℚ) / 2 := by

  have hs :
      PowerSeries.coeff 1
        (etaRoot30 N * etaRoot30 N) = 1 := by

    rw [etaRoot30_square N hN]

    have h :=
      congrArg
        (fun z : ℤ => (z : ℚ))
        (etaDiagonal28_coeff_one N hN)

    simpa [liftRat26, PowerSeries.coeff_map] using h

  exact eta_root_first_coefficient_27
    (etaRoot30 N)
    (etaRoot30_coeff_zero N hN)
    hs


/-- The constructed eta root has unbounded denominators. -/
theorem etaRoot30_unbounded_denominators
    (N : ℕ)
    (hN : 1 < N) :
    ¬ BoundedDenominators26 (etaRoot30 N) := by

  have hIntegral :
      IntegralSeries26
        (liftRat26 (etaDiagonal28 N)) :=

    ⟨etaDiagonal28 N, rfl⟩

  have hOne :
      PowerSeries.coeff 1
        (liftRat26 (etaDiagonal28 N)) = 1 := by

    have h :=
      congrArg
        (fun z : ℤ => (z : ℚ))
        (etaDiagonal28_coeff_one N hN)

    simpa [liftRat26, PowerSeries.coeff_map] using h

  exact eta_root_integral_square_obstruction_27
    (etaRoot30 N)
    (liftRat26 (etaDiagonal28 N))
    (etaRoot30_coeff_zero N hN)
    (etaRoot30_square N hN)
    hIntegral
    hOne


/-- Existence and uniqueness of the normalized eta root. -/
theorem etaRoot30_exists_unique
    (N : ℕ)
    (hN : 1 < N) :
    ∃! H : PowerSeries ℚ,
      PowerSeries.coeff 0 H = 1 ∧
      H * H = liftRat26 (etaDiagonal28 N) := by

  refine ⟨etaRoot30 N, ?_, ?_⟩

  · exact
      ⟨etaRoot30_coeff_zero N hN,
       etaRoot30_square N hN⟩

  · intro H hH

    exact normalized_square_root_unique30
      (liftRat26 (etaDiagonal28 N))
      H
      (etaRoot30 N)
      hH.1
      (etaRoot30_coeff_zero N hN)
      hH.2
      (etaRoot30_square N hN)


#print axioms FinalProof.formalSqrt30_coeff_zero
#print axioms FinalProof.formalSqrt30_square
#print axioms FinalProof.normalized_square_root_unique30
#print axioms FinalProof.etaRoot30_coeff_zero
#print axioms FinalProof.etaRoot30_square
#print axioms FinalProof.etaRoot30_first_coefficient
#print axioms FinalProof.etaRoot30_unbounded_denominators
#print axioms FinalProof.etaRoot30_exists_unique

#check FinalProof.etaRoot30_exists_unique
#check FinalProof.etaRoot30_unbounded_denominators

end FinalProof
