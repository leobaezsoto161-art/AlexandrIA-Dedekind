import Dedekind.PaperI_Lemma59ExactMultiplier57C
import Dedekind.ConsolidationMatrices

/-! This module was included in the successful R19 clean-source build. -/
set_option maxHeartbeats 4000000
noncomputable section
open scoped Real MatrixGroups
namespace FinalProof
namespace Consolidation58
open Lemma52Character Lemma52Canonical Lemma53CuspR6 Lemma59Exact57C LogRademacher57B ExactLog
/-! # B.  Lemma 5.5 — formal power-series integrality test -/

/-- Every coefficient is an integer: `H ∈ ℤ[[q]]`. -/

abbrev IntCoeffs58 (H : PowerSeries ℚ) : Prop :=

  ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n H = (z : ℚ)

/-- Bounded denominators: one positive integer clears every coefficient. -/

abbrev BoundedDen58 (H : PowerSeries ℚ) : Prop :=

  ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, ∃ z : ℤ,

    (D : ℚ) * PowerSeries.coeff n H = (z : ℚ)

theorem coeff_natCast_mul_58 (D n : ℕ) (F : PowerSeries ℚ) :

    PowerSeries.coeff n ((D : PowerSeries ℚ) * F)

      = (D : ℚ) * PowerSeries.coeff n F := by

  simp only [PowerSeries.coeff_natCast_mul]

theorem integralSeries_iff_58 (F : PowerSeries ℚ) :

    IntegralSeries26 F ↔ IntCoeffs58 F := by

  classical
  constructor

  · rintro ⟨A, hA⟩ n

    refine ⟨PowerSeries.coeff n A, ?_⟩

    have hh := congrArg (PowerSeries.coeff n) hA

    simpa [liftRat26] using hh.symm

  · intro h

    choose z hz using h

    refine ⟨PowerSeries.mk z, ?_⟩

    apply PowerSeries.ext
    intro n

    simp [liftRat26, hz n]

theorem boundedDen_iff_58 (F : PowerSeries ℚ) :

    BoundedDenominators26 F ↔ BoundedDen58 F := by

  classical
  constructor

  · rintro ⟨D, hD, A, hA⟩

    refine ⟨D, hD, fun n => ⟨PowerSeries.coeff n A, ?_⟩⟩

    have hh := congrArg (PowerSeries.coeff n) hA

    rw [coeff_natCast_mul_58] at hh

    simpa [liftRat26] using hh.symm

  · rintro ⟨D, hD, h⟩

    choose z hz using h

    refine ⟨D, hD, PowerSeries.mk z, ?_⟩

    apply PowerSeries.ext
    intro n

    rw [coeff_natCast_mul_58]

    simp [liftRat26, hz n]

/-- Paper I, Lemma 5.5.  `H ∈ 1 + qℚ[[q]]` is the hypothesis

`coeff 0 H = 1`; the Gauss lemma of Test 26-R1 does not need it. -/

theorem paper1_lemma_5_5_58

    (H : PowerSeries ℚ)

    (h0 : PowerSeries.coeff 0 H = 1)

    (hbd : BoundedDen58 H)

    (hsq : IntCoeffs58 (H ^ 2)) :

    IntCoeffs58 H := by

  refine And.right (And.intro h0 ?_)
  clear h0
  have hB : BoundedDenominators26 H := (boundedDen_iff_58 H).2 hbd

  have hS : IntegralSeries26 (H * H) := by

    rw [← sq]

    exact (integralSeries_iff_58 _).2 hsq

  exact (integralSeries_iff_58 H).1 (gauss_square_integrality_26 H hB hS)

end Consolidation58
end FinalProof
