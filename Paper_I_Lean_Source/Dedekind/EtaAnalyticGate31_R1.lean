
import Dedekind.EtaRootExistence30_R1

set_option maxHeartbeats 2000000

namespace FinalProof

/-!
TEST 31 — ADVERSARIAL WITNESS AND ANALYTIC-GATE CONTRACT.

The concrete q=289 witness is checked through the actual
Dedekind sums, the universal reciprocity theorem and the
previously formalized scaled-adjoint weight identity.

The analytic implication "trivial eta character implies
bounded denominators" is a HYPOTHESIS here, not an axiom
or a proved theorem. We deliberately expose that gate.

No universal Dedekind coverage is asserted by this file.
-/

/-- A small Dedekind sum from its actual finite definition. -/
theorem q289_small_dedekind_31 :
    dedekindNat 83521 7 = (1 : ℚ) / 14 := by

  norm_num [
    dedekindNat,
    sawNat,
    Finset.sum_range_succ
  ]

/-- Transfer to the large denominator using verified reciprocity. -/
theorem q289_large_dedekind_31 :
    dedekindNat 7 83521 =
      (83017886 : ℚ) / 83521 := by

  have hrec : scaledReciprocity 7 83521 :=
    scaledReciprocity_universal 7 83521
      (by decide)
      (by norm_num)
      (by norm_num)

  unfold scaledReciprocity at hrec

  rw [q289_small_dedekind_31] at hrec

  norm_num at hrec ⊢

  linarith

/-- The exact Rademacher phase difference for positive G. -/
theorem q289_phase_defect_31 :
    delta15 289 59658 5 1 7 = (71592 : ℚ) := by

  have hlarge := q289_large_dedekind_31

  have hone : dedekindNat 7 1 = 0 := by
    norm_num [
      dedekindNat,
      sawNat,
      Finset.sum_range_succ
    ]

  unfold delta15 phiKG15 phiG15 phiPositive

  rw [hlarge, hone]

  norm_num

/-- Explicitly check the odd quadratic-character phase. -/
theorem q289_odd_character_phase_31 :
    ∃ k : ℤ,
      delta15 289 59658 5 1 7 =
        (24 : ℚ) + 48 * (k : ℚ) := by

  refine ⟨1491, ?_⟩

  rw [q289_phase_defect_31]

  norm_num

/-- Entrywise certificate for C = G * G^sigma. -/
theorem q289_scaled_adjoint_entries_31 :
    3561164989 =
      59658 * 59658 + 83521 * 5 * 5 ∧
    59693 =
      59658 * 1 + 5 * 7 ∧
    83570 =
      83521 * 1 * 1 + 7 * 7 := by

  norm_num

/-- The scaled-adjoint matrix is positive and unimodular. -/
theorem q289_matrix_determinant_31 :
    3561164989 * 83570 =
      (289 * 289) * 59693 * 59693 + 1 := by

  norm_num

/-- Weight 5966 is congruent to 2 modulo 4. -/
theorem q289_weight_31 :
    w1ViaRademacher22
      289 59658 5 1 7 = (5966 : ℚ) := by

  have h :=
    scaled_adjoint_weight_bridge_22
      289 59658 5 1 7
      (by norm_num)
      (by norm_num)
      (by norm_num)
      (by norm_num)
      (by norm_num)

  rw [q289_phase_defect_31] at h

  norm_num at h

  exact h

/--
The actual finite witness.

This does not assert universal coverage.
-/
theorem q289_explicit_witness_31 :
    ∃ D u t : ℕ,
      0 < D ∧
      0 < u ∧
      0 < t ∧
      D * t = (289 * 289) * u * u + 1 ∧
      D = 3561164989 ∧
      u = 59693 ∧
      t = 83570 ∧
      w1ViaRademacher22
        289 59658 5 1 7 = (5966 : ℚ) := by

  refine
    ⟨3561164989, 59693, 83570,
      ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩

  · norm_num

  · norm_num

  · norm_num

  · exact q289_matrix_determinant_31

  · exact q289_weight_31

/--
ANALYTIC GATE.

The bounded-denominator implication is explicitly
a hypothesis.

It is NOT proved in this Lean module.
-/
theorem eta_character_nontrivial_if_descent_31
    (N : ℕ)
    (hN : 1 < N)
    (trivialCharacter : Prop)
    (hAnalyticDescent :
      trivialCharacter →
        BoundedDenominators26 (etaRoot30 N)) :
    ¬ trivialCharacter := by

  intro hTrivial

  exact
    (etaRoot30_unbounded_denominators N hN)
      (hAnalyticDescent hTrivial)

/--
Given an abstract Boolean-valued character and the
analytic bridge, a negative-value element exists.

The actual eta character has NOT been constructed
in Lean by this theorem.
-/
theorem eta_character_negative_if_descent_31
    (G : Type)
    (chi : G → Bool)
    (N : ℕ)
    (hN : 1 < N)
    (hAnalyticDescent :
      (∀ g : G, chi g = true) →
        BoundedDenominators26 (etaRoot30 N)) :
    ∃ g : G, chi g = false := by

  classical

  have hnot :
      ¬ ∀ g : G, chi g = true :=
    eta_character_nontrivial_if_descent_31
      N hN
      (∀ g : G, chi g = true)
      hAnalyticDescent

  push Not at hnot

  obtain ⟨g, hg⟩ := hnot

  refine ⟨g, ?_⟩

  cases hchi : chi g with

  | false =>
      rfl

  | true =>
      exact (hg hchi).elim

#print axioms FinalProof.q289_small_dedekind_31
#print axioms FinalProof.q289_large_dedekind_31
#print axioms FinalProof.q289_phase_defect_31
#print axioms FinalProof.q289_odd_character_phase_31
#print axioms FinalProof.q289_scaled_adjoint_entries_31
#print axioms FinalProof.q289_matrix_determinant_31
#print axioms FinalProof.q289_weight_31
#print axioms FinalProof.q289_explicit_witness_31
#print axioms FinalProof.eta_character_nontrivial_if_descent_31
#print axioms FinalProof.eta_character_negative_if_descent_31

#check FinalProof.q289_explicit_witness_31
#check FinalProof.eta_character_nontrivial_if_descent_31

end FinalProof
