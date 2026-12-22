import QuotientDescent

set_option maxHeartbeats 3000000

noncomputable section

open UpperHalfPlane Function Filter
open scoped MatrixGroups Topology

namespace FinalProof.Test80B

open Lemma52Canonical
open Lemma53CuspR6
open Lemma53CuspR7
open AllCuspsR8
open FunctionalUnitR9
open Test80A

/-- The exact canonical manuscript root satisfies the
    already established functional modular-unit predicate. -/
theorem root_has_functional_unit
    (m : ℕ)
    (hm : 1 < m)
    (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    IsFunctionalModularUnit m
      (manuscriptRoot54C1 (m ^ 4)) :=
  fixed_root_functional_unit m hm hc hχ

/-- The actual descended quotient function reconstructs
    the same canonical manuscript root at every point
    of the upper half-plane. -/
theorem root_pullback_exact
    (m : ℕ)
    (hm : 1 < m)
    (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    (fun z : UpperHalfPlane =>
      descendedRoot m hm hc hχ (project m z)) =
    (fun z : UpperHalfPlane =>
      manuscriptRoot54C1 (m ^ 4) (z : ℂ)) := by
  funext z
  exact root_reconstruct m hm hc hχ z

/-- The quotient pullback equals the restriction of a
    function satisfying the actual functional modular-unit
    predicate. The representative is fixed explicitly. -/
theorem root_pullback_functional_unit
    (m : ℕ)
    (hm : 1 < m)
    (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    IsFunctionalModularUnit m
      (manuscriptRoot54C1 (m ^ 4)) ∧
    (∀ z : UpperHalfPlane,
      descendedRoot m hm hc hχ (project m z) =
        manuscriptRoot54C1 (m ^ 4) (z : ℂ)) := by
  exact ⟨
    fixed_root_functional_unit m hm hc hχ,
    root_reconstruct m hm hc hχ
  ⟩

/-- Analytic representative and actual topological quotient
    descent, simultaneously for the same canonical root.

    This component does not assert an independently
    constructed complex atlas or a compactified
    meromorphic-function field. -/
theorem paperI_lemma_5_3_analytic_component
    (m : ℕ)
    (hm : 1 < m)
    (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    IsFunctionalModularUnit m
      (manuscriptRoot54C1 (m ^ 4)) ∧
    (∃ F : OpenCurve m → ℂ,
      Continuous F ∧
      (∀ Q : OpenCurve m, F Q ≠ 0) ∧
      (∀ z : UpperHalfPlane,
        F (project m z) =
          manuscriptRoot54C1 (m ^ 4) (z : ℂ)) ∧
      (∀ A : SL2Z44_R3,
        (∃ w : ℕ, IsCuspWidth m A w) ∧
        ∀ w : ℕ, IsCuspWidth m A w →
          let H : UpperHalfPlane → ℂ :=
            fun z => F (project m (A • z))
          MeromorphicAt
            (UpperHalfPlane.cuspFunction (w : ℝ) H)
              0 ∧
          ∀ z : UpperHalfPlane,
            UpperHalfPlane.cuspFunction (w : ℝ) H
              (Periodic.qParam (w : ℝ) (z : ℂ)) =
            H z)) := by
  exact ⟨
    fixed_root_functional_unit m hm hc hχ,
    paperI_lemma_5_3_quotient_component m hm hc hχ
  ⟩

#print axioms root_has_functional_unit
#print axioms root_pullback_exact
#print axioms root_pullback_functional_unit
#print axioms paperI_lemma_5_3_analytic_component

end FinalProof.Test80B
