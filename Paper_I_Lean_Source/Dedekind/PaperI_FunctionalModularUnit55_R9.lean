
import Dedekind.PaperI_ExactEndpoints55_R8

/-!
Paper I V2, November 23, 2026.
Test 55-R9: functional modular-unit assembly.

The predicate below is defined for an arbitrary complex function.
It uses the actual congruence subgroup, actual group action,
actual primitive cusp widths, and Mathlib cusp coordinates.

The theorem is not a claim about a separately constructed
geometric compactification.
-/

noncomputable section

namespace FinalProof.FunctionalUnitR9

open UpperHalfPlane Function Filter
open scoped MatrixGroups Topology

open Lemma52Canonical
open Lemma53CuspR6
open Lemma53CuspR7
open AllCuspsR8

/-- Functional modular-unit conditions at level m^4.

For every integral scaling matrix there exists a primitive width.
At every such width the cusp function is meromorphic at zero
and reconstructs the original scaled function.

No particular eta function, character, or root occurs
in the definition.
-/
def IsFunctionalModularUnit
    (m : ℕ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f H40 ∧
  (∀ z ∈ H40, f z ≠ 0) ∧
  (∀ (γ : ↥(actualGamma0_44_R3 m))
      (z : UpperHalfPlane),
    f ((actualGamma0Action_44_R3 m γ z :
      UpperHalfPlane) : ℂ) = f (z : ℂ)) ∧
  (∀ A : SL2Z44_R3,
    (∃ w : ℕ, IsCuspWidth m A w) ∧
    ∀ w : ℕ, IsCuspWidth m A w →
      let F : UpperHalfPlane → ℂ :=
        fun z => f ((A • z : UpperHalfPlane) : ℂ)
      MeromorphicAt
        (UpperHalfPlane.cuspFunction (w : ℝ) F) 0 ∧
      ∀ z : UpperHalfPlane,
        UpperHalfPlane.cuspFunction (w : ℝ) F
          (Periodic.qParam (w : ℝ) (z : ℂ)) = F z)

/-- The actual fixed root satisfies all functional modular-unit
conditions if its actual character is trivial.

The only character hypothesis is the hypothesis of Lemma 5.3.
All analytic and cusp properties come from certified predecessors.
-/
theorem fixed_root_functional_unit
    (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    IsFunctionalModularUnit m
      (manuscriptRoot54C1 (m ^ 4)) := by

  have hroot :=
    paper1_lemma_5_2_fixed_root_54C1 m hm hc

  unfold IsFunctionalModularUnit

  refine ⟨hroot.1, hroot.2.1, ?_, ?_⟩

  · intro γ z
    exact actual_fixed_root_invariant_55R6
      m hm hc hχ γ z

  · intro A

    refine ⟨actual_cusp_width_exists_55R7 m hm A, ?_⟩

    intro w hw

    exact ⟨
      (root_at_primitive_width
        m hm hc hχ A w hw).2.1,
      actual_root_cusp_reconstruct_55R7
        m hm hc hχ A w hw
    ⟩

end FinalProof.FunctionalUnitR9
