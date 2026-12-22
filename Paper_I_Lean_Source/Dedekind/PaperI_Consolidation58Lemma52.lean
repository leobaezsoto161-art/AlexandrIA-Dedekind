import Dedekind.PaperI_Lemma59ExactMultiplier57C
import Dedekind.ConsolidationMatrices

/-! This module was included in the successful R19 clean-source build. -/
set_option maxHeartbeats 4000000
noncomputable section
open scoped Real MatrixGroups
namespace FinalProof
namespace Consolidation58
open Lemma52Character Lemma52Canonical Lemma53CuspR6 Lemma59Exact57C LogRademacher57B ExactLog
/-! # A.  Lemma 5.2 — the square-root character, for ANY holomorphic eta log -/

/-- Paper I, Lemma 5.2, with the logarithm an arbitrary holomorphic logarithm

of eta on the upper half-plane (the manuscript fixes one and notes that changing

it is immaterial).  Nothing is existentially chosen in the conclusion except

the character itself. -/

theorem paper1_lemma_5_2_exact_58

    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)

    (ell : ℂ → ℂ)

    (hdiff : DifferentiableOn ℂ ell H40)

    (hexp : ∀ z ∈ H40, Complex.exp (ell z) = ModularForm.eta z) :

    DifferentiableOn ℂ (g54 (m ^ 4) ell) H40 ∧

    (∀ z ∈ H40, g54 (m ^ 4) ell z ≠ 0) ∧

    (∀ z ∈ H40, g54 (m ^ 4) ell z ^ 2 = actualEtaQuotient33 (m ^ 4) z) ∧

    ∃ χ : ↥(actualGamma0_44_R3 m) →* ℤˣ,

      ∀ (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),

        g54 (m ^ 4) ell

            ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ)

          = (((χ γ : ℤˣ) : ℤ) : ℂ) * g54 (m ^ 4) ell (z : ℂ) := by

  have hN : 0 < m ^ 4 := pow_pos (by omega) 4

  obtain ⟨_, _, _, χ, hχ⟩ := paper1_lemma_5_2_fixed_root_54C1 m hm hcop

  refine ⟨g54_differentiableOn (m ^ 4) hN ell hdiff,

    fun z _ => g54_ne_zero _ _ z, g54_sq (m ^ 4) hN ell hexp, χ, ?_⟩

  intro γ z

  have h1 := hχ γ z

  rw [manuscriptRoot_eq_any_log_54C1 (m ^ 4) hN ell hdiff hexp _

        (actualGamma0Action_44_R3 m γ z).coe_im_pos,

      manuscriptRoot_eq_any_log_54C1 (m ^ 4) hN ell hdiff hexp _

        z.coe_im_pos] at h1

  exact h1

end Consolidation58
end FinalProof
