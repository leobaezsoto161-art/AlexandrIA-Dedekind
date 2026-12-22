
import Dedekind.PaperI_Lemma52SquareRootCharacter

/-!
Paper I Lemma 5.3 — Test 55 — actual Test 54 bridge.

This module establishes upper-half-plane invariance under the
trivial character and the actual eta 48th-power identity.

It does not claim cusp meromorphy.
-/

namespace FinalProof
namespace Lemma53Verdugo

open Lemma52Character

theorem trivial_character_invariant_55
    (m : ℕ) (ell : ℂ → ℂ)
    (χ : ↥(actualGamma0_44_R3 m) →* ℤˣ)
    (htransform :
      ∀ (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),
        g54 (m ^ 4) ell
          ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ) =
          (((χ γ : ℤˣ) : ℤ) : ℂ) * g54 (m ^ 4) ell (z : ℂ))
    (htrivial : χ = 1) :
    ∀ (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),
      g54 (m ^ 4) ell
        ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ) =
      g54 (m ^ 4) ell (z : ℂ) := by
  intro γ z
  have hχ : χ γ = 1 := by simp [htrivial]
  simpa [hχ] using htransform γ z

theorem actual_root_power48_55
    (N : ℕ) (hN : 0 < N) (ell : ℂ → ℂ)
    (hexp : ∀ z ∈ H40, Complex.exp (ell z) = ModularForm.eta z)
    (z : ℂ) (hz : z ∈ H40) :
    g54 N ell z ^ 48 =
      ModularForm.eta ((N : ℂ) * z) ^ 24 /
        ModularForm.eta z ^ 24 := by
  have hsq := g54_sq N hN ell hexp z hz
  calc
    g54 N ell z ^ 48 = (g54 N ell z ^ 2) ^ 24 := by ring
    _ = actualEtaQuotient33 N z ^ 24 := by rw [hsq]
    _ = ModularForm.eta ((N : ℂ) * z) ^ 24 /
          ModularForm.eta z ^ 24 := by
            simp only [actualEtaQuotient33, div_pow]

theorem actual_test54_data_power48_and_invariance_55
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6) :
    ∃ ell : ℂ → ℂ,
      DifferentiableOn ℂ ell H40 ∧
      (∀ z ∈ H40, Complex.exp (ell z) = ModularForm.eta z) ∧
      DifferentiableOn ℂ (g54 (m ^ 4) ell) H40 ∧
      (∀ z ∈ H40, g54 (m ^ 4) ell z ≠ 0) ∧
      (∀ z ∈ H40,
        g54 (m ^ 4) ell z ^ 2 = actualEtaQuotient33 (m ^ 4) z) ∧
      (∀ z ∈ H40,
        g54 (m ^ 4) ell z ^ 48 =
          ModularForm.eta (((m ^ 4 : ℕ) : ℂ) * z) ^ 24 /
            ModularForm.eta z ^ 24) ∧
      ∃ χ : ↥(actualGamma0_44_R3 m) →* ℤˣ,
        (∀ (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),
          g54 (m ^ 4) ell
            ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ) =
            (((χ γ : ℤˣ) : ℤ) : ℂ) * g54 (m ^ 4) ell (z : ℂ)) ∧
        (χ = 1 →
          ∀ (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),
            g54 (m ^ 4) ell
              ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ) =
                g54 (m ^ 4) ell (z : ℂ)) := by
  obtain ⟨ell, hd, he, hgd, hnz, hsq, χ, ht⟩ :=
    Lemma52Character.paper1_lemma_5_2_54 m hm hcop
  have hN : 0 < m ^ 4 := by positivity
  refine ⟨ell, hd, he, hgd, hnz, hsq, ?_, χ, ht, ?_⟩
  · intro z hz
    exact actual_root_power48_55 (m ^ 4) hN ell he z hz
  · exact trivial_character_invariant_55 m ell χ ht

end Lemma53Verdugo
end FinalProof
