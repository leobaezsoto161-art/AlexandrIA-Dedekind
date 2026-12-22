import Citadel68.UniversalLabelEquality
import CitadelTransfer.Levelwise

namespace FinalProof.Citadel72
open FinalProof Consolidation Consolidation59 Citadel NumeratorTransfer

/-- Both conclusions of frozen Paper I V2, Theorem 1.1.
Independent assembly through the KuralLevelwise transfer. -/
theorem paperI_theorem_1_1_independent (q : ℕ) (hq : 2 ≤ q) :
    Lambda59 q = Gamma q ∧
    ∀ k : ℤ, IsCoprime k (q:ℤ) →
      ((∃ (a : ℤ) (b : ℕ), 0 < b ∧ IsCoprime a (b:ℤ) ∧
        12 * dedekindZ a b = (k:ℚ)/q) ↔
       ((q % 3 ≠ 0 → (k:ZMod 3) = 0) ∧
        (q % 2 = 1 → (k:ZMod 4) = (q:ZMod 4)-1) ∧
        (q % 2 = 1 → (∃ m : ℕ, q = m^2) → (k:ZMod 8) = 0))) := by
  have h := FinalProof.Citadel.paperI_universal_label_equality q hq
  exact ⟨h, (FinalProof.KuralLevelwise.paperI_theorem_1_3 q hq).2 h⟩

end FinalProof.Citadel72
