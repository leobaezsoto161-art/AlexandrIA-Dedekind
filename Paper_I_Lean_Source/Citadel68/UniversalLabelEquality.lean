import Dedekind.PaperI_UniversalLabelReduction
import Citadel66.ThreeSquareCoverage
import Citadel67.EvenCoverage

namespace FinalProof.Citadel
open Consolidation59

/-- First conclusion of Paper I, Theorem 1.1, without residual hypotheses. -/
theorem paperI_universal_label_equality :
    ∀ q : ℕ, 2 ≤ q → Lambda59 q = Gamma q :=
  universal_label_eq_iff_remaining_cases.mpr
    ⟨FinalProof.CitadelEven.even_coverage,
      FinalProof.Citadel66.three_square_coverage⟩

end FinalProof.Citadel
