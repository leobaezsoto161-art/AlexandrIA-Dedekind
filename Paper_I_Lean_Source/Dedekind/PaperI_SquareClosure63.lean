
import Dedekind.PaperI_Theorem56Tau
import Dedekind.PaperI_Containment60

namespace FinalProof.SquareClosure63

open FinalProof.Consolidation
open FinalProof.Consolidation58
open FinalProof.Consolidation59
open FinalProof.Consolidation60
open FinalProof.ExternalBridge

/-- Exact endpoint of Paper I V2, Theorem 5.13:
universal odd-square witness and resulting label equality. -/
theorem paperI_theorem_5_13
    (m : ℕ)
    (hm : 1 < m)
    (_ho : Odd m)
    (hc : m.Coprime 6) :
    (∃ C : SL, C ∈ family (m ^ 2) ∧
      ∃ w : ℤ, weight 1 C = (w : ℚ) ∧
        w ≡ 2 [ZMOD 4]) ∧
    Lambda59 (m ^ 2) = Gamma24_59 (m ^ 2) := by
  have hnt := paperI_theorem_5_6 m hm hc
  exact ⟨
    conditional_square_witness_58 m hm hc hnt,
    character_to_coverage_60 m hm hc hnt
  ⟩

end FinalProof.SquareClosure63
