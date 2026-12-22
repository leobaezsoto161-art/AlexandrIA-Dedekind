
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas

open Finset Nat

namespace FinalProof.Citadel64CR1

theorem folded_residue_sum
    (p : ℕ)
    [Fact p.Prime]
    (a : ZMod p)
    (ha : a ≠ 0) :
    (∑ x ∈ Ico 1 (p/2).succ,
      (a * (x : ZMod p)).valMinAbs.natAbs) =
    ∑ x ∈ Ico 1 (p/2).succ, x := by

  rw [
    Finset.sum_eq_multiset_sum,
    Finset.sum_eq_multiset_sum
  ]

  exact congrArg Multiset.sum
    (ZMod.Ico_map_valMinAbs_natAbs_eq_Ico_map_id
      p a ha)

end FinalProof.Citadel64CR1
