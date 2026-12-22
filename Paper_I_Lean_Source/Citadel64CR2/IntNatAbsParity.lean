
import Dedekind.ConsolidationLemma21
import Mathlib.Data.ZMod.Basic

namespace FinalProof.Citadel64CR2

theorem int_natAbs_parity
    (z : ℤ) :
    (z : ZMod 2) =
      (z.natAbs : ZMod 2) := by

  have two_zero : (2 : ZMod 2) = 0 := by
    decide

  have neg_id (x : ZMod 2) : -x = x := by
    apply (neg_eq_iff_add_eq_zero).2
    rw [← two_mul]
    simp [two_zero]

  cases z with
  | ofNat n =>
      simp
  | negSucc n =>
      change
        ((Int.negSucc n : ℤ) : ZMod 2) =
          ((n+1 : ℕ) : ZMod 2)
      simp [Int.negSucc_eq, neg_id, add_comm]

end FinalProof.Citadel64CR2
