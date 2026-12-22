
import Citadel64CR2.IntNatAbsParity
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas

namespace FinalProof.Citadel64CR2

theorem local_folded_parity
    (p : ℕ)
    [Fact p.Prime]
    (hp : p % 2 = 1)
    (b : ZMod p) :
    (b.val : ZMod 2) =
      (b.valMinAbs.natAbs : ZMod 2) +
      (if p/2 < b.val then 1 else 0) := by

  have P : (p : ZMod 2) = 1 := by
    exact
      (ZMod.natCast_eq_natCast_iff p 1 2).2
        hp

  have h :=
    ZMod.val_eq_ite_valMinAbs b

  have H := congrArg
    (fun z : ℤ => (z : ZMod 2)) h

  push_cast at H

  rw [int_natAbs_parity b.valMinAbs] at H

  by_cases hb : b.val ≤ p/2

  · have hb' : ¬ p/2 < b.val :=
      not_lt.mpr hb
    simpa [hb, hb'] using H

  · have hb' : p/2 < b.val :=
      lt_of_not_ge hb
    simpa [hb, hb', P] using H

end FinalProof.Citadel64CR2
