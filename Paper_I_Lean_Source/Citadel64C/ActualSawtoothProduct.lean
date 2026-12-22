
import Dedekind.ConsolidationLemma21

namespace FinalProof.Citadel64C

open FinalProof

theorem actual_sawtooth_product
    (p u i : ℕ)
    (hi : 0 < i)
    (hip : i < p)
    (hres : (u*i) % p ≠ 0) :
    4*(p : ℚ)^2 *
      sawNat i p *
      sawNat (u*i) p =
    (2*(i : ℚ)-(p : ℚ)) *
    (2*(((u*i)%p : ℕ) : ℚ)-(p : ℚ)) := by

  have hp : 0 < p :=
    lt_trans hi hip

  have hp0 : (p : ℚ) ≠ 0 := by
    exact_mod_cast hp.ne'

  unfold sawNat

  simp only [
    Nat.mod_eq_of_lt hip,
    ite_eq_right hi.ne',
    ite_eq_right hres
  ]

  field_simp [hp0] ; ring

end FinalProof.Citadel64C
