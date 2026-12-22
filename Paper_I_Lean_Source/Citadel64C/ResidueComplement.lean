
import Dedekind.ConsolidationLemma21

namespace FinalProof.Citadel64C

theorem residue_complement
    (p u i : ℕ)
    (hi : i ≤ p)
    (hp : 0 < p)
    (hr : (u*i) % p ≠ 0) :
    (u*(p-i)) % p =
      p-(u*i)%p := by

  have hsum :
      u*(p-i) + u*i = u*p := by
    rw [← Nat.mul_add]
    congr 1
    omega

  have hmod :
      ((u*(p-i))%p + (u*i)%p)%p = 0 := by

    rw [← Nat.add_mod, hsum]
    simp

  have h1 :=
    Nat.mod_lt (u*(p-i)) hp

  have h2 :=
    Nat.mod_lt (u*i) hp

  have hpositive :
      0 < (u*(p-i))%p + (u*i)%p := by
    omega

  have hbound :
      (u*(p-i))%p + (u*i)%p < p+p := by
    omega

  by_cases hsmall :
      (u*(p-i))%p + (u*i)%p < p

  · rw [Nat.mod_eq_of_lt hsmall] at hmod
    omega

  · have hquot :
        ((u*(p-i))%p + (u*i)%p)/p = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using
          (show p ≤
              (u*(p-i))%p + (u*i)%p by
            omega)
      · simpa [two_mul] using hbound

    have H := Nat.mod_add_div
      ((u*(p-i))%p + (u*i)%p) p

    rw [hmod,hquot] at H
    omega

end FinalProof.Citadel64C
