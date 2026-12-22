
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace FinalProof.Citadel64B

theorem prime_selection_reciprocity
    (q a : ℕ)
    (hq : 1 < q)
    (ho : Odd q)
    (ha : a.Coprime (4*q))
    (ha4 : a % 4 = 1)
    (hj : jacobiSym (a : ℤ) q = -1) :
    ∃ r : ℕ,
      q + 3 < r ∧
      r.Prime ∧
      r % 4 = 1 ∧
      jacobiSym (q : ℤ) r = -1 := by

  obtain ⟨r, hrgt, hrprime, hrmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq
      (q+3)
      (show 4*q ≠ 0 by omega)
      ha

  have hr4eq : r ≡ a [MOD 4] :=
    hrmod.of_dvd (show 4 ∣ 4*q by
      exact ⟨q,rfl⟩)

  have hrqeq : r ≡ a [MOD q] :=
    hrmod.of_dvd (show q ∣ 4*q by
      refine ⟨4,?_⟩
      ring)

  have hr4 : r % 4 = 1 := by
    change r % 4 = a % 4 at hr4eq
    exact hr4eq.trans ha4

  have hmod :
      (r : ℤ) % (q : ℤ) =
      (a : ℤ) % (q : ℤ) := by
    change r % q = a % q at hrqeq
    exact_mod_cast hrqeq

  have hsame :
      jacobiSym (r : ℤ) q =
      jacobiSym (a : ℤ) q :=
    jacobiSym.mod_left' hmod

  have hrec :
      jacobiSym (r : ℤ) q =
      jacobiSym (q : ℤ) r :=
    jacobiSym.quadratic_reciprocity_one_mod_four
      hr4 ho

  refine ⟨r,hrgt,hrprime,hr4,?_⟩
  exact hrec.symm.trans (hsame.trans hj)

end FinalProof.Citadel64B
