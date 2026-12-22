import Dedekind.PaperI_Theorem33
import Dedekind.PaperI_SquareClosure63

namespace FinalProof.Citadel
open Consolidation59

/-- The first conclusion of Theorem 1.1 is equivalent to the two residual
families of Theorem 1.4, after using the certified Theorems 3.3 and 5.13. -/
theorem universal_label_eq_iff_remaining_cases :
    (∀ q : ℕ, 2 ≤ q → Lambda59 q = Gamma q) ↔
      (∀ q : ℕ, 2 ≤ q → Even q → Lambda59 q = Gamma q) ∧
      (∀ m : ℕ, 1 < m → Odd m → 3 ∣ m →
        Lambda59 (m^2) = Gamma24_59 (m^2)) := by
  classical
  constructor
  · intro all
    refine ⟨fun q hq _ => all q hq, ?_⟩
    intro m hm _ _
    have sq : ∃ t : ℕ, m^2=t^2 := ⟨m,rfl⟩
    have h := all (m^2) (by nlinarith)
    rw [Gamma,ite_eq_left sq] at h
    exact h
  · rintro ⟨evenCase,threeCase⟩ q hq
    by_cases he : Even q
    · exact evenCase q hq he
    have ho : Odd q := Nat.not_even_iff_odd.mp he
    by_cases sq : ∃ m : ℕ, q=m^2
    · obtain ⟨m,rfl⟩ := sq
      have hm : 1 < m := by
        by_contra! h
        interval_cases m <;> norm_num at hq
      have hmo : Odd m := by
        exact (Nat.odd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp ho
      have sq : ∃ t : ℕ, m^2=t^2 := ⟨m,rfl⟩
      rw [Gamma,ite_eq_left sq]
      by_cases h3 : 3 ∣ m
      · exact threeCase m hm hmo h3
      have c3 : m.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
      have c6 : m.Coprime 6 := by
        change m.Coprime (2*3)
        exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_two_right.mpr hmo,c3⟩
      exact (SquareClosure63.paperI_theorem_5_13 m hm hmo c6).2
    · exact (paperI_theorem_3_3 q hq ho sq).1

end FinalProof.Citadel
