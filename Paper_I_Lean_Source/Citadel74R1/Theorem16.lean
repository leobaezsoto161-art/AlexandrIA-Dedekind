-- Reconstructed from the exact signatures and certified dependency interfaces
-- printed in Test74-B-R2. NOT the authenticated original source; replay required.
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Citadel64ER2.JacobiCRTSeed
import Mathlib.Tactic

namespace FinalProof.Citadel74R1

theorem paperI_dirichlet (q a : ℕ) (hq : 0 < q) (hc : a.Coprime q) :
    {p | Nat.Prime p ∧ p ≡ a [MOD q]}.Infinite :=
  Nat.infinite_setOfPred_prime_and_modEq (Nat.ne_of_gt hq) hc

theorem paperI_prime_reciprocity (p r : ℕ) [Fact (Nat.Prime p)] [Fact (Nat.Prime r)]
    (hp : Odd p) (hr : Odd r) (hne : p ≠ r) :
    legendreSym r (p : ℤ) * legendreSym p (r : ℤ) =
      (-1 : ℤ) ^ ((p - 1) / 2 * ((r - 1) / 2)) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hr
  have p2 : p ≠ 2 := by omega
  have r2 : r ≠ 2 := by omega
  have ep : p / 2 = (p - 1) / 2 := by omega
  have er : r / 2 = (r - 1) / 2 := by omega
  simpa only [ep, er] using
    (legendreSym.quadratic_reciprocity (p := p) (q := r) p2 r2 hne)

theorem paperI_jacobi_reciprocity (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    jacobiSym (a : ℤ) b =
      (-1 : ℤ) ^ ((a - 1) / 2 * ((b - 1) / 2)) * jacobiSym (b : ℤ) a := by
  have h := jacobiSym.quadratic_reciprocity ha hb
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have ea : a / 2 = (a - 1) / 2 := by omega
  have eb : b / 2 = (b - 1) / 2 := by omega
  simpa only [ea, eb] using h

theorem paperI_jacobi_nontrivial (q : ℕ) (hq : 1 < q) (ho : Odd q)
    (hn : ¬ ∃ m : ℕ, q = m ^ 2) :
    ∃ a : ℕ, a.Coprime q ∧ jacobiSym (a : ℤ) q = -1 := by
  obtain ⟨a, ha, _, hsym⟩ := FinalProof.Citadel64ER2.jacobi_crt_seed q hq ho hn
  refine ⟨a, ?_, hsym⟩
  exact ha.of_dvd_right (show q ∣ 4 * q from ⟨4, by ring⟩)

theorem paperI_theorem_1_6 :
    (∀ (q a : ℕ), 0 < q → a.Coprime q → {p | Nat.Prime p ∧ p ≡ a [MOD q]}.Infinite) ∧
    (∀ (p r : ℕ) [Fact (Nat.Prime p)] [Fact (Nat.Prime r)],
      Odd p → Odd r → p ≠ r → legendreSym r (p : ℤ) * legendreSym p (r : ℤ) =
        (-1 : ℤ) ^ ((p - 1) / 2 * ((r - 1) / 2))) ∧
    (∀ (a b : ℕ), Odd a → Odd b → jacobiSym (a : ℤ) b =
      (-1 : ℤ) ^ ((a - 1) / 2 * ((b - 1) / 2)) * jacobiSym (b : ℤ) a) ∧
    (∀ (q : ℕ), 1 < q → Odd q → (¬ ∃ m : ℕ, q = m ^ 2) →
      ∃ a : ℕ, a.Coprime q ∧ jacobiSym (a : ℤ) q = -1) :=
  ⟨paperI_dirichlet, paperI_prime_reciprocity, paperI_jacobi_reciprocity,
    paperI_jacobi_nontrivial⟩

end FinalProof.Citadel74R1
