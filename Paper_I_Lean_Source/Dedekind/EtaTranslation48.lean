
import Dedekind.EtaAnalyticFoundation33

/-!
MODULE A (first step toward Lemma 5.1).
STATUS: Included in the successful R19 clean-source build.



Contents: eta(z+1) = exp(2*pi*i/24) * eta(z), the k-fold version,
and 1-periodicity of actualEtaQuotient33 N when N % 24 = 1.
No sorry, no axioms, no hypotheses beyond N % 24 = 1.
-/

open Complex
open scoped Real

namespace FinalProof

theorem eta_q_add_one_48 (n : ℕ) (z : ℂ) :
    ModularForm.eta_q n (z + 1) = ModularForm.eta_q n z := by
  rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
  have h : (2 * (π : ℂ) * I * ((n : ℂ) + 1) * (z + 1))
      = 2 * (π : ℂ) * I * ((n : ℂ) + 1) * z
        + ((n + 1 : ℕ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem eta_add_one_48 (z : ℂ) :
    ModularForm.eta (z + 1) = cexp (2 * π * I / 24) * ModularForm.eta z := by
  unfold ModularForm.eta
  have hq : Function.Periodic.qParam 24 (z + 1)
      = cexp (2 * π * I / 24) * Function.Periodic.qParam 24 z := by
    simp only [Function.Periodic.qParam]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hp : ∏' n : ℕ, (1 - ModularForm.eta_q n (z + 1))
      = ∏' n : ℕ, (1 - ModularForm.eta_q n z) := by
    simp only [eta_q_add_one_48]
  rw [hq, hp, mul_assoc]

theorem eta_add_nat_48 (k : ℕ) (w : ℂ) :
    ModularForm.eta (w + k) = cexp (2 * π * I * k / 24) * ModularForm.eta w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw : w + ((k + 1 : ℕ) : ℂ) = (w + k) + 1 := by push_cast; ring
    have he : 2 * (π : ℂ) * I / 24 + 2 * π * I * k / 24
        = 2 * π * I * ((k + 1 : ℕ) : ℂ) / 24 := by
      push_cast; ring
    rw [hw, eta_add_one_48, ih, ← mul_assoc, ← Complex.exp_add, he]

/-- The actual eta quotient is 1-periodic when N = 1 (mod 24). -/
theorem actualEtaQuotient33_add_one_48 (N : ℕ) (hN : N % 24 = 1)
    (z : ℂ) (hz : 0 < z.im) :
    actualEtaQuotient33 N (z + 1) = actualEtaQuotient33 N z := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N = 24 * k + 1 := ⟨N / 24, by omega⟩
  have hη : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero hz
  have hexp : cexp (2 * π * I * (N : ℂ) / 24) = cexp (2 * π * I / 24) := by
    have e : 2 * (π : ℂ) * I * (N : ℂ) / 24
        = (k : ℂ) * (2 * π * I) + 2 * π * I / 24 := by
      rw [hk]; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  have hshift : (N : ℂ) * (z + 1) = (N : ℂ) * z + (N : ℂ) := by ring
  unfold actualEtaQuotient33
  rw [hshift, eta_add_nat_48, eta_add_one_48, hexp]
  have hne : cexp (2 * π * I / 24) ≠ 0 := Complex.exp_ne_zero _
  field_simp

end FinalProof
