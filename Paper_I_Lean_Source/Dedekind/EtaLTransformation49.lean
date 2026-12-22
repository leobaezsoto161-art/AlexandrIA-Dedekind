
import Dedekind.EtaTranslation48
import Dedekind.TransposeIdentity
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
MODULE B: the L-transformation.
Source supplied by Claude; not previously compiled.
No sorry, new axioms or assumed eta invariance.
-/

open Complex
open scoped Real

namespace FinalProof

theorem sqrt_eq_exp_48 (w : ℂ) (hw0 : w ≠ 0) :
    Complex.sqrt w = cexp (Complex.log w / 2) := by
  unfold Complex.sqrt
  rw [Complex.cpow_def_of_ne_zero hw0]
  congr 1

theorem sqrt_facts_48 (w : ℂ) (hw : 0 < w.im) :
    Complex.sqrt w ^ 2 = w ∧
    0 < (Complex.sqrt w).re ∧
    0 < (Complex.sqrt w).im := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  rw [sqrt_eq_exp_48 w hw0]
  have harg0 : 0 < Complex.arg w := by
    rcases (Complex.arg_nonneg_iff.mpr hw.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have h' := (Complex.arg_eq_zero_iff.mp h.symm).2
      linarith
  have harglt : Complex.arg w < π := by
    rw [Complex.arg_lt_pi_iff]
    right
    exact hw.ne'
  have him : (Complex.log w / 2).im = Complex.arg w / 2 := by
    simp [Complex.log_im]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * (Complex.log w / 2) =
        Complex.log w := by
      push_cast
      ring
    rw [h2, Complex.exp_log hw0]
  · rw [Complex.exp_re, him]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], by linarith⟩)
  · rw [Complex.exp_im, him]
    exact mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi
        (by linarith) (by linarith [Real.pi_pos]))

theorem branch_48 (z : ℂ) (hz : 0 < z.im) :
    Complex.sqrt (-1 / z - 1) * Complex.sqrt z =
      Complex.I * Complex.sqrt (z + 1) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hz1 : 0 < (z + 1).im := by
    simpa using hz
  have hv : 0 < (-1 / z).im := by
    have h1 : (-1 / z) = -(z⁻¹) := by
      rw [neg_div, one_div]
    rw [h1, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr hz0)
  have hwim : 0 < (-1 / z - 1).im := by
    simpa using hv
  obtain ⟨hw2, hwr, hwi⟩ :=
    sqrt_facts_48 (-1 / z - 1) hwim
  obtain ⟨hz2, hzr, hzi⟩ :=
    sqrt_facts_48 z hz
  obtain ⟨h12, h1r, h1i⟩ :=
    sqrt_facts_48 (z + 1) hz1
  have hwz : (-1 / z - 1) * z = -(z + 1) := by
    field_simp; ring
  have ha :
      (Complex.sqrt (-1 / z - 1) * Complex.sqrt z) ^ 2 =
        -(z + 1) := by
    rw [mul_pow, hw2, hz2, hwz]
  have hb :
      (Complex.I * Complex.sqrt (z + 1)) ^ 2 =
        -(z + 1) := by
    rw [mul_pow, h12, Complex.I_sq]
    ring
  have haim :
      0 < (Complex.sqrt (-1 / z - 1) *
        Complex.sqrt z).im := by
    rw [Complex.mul_im]
    nlinarith [mul_pos hwr hzi, mul_pos hwi hzr]
  have hbim :
      0 < (Complex.I * Complex.sqrt (z + 1)).im := by
    rw [Complex.mul_im]
    simpa using h1r
  have hsum_im :
      0 < (Complex.sqrt (-1 / z - 1) * Complex.sqrt z +
        Complex.I * Complex.sqrt (z + 1)).im := by
    rw [Complex.add_im]
    linarith
  have hsum :
      Complex.sqrt (-1 / z - 1) * Complex.sqrt z +
        Complex.I * Complex.sqrt (z + 1) ≠ 0 := by
    intro h
    rw [h] at hsum_im
    simp at hsum_im
  have hprod :
      (Complex.sqrt (-1 / z - 1) * Complex.sqrt z -
        Complex.I * Complex.sqrt (z + 1)) *
      (Complex.sqrt (-1 / z - 1) * Complex.sqrt z +
        Complex.I * Complex.sqrt (z + 1)) = 0 := by
    have e : ∀ a b : ℂ, (a - b) * (a + b) =
        a ^ 2 - b ^ 2 := by
      intro a b
      ring
    rw [e, ha, hb]
    ring
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hsum

theorem eta_S_48 (z : ℂ) (hz : 0 < z.im) :
    ModularForm.eta (-1 / z) =
      (Complex.sqrt Complex.I)⁻¹ *
        (Complex.sqrt z * ModularForm.eta z) := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv
    (show z ∈ UpperHalfPlane.upperHalfPlaneSet from hz)
  simpa only [
    Function.comp_apply,
    Pi.smul_apply,
    Pi.mul_apply,
    smul_eq_mul
  ] using h

theorem eta_sub_one_48 (v : ℂ) :
    ModularForm.eta v =
      cexp (2 * π * I / 24) *
        ModularForm.eta (v - 1) := by
  have h := eta_add_one_48 (v - 1)
  rwa [sub_add_cancel] at h

theorem eta_L_48 (z : ℂ) (hz : 0 < z.im) :
    ModularForm.eta (z / (z + 1)) =
      cexp (-(π : ℂ) * I / 12) *
        Complex.sqrt (z + 1) * ModularForm.eta z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hz1 : 0 < (z + 1).im := by
    simpa using hz
  have hz1ne : z + 1 ≠ 0 := by
    intro h
    rw [h] at hz1
    simp at hz1
  have hv : 0 < (-1 / z).im := by
    have h1 : (-1 / z) = -(z⁻¹) := by
      rw [neg_div, one_div]
    rw [h1, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr hz0)
  have hwim : 0 < (-1 / z - 1).im := by
    simpa using hv
  have harg : z / (z + 1) =
      -1 / (-1 / z - 1) := by
    have h1 : (-1 / z - 1) = -(z + 1) / z := by
      field_simp; ring
    rw [h1]
    field_simp
  have hS := eta_S_48 (-1 / z - 1) hwim
  have hSz := eta_S_48 z hz
  have hT :
      ModularForm.eta (-1 / z) =
        cexp (2 * π * I / 24) *
          ModularForm.eta (-1 / z - 1) :=
    eta_sub_one_48 _
  have he0 :
      cexp (2 * π * I / 24) ≠ 0 :=
    Complex.exp_ne_zero _
  have hηw :
      ModularForm.eta (-1 / z - 1) =
        (cexp (2 * π * I / 24))⁻¹ *
          ModularForm.eta (-1 / z) := by
    rw [hT, ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
  have hc :
      (cexp (2 * π * I / 24))⁻¹ =
        cexp (-(π : ℂ) * I / 12) := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hbranch := branch_48 z hz
  have hsI := (sqrt_facts_48 Complex.I (by simp)).1
  have key : ∀ s w' q c' e : ℂ,
      s⁻¹ * (w' * (c' * (s⁻¹ * (q * e)))) =
        (s ^ 2)⁻¹ * (w' * q) * c' * e := by
    intro s w' q c' e
    ring
  rw [harg, hS, hηw, hc, hSz, key, hsI, hbranch]
  have hI :
      Complex.I⁻¹ *
        (Complex.I * Complex.sqrt (z + 1)) =
        Complex.sqrt (z + 1) := by
    rw [← mul_assoc,
      inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
  rw [hI]
  ring

def EtaPhase48 (a b c d : ℕ) (z : ℂ) : Prop :=
  ModularForm.eta
      (((a : ℂ) * z + b) /
        ((c : ℂ) * z + d)) =
    cexp ((π : ℂ) * I *
      ((phiPositive a b c d - 3 : ℚ) : ℂ) / 12) *
      Complex.sqrt ((c : ℂ) * z + d) *
      ModularForm.eta z

theorem phiPositive_L_48 :
    phiPositive 1 0 1 1 = 2 := by
  norm_num [
    phiPositive, dedekindNat,
    sawNat, Finset.sum_range_succ
  ]

theorem eta_L_phase_48 (z : ℂ) (hz : 0 < z.im) :
    EtaPhase48 1 0 1 1 z := by
  unfold EtaPhase48
  rw [phiPositive_L_48]
  have hargs :
      (((1 : ℕ) : ℂ) * z + ((0 : ℕ) : ℂ)) /
        (((1 : ℕ) : ℂ) * z + ((1 : ℕ) : ℂ)) =
        z / (z + 1) := by
    simp
  have hden :
      ((1 : ℕ) : ℂ) * z + ((1 : ℕ) : ℂ) =
        z + 1 := by
    simp
  have hexp :
      cexp ((π : ℂ) * I *
        (((2 : ℚ) - 3 : ℚ) : ℂ) / 12) =
        cexp (-(π : ℂ) * I / 12) := by
    congr 1
    push_cast
    ring
  rw [hargs, hden, hexp]
  exact eta_L_48 z hz

end FinalProof
