
import Dedekind.PaperI_ExactLogRademacher57B
import Dedekind.PaperI_Lemma53CuspBridge55_R6

/-!
Paper I V2, Lemma 5.9.

Use the universal exact logarithmic transformation of Test 57-B
for the two signed companion matrices.

The actual eta quotient is invariant by Test 53.
The actual fixed root and its character are supplied by Test 54-C1-R1
and Test 55-R6.

No new arithmetic parity theorem is required.
No character formula, invariance or logarithmic transformation
is introduced as an assumption.
-/

set_option maxHeartbeats 4000000

noncomputable section

open Complex
open scoped Real MatrixGroups

namespace FinalProof.Lemma59Exact57C

open FinalProof.ExactLog
open FinalProof.LogRademacher57B
open FinalProof.Lemma52Canonical
open FinalProof.Lemma52Character
open FinalProof.Lemma53CuspR6

/-- Paper I equation (5.3).

For gamma = [[a,b],[N*c,d]], the companion matrix is
[[a,N*b],[c,d]].

The signed Rademacher convention is exactly that of Test 57-B.
-/
def phase57C
    (m : ℕ)
    (γ : ↥(actualGamma0_44_R3 m))
    (c : ℤ) : ℚ :=
  phiSigned57
    (γ.val.val 0 0)
    (((m ^ 4 : ℕ) : ℤ) * γ.val.val 0 1)
    c
    (γ.val.val 1 1)
  -
  phiSigned57
    (γ.val.val 0 0)
    (γ.val.val 0 1)
    (γ.val.val 1 0)
    (γ.val.val 1 1)

/-- The exact ratio of the actual fixed roots.

Both logarithmic identities are applied without sign restrictions
on a, b or d.

The common logarithmic automorphy term cancels exactly.
-/
theorem exact_root_ratio57C
    (m : ℕ) (hm : 1 < m)
    (γ : ↥(actualGamma0_44_R3 m))
    (c : ℤ) (hc : 0 < c)
    (hC : γ.val.val 1 0 = ((m ^ 4 : ℕ) : ℤ) * c)
    (z : UpperHalfPlane) :
    manuscriptRoot54C1 (m ^ 4)
      ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ)
      /
    manuscriptRoot54C1 (m ^ 4) (z : ℂ)
      =
    Complex.exp
      ((π : ℂ) * I * (phase57C m γ c : ℂ) / 24) := by

  let N : ℕ := m ^ 4
  let n : ℤ := (N : ℤ)

  let a : ℤ := γ.val.val 0 0
  let b : ℤ := γ.val.val 0 1
  let C : ℤ := γ.val.val 1 0
  let d : ℤ := γ.val.val 1 1

  let w : UpperHalfPlane :=
    actualGamma0Action_44_R3 m γ z

  let ell : ℂ → ℂ := chosenEtaLog54C1

  have hl : IsEtaLog ell :=
    ⟨chosenEtaLog54C1_spec.1,
      chosenEtaLog54C1_spec.2⟩

  have hN : 0 < N := by
    dsimp [N]
    exact pow_pos (by omega : 0 < m) 4

  have hn : 0 < n := by
    change (0 : ℤ) < (N : ℤ)
    exact_mod_cast hN

  change C = n * c at hC

  have hCpos : 0 < C := by
    rw [hC]
    exact mul_pos hn hc

  have detG : a * d - b * C = 1 := by
    simpa only [a, b, C, d, Matrix.det_fin_two]
      using γ.val.property

  have detK : a * d - (n * b) * c = 1 := by
    rw [hC] at detG
    linear_combination detG

  have hfrac := coe_action_formula_54 γ.val z

  have hact :=
    (eq_div_iff (action_denom_ne_zero_54 γ.val z)).mp hfrac

  change
    (w : ℂ) * ((C : ℂ) * (z : ℂ) + d) =
      (a : ℂ) * (z : ℂ) + b at hact

  -- Both companion matrices have the same denominator.
  have hden :
      (c : ℂ) * ((N : ℂ) * (z : ℂ)) + d =
        (C : ℂ) * (z : ℂ) + d := by
    rw [hC]
    dsimp only [n]
    push_cast
    ring

  -- K_N(gamma)(N*z) = N*gamma(z).
  have hactK :
      ((N : ℂ) * (w : ℂ)) *
        ((c : ℂ) * ((N : ℂ) * (z : ℂ)) + d) =
      (a : ℂ) * ((N : ℂ) * (z : ℂ)) +
        ((n * b : ℤ) : ℂ) := by
    rw [hden]
    dsimp only [n]
    push_cast
    linear_combination (N : ℂ) * hact

  have hzN : 0 < ((N : ℂ) * (z : ℂ)).im := by
    have hnR : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast hN
    simpa [Complex.mul_im] using mul_pos hnR z.im_pos

  have hwN : 0 < ((N : ℂ) * (w : ℂ)).im := by
    have hnR : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast hN
    simpa [Complex.mul_im] using mul_pos hnR w.im_pos

  -- Invoke the certified universal signed-entry transformation.
  have hG := signed_exact57 ell hl
    a b C d hCpos detG
    (z : ℂ) (w : ℂ)
    z.im_pos w.im_pos hact

  have hK := signed_exact57 ell hl
    a (n * b) c d hc detK
    ((N : ℂ) * (z : ℂ))
    ((N : ℂ) * (w : ℂ))
    hzN hwN hactK

  rw [hden] at hK

  -- Exact cancellation, with no logarithmic branch integer.
  have harg :
      (ell ((N : ℂ) * (w : ℂ)) - ell (w : ℂ)) / 2
        -
      (ell ((N : ℂ) * (z : ℂ)) - ell (z : ℂ)) / 2
        =
      (π : ℂ) * I * (phase57C m γ c : ℂ) / 24 := by

    change
      (ell ((N : ℂ) * (w : ℂ)) - ell (w : ℂ)) / 2
        -
      (ell ((N : ℂ) * (z : ℂ)) - ell (z : ℂ)) / 2
        =
      (π : ℂ) * I *
        ((phiSigned57 a (n * b) c d -
          phiSigned57 a b C d : ℚ) : ℂ) / 24

    push_cast
    linear_combination hK / 2 - hG / 2

  change
    Complex.exp
      ((ell ((N : ℂ) * (w : ℂ)) - ell (w : ℂ)) / 2)
      /
    Complex.exp
      ((ell ((N : ℂ) * (z : ℂ)) - ell (z : ℂ)) / 2)
      =
    Complex.exp
      ((π : ℂ) * I * (phase57C m γ c : ℂ) / 24)

  rw [← Complex.exp_sub, harg]

/-- Paper I Lemma 5.9.

The integer k is independent of z.
The actual root ratio is the exponential phase and (-1)^k.
The actual genuine character is identified with the same sign.

No assumed phase divisibility.
No assumed character formula.
-/
theorem paper1_lemma_5_9
    (m : ℕ) (hm : 1 < m)
    (hcop : Nat.Coprime m 6)
    (γ : ↥(actualGamma0_44_R3 m))
    (c : ℤ) (hc : 0 < c)
    (hC : γ.val.val 1 0 = ((m ^ 4 : ℕ) : ℤ) * c) :
    ∃ k : ℤ,
      phase57C m γ c = 24 * (k : ℚ) ∧
      ∀ z : UpperHalfPlane,

        manuscriptRoot54C1 (m ^ 4)
          ((actualGamma0Action_44_R3 m γ z :
            UpperHalfPlane) : ℂ)
          /
        manuscriptRoot54C1 (m ^ 4) (z : ℂ)
          =
        Complex.exp
          ((π : ℂ) * I * (phase57C m γ c : ℂ) / 24)

        ∧

        Complex.exp
          ((π : ℂ) * I * (phase57C m γ c : ℂ) / 24)
          = (-1 : ℂ) ^ k

        ∧

        (((actualFixedChi55R6 m hm hcop γ : ℤˣ) :
          ℤ) : ℂ)
          = (-1 : ℂ) ^ k := by

  have hroot :=
    paper1_lemma_5_2_fixed_root_54C1 m hm hcop

  have hR := exact_root_ratio57C m hm γ c hc hC

  -- The phase does not depend on z.
  -- Evaluate its square at the fixed base point i.
  let z0 : UpperHalfPlane := UpperHalfPlane.I

  let w0 : UpperHalfPlane :=
    actualGamma0Action_44_R3 m γ z0

  have hsq :
      manuscriptRoot54C1 (m ^ 4) (w0 : ℂ) ^ 2 =
        manuscriptRoot54C1 (m ^ 4) (z0 : ℂ) ^ 2 := by
    calc
      manuscriptRoot54C1 (m ^ 4) (w0 : ℂ) ^ 2 =
          actualEtaQuotient33 (m ^ 4) (w0 : ℂ) :=
        hroot.2.2.1 _ w0.coe_im_pos
      _ = actualEtaQuotient33 (m ^ 4) (z0 : ℂ) :=
        Lemma51Invariance.actual_eta_quotient_invariant
          m hm hcop γ z0
      _ = manuscriptRoot54C1 (m ^ 4) (z0 : ℂ) ^ 2 :=
        (hroot.2.2.1 _ z0.coe_im_pos).symm

  have hnz0 :
      manuscriptRoot54C1 (m ^ 4) (z0 : ℂ) ≠ 0 :=
    hroot.2.1 _ z0.coe_im_pos

  have hratio_sq :
      (manuscriptRoot54C1 (m ^ 4) (w0 : ℂ) /
        manuscriptRoot54C1 (m ^ 4) (z0 : ℂ)) ^ 2
        = 1 := by
    rw [div_pow, hsq]
    exact div_self (pow_ne_zero 2 hnz0)

  have hR0 :
      manuscriptRoot54C1 (m ^ 4) (w0 : ℂ) /
        manuscriptRoot54C1 (m ^ 4) (z0 : ℂ)
        =
      Complex.exp
        ((π : ℂ) * I * (phase57C m γ c : ℂ) / 24) :=
    hR z0

  rw [hR0, ← Complex.exp_nat_mul] at hratio_sq

  have hperiod :
      Complex.exp
        ((π : ℂ) * I * (phase57C m γ c : ℂ) / 12)
        = 1 := by
    convert hratio_sq using 1; push_cast; ring

  -- Exact kernel of the complex exponential.
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hperiod

  have hpi : (π : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero

  have hpiI : (π : ℂ) * I ≠ 0 :=
    mul_ne_zero hpi Complex.I_ne_zero

  have hphaseC :
      (phase57C m γ c : ℂ) = 24 * (k : ℂ) := by
    apply mul_left_cancel₀ hpiI
    linear_combination 12 * hk

  have hphaseQ :
      phase57C m γ c = 24 * (k : ℚ) := by
    exact_mod_cast hphaseC

  -- exp(pi*i*k) = (-1)^k, for all integer k, including negative k.
  have hsign :
      Complex.exp
        ((π : ℂ) * I * (phase57C m γ c : ℂ) / 24)
        = (-1 : ℂ) ^ k := by
    rw [hphaseC]
    have e :
        (π : ℂ) * I * (24 * (k : ℂ)) / 24 =
          (k : ℂ) * ((π : ℂ) * I) := by ring
    rw [e, Complex.exp_int_mul, Complex.exp_pi_mul_I]

  refine ⟨k, hphaseQ, ?_⟩

  intro z

  refine ⟨hR z, hsign, ?_⟩

  have hnz :
      manuscriptRoot54C1 (m ^ 4) (z : ℂ) ≠ 0 :=
    hroot.2.1 _ z.coe_im_pos

  have hχ := actualFixedChi_spec_55R6
    m hm hcop γ z

  have hχratio :
      manuscriptRoot54C1 (m ^ 4)
        ((actualGamma0Action_44_R3 m γ z :
          UpperHalfPlane) : ℂ)
        /
      manuscriptRoot54C1 (m ^ 4) (z : ℂ)
        =
      (((actualFixedChi55R6 m hm hcop γ : ℤˣ) :
        ℤ) : ℂ) :=
    (div_eq_iff hnz).2 hχ

  exact hχratio.symm.trans ((hR z).trans hsign)

/-- The manuscript's c > 0 condition follows from the actual
Gamma_0 membership and positive lower-left entry.

Thus the preceding result applies to every required group element,
without requiring a separately supplied divisibility assumption.
-/
theorem paper1_lemma_5_9_all_positive
    (m : ℕ) (hm : 1 < m)
    (hcop : Nat.Coprime m 6)
    (γ : ↥(actualGamma0_44_R3 m))
    (hC : 0 < γ.val.val 1 0) :
    ∃ c k : ℤ,
      0 < c ∧
      γ.val.val 1 0 = ((m ^ 4 : ℕ) : ℤ) * c ∧
      phase57C m γ c = 24 * (k : ℚ) ∧
      ∀ z : UpperHalfPlane,

        manuscriptRoot54C1 (m ^ 4)
          ((actualGamma0Action_44_R3 m γ z :
            UpperHalfPlane) : ℂ)
          /
        manuscriptRoot54C1 (m ^ 4) (z : ℂ)
          =
        Complex.exp
          ((π : ℂ) * I * (phase57C m γ c : ℂ) / 24)

        ∧

        Complex.exp
          ((π : ℂ) * I * (phase57C m γ c : ℂ) / 24)
          = (-1 : ℂ) ^ k

        ∧

        (((actualFixedChi55R6 m hm hcop γ : ℤˣ) :
          ℤ) : ℂ)
          = (-1 : ℂ) ^ k := by

  have hlevel :=
    (actualGamma0_mem_44_R3 m γ.val).mp γ.property

  have hdvd :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd
      (γ.val.val 1 0) (m ^ 4)).mp hlevel

  obtain ⟨c, hc⟩ := hdvd

  have hn : 0 < ((m ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast pow_pos (by omega : 0 < m) 4

  have hcpos : 0 < c :=
    pos_of_mul_pos_right (hc ▸ hC) hn.le

  obtain ⟨k, hk, h⟩ :=
    paper1_lemma_5_9 m hm hcop γ c hcpos hc

  exact ⟨c, k, hcpos, hc, hk, h⟩

end FinalProof.Lemma59Exact57C
