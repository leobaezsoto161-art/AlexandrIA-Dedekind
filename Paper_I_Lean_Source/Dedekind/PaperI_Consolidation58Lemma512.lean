import Dedekind.PaperI_Lemma59ExactMultiplier57C
import Dedekind.ConsolidationMatrices
import Dedekind.PaperI_Consolidation58Shared

/-! This module was included in the successful R19 clean-source build. -/
set_option maxHeartbeats 4000000
noncomputable section
open scoped Real MatrixGroups
namespace FinalProof
namespace Consolidation58
open Lemma52Character Lemma52Canonical Lemma53CuspR6 Lemma59Exact57C LogRademacher57B ExactLog
/-! # D.  Lemma 5.12 — positive representative of a negative character -/

/-- Translation `[[1,n],[0,1]]` as an element of SL₂(ℤ). -/

def TelSL58 (n : ℤ) : SL2Z44_R3 :=

  ⟨!![1, n; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

theorem TelSL58_mem (m : ℕ) (n : ℤ) : TelSL58 n ∈ actualGamma0_44_R3 m := by

  rw [actualGamma0_mem_44_R3]

  unfold lowerLeftZero_44_R3

  have h : (TelSL58 n).1 1 0 = 0 := rfl

  rw [h]

  simp

def TelΓ58 (m : ℕ) (n : ℤ) : ↥(actualGamma0_44_R3 m) :=

  ⟨TelSL58 n, TelSL58_mem m n⟩

theorem TelΓ58_00 (m : ℕ) (n : ℤ) : (TelΓ58 m n).val.val 0 0 = 1 := rfl

theorem TelΓ58_01 (m : ℕ) (n : ℤ) : (TelΓ58 m n).val.val 0 1 = n := rfl

theorem TelΓ58_10 (m : ℕ) (n : ℤ) : (TelΓ58 m n).val.val 1 0 = 0 := rfl

theorem TelΓ58_11 (m : ℕ) (n : ℤ) : (TelΓ58 m n).val.val 1 1 = 1 := rfl

theorem Tel_action_58 (m : ℕ) (n : ℤ) (z : UpperHalfPlane) :

    ((actualGamma0Action_44_R3 m (TelΓ58 m n) z : UpperHalfPlane) : ℂ)

      = (z : ℂ) + (n : ℂ) := by

  show ((TelSL58 n • z : UpperHalfPlane) : ℂ) = _

  rw [coe_action_formula_54]

  have h00 : (TelSL58 n).1 0 0 = 1 := rfl

  have h01 : (TelSL58 n).1 0 1 = n := rfl

  have h10 : (TelSL58 n).1 1 0 = 0 := rfl

  have h11 : (TelSL58 n).1 1 1 = 1 := rfl

  rw [h00, h01, h10, h11]

  simp

/-- The fixed root is 1-periodic, because `N ≡ 1 (mod 48)`. -/

theorem root_add_one_58 (m : ℕ) (h48 : (m ^ 4) % 48 = 1)

    (z : ℂ) (hz : 0 < z.im) :

    manuscriptRoot54C1 (m ^ 4) (z + 1) = manuscriptRoot54C1 (m ^ 4) z := by

  have hl : IsEtaLog chosenEtaLog54C1 :=

    ⟨chosenEtaLog54C1_spec.1, chosenEtaLog54C1_spec.2⟩

  have hmpos : 0 < m := by

    rcases Nat.eq_zero_or_pos m with h | h

    · subst h; simp at h48

    · exact h

  have hN : 0 < m ^ 4 := pow_pos hmpos 4

  obtain ⟨t, ht⟩ : ∃ t : ℕ, m ^ 4 = 48 * t + 1 := by

    refine ⟨m ^ 4 / 48, ?_⟩

    have h := Nat.div_add_mod (m ^ 4) 48

    rw [h48] at h

    exact h.symm

  have hNz : 0 < (((m ^ 4 : ℕ) : ℂ) * z).im :=

    eta_positive_scale_upper_33 (m ^ 4) z hN hz

  have h1 := log_add_nat57 chosenEtaLog54C1 hl (m ^ 4)

    (((m ^ 4 : ℕ) : ℂ) * z) hNz

  have h2 := eta_log_T_56 chosenEtaLog54C1 hl z hz

  have e : ((m ^ 4 : ℕ) : ℂ) * (z + 1)

      = ((m ^ 4 : ℕ) : ℂ) * z + ((m ^ 4 : ℕ) : ℂ) := by ring

  have hNc : ((m ^ 4 : ℕ) : ℂ) = 48 * (t : ℂ) + 1 := by exact_mod_cast ht

  have hexp : Complex.exp

      ((chosenEtaLog54C1 (((m ^ 4 : ℕ) : ℂ) * z) - chosenEtaLog54C1 z) / 2

        + (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))

      = Complex.exp

      ((chosenEtaLog54C1 (((m ^ 4 : ℕ) : ℂ) * z) - chosenEtaLog54C1 z) / 2) := by

    rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

  unfold manuscriptRoot54C1 g54

  rw [e, h1, h2, ← hexp]

  congr 1

  rw [hNc]

  ring

theorem root_add_nat_58 (m : ℕ) (h48 : (m ^ 4) % 48 = 1) (k : ℕ)

    (w : ℂ) (hw : 0 < w.im) :

    manuscriptRoot54C1 (m ^ 4) (w + (k : ℂ)) = manuscriptRoot54C1 (m ^ 4) w := by

  induction k with

  | zero => simp

  | succ k ih =>

    have hw' : 0 < (w + (k : ℂ)).im := by simpa using hw

    have e : w + ((k + 1 : ℕ) : ℂ) = (w + (k : ℂ)) + 1 := by push_cast; ring

    rw [e, root_add_one_58 m h48 _ hw', ih]

theorem root_add_int_58 (m : ℕ) (h48 : (m ^ 4) % 48 = 1) (n : ℤ)

    (w : ℂ) (hw : 0 < w.im) :

    manuscriptRoot54C1 (m ^ 4) (w + (n : ℂ)) = manuscriptRoot54C1 (m ^ 4) w := by

  cases n with
  | ofNat k =>
    simpa using root_add_nat_58 m h48 k w hw
  | negSucc k =>
    have hw2 : 0 < (w + ((Int.negSucc k : ℤ) : ℂ)).im := by simpa using hw
    have h := root_add_nat_58 m h48 (k + 1) (w + ((Int.negSucc k : ℤ) : ℂ)) hw2
    have e : w + ((Int.negSucc k : ℤ) : ℂ) + ((k + 1 : ℕ) : ℂ) = w := by
      push_cast; ring
    rw [e] at h
    exact h.symm

theorem root_ne_zero_58 (N : ℕ) (z : ℂ) : manuscriptRoot54C1 N z ≠ 0 :=

  g54_ne_zero N chosenEtaLog54C1 z

/-- Any element acting on `ℍ` as an integer translation lies in `ker χ`. -/

theorem chi_eq_one_of_shift_58 (m : ℕ) (h48 : (m ^ 4) % 48 = 1)

    (χ : ↥(actualGamma0_44_R3 m) →* ℤˣ)

    (hχ : ∀ (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),

      manuscriptRoot54C1 (m ^ 4)

          ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ)

        = (((χ γ : ℤˣ) : ℤ) : ℂ) * manuscriptRoot54C1 (m ^ 4) (z : ℂ))

    (γ : ↥(actualGamma0_44_R3 m)) (n : ℤ)

    (hshift : ∀ z : UpperHalfPlane,

      ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ) = (z : ℂ) + (n : ℂ)) :

    χ γ = 1 := by

  have h := hχ γ UpperHalfPlane.I

  rw [hshift UpperHalfPlane.I,

    root_add_int_58 m h48 n _ UpperHalfPlane.I.coe_im_pos] at h

  have hne := root_ne_zero_58 (m ^ 4) ((UpperHalfPlane.I : UpperHalfPlane) : ℂ)

  have h2 : ((((χ γ : ℤˣ) : ℤ) : ℂ) - 1)

      * manuscriptRoot54C1 (m ^ 4) ((UpperHalfPlane.I : UpperHalfPlane) : ℂ) = 0 := by

    linear_combination -h

  rcases mul_eq_zero.mp h2 with h3 | h3

  · have h4 : (((χ γ : ℤˣ) : ℤ) : ℂ) = 1 := sub_eq_zero.mp h3

    have h5 : ((χ γ : ℤˣ) : ℤ) = 1 := by exact_mod_cast h4

    exact Units.ext (by simpa using h5)

  · exact absurd h3 hne

/-- Paper I, Lemma 5.12.  `χ` is any homomorphism satisfying the transformation

law (5.6) for the fixed root; `hnt` is the manuscript hypothesis "χ_N is

nontrivial", `h48` the hypothesis `N ≡ 1 (mod 48)`. -/

theorem paper1_lemma_5_12_58

    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)

    (h48 : (m ^ 4) % 48 = 1)

    (χ : ↥(actualGamma0_44_R3 m) →* ℤˣ)

    (hχ : ∀ (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),

      manuscriptRoot54C1 (m ^ 4)

          ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ)

        = (((χ γ : ℤˣ) : ℤ) : ℂ) * manuscriptRoot54C1 (m ^ 4) (z : ℂ))

    (hnt : χ ≠ 1) :

    ∃ G : ↥(actualGamma0_44_R3 m), StrictlyPositive58 G.val ∧ χ G = -1 := by

  refine And.right (And.intro hm ?_)
  refine And.right (And.intro hcop ?_)
  -- Step 1: an element with χ = -1

  obtain ⟨γ, hγ1⟩ : ∃ γ : ↥(actualGamma0_44_R3 m), χ γ ≠ 1 := by

    by_contra hcon

    push Not at hcon

    exact hnt (MonoidHom.ext fun γ => by simpa using hcon γ)

  have hγ : χ γ = -1 := by
    have hh : ((χ γ : ℤˣ) : ℤ) * (↑((χ γ)⁻¹) : ℤ) = 1 := by
      simp
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hh with (⟨hval,_⟩ | ⟨hval,_⟩)
    · exact (hγ1 (Units.ext (by simpa using hval))).elim
    · exact Units.ext (by simpa using hval)

  -- Step 2: positive lower-left entry (the entry is nonzero, else χ = 1)

  obtain ⟨γ1, hγ1', hepos⟩ :

      ∃ γ1 : ↥(actualGamma0_44_R3 m), χ γ1 = -1 ∧ 0 < γ1.val.val 1 0 := by

    rcases lt_trichotomy (γ.val.val 1 0) 0 with hlt | heq | hgt

    · refine ⟨γ⁻¹, ?_, ?_⟩

      · rw [map_inv, hγ]

        first | exact Int.units_inv_eq_self _

      · have h : (γ⁻¹).val.val 1 0 = -γ.val.val 1 0 := by

          have h' : ((γ⁻¹).val.val : Matrix (Fin 2) (Fin 2) ℤ)

              = Matrix.adjugate γ.val.val := rfl

          rw [h', Matrix.adjugate_fin_two]

          first | rfl

        rw [h]; linarith

    · exfalso

      apply hγ1

      have hdet := Matrix.SpecialLinearGroup.det_coe γ.val

      rw [Matrix.det_fin_two, heq] at hdet

      have hadet : γ.val.val 0 0 * γ.val.val 1 1 = 1 := by linarith

      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hadet with ⟨h1, h2⟩ | ⟨h1, h2⟩

      · refine chi_eq_one_of_shift_58 m h48 χ hχ γ (γ.val.val 0 1) ?_

        intro z

        show ((γ.val • z : UpperHalfPlane) : ℂ) = _

        rw [coe_action_formula_54, h1, h2, heq]

        simp

      · refine chi_eq_one_of_shift_58 m h48 χ hχ γ (-γ.val.val 0 1) ?_

        intro z

        show ((γ.val • z : UpperHalfPlane) : ℂ) = _

        rw [coe_action_formula_54, h1, h2, heq]

        first

        | (push_cast; ring)

    · exact ⟨γ, hγ, hgt⟩

  -- Step 3: right and left translations make all four entries positive

  obtain ⟨a, ha⟩ : ∃ a : ℤ, γ1.val.val 0 0 = a := ⟨_, rfl⟩

  obtain ⟨b, hb⟩ : ∃ b : ℤ, γ1.val.val 0 1 = b := ⟨_, rfl⟩

  obtain ⟨e, he⟩ : ∃ e : ℤ, γ1.val.val 1 0 = e := ⟨_, rfl⟩

  obtain ⟨d, hd⟩ : ∃ d : ℤ, γ1.val.val 1 1 = d := ⟨_, rfl⟩

  rw [he] at hepos

  have he1 : (1 : ℤ) ≤ e := by omega

  have chiTel : ∀ n : ℤ, χ (TelΓ58 m n) = 1 := fun n =>

    chi_eq_one_of_shift_58 m h48 χ hχ _ n (Tel_action_58 m n)

  -- k and ℓ

  have hk0 : (0 : ℤ) ≤ |d| + 1 := by positivity

  have hek : (1 : ℤ) * (|d| + 1) ≤ e * (|d| + 1) :=

    mul_le_mul_of_nonneg_right he1 hk0

  have hD : 0 < e * (|d| + 1) + d := by

    nlinarith [neg_abs_le d, hek, abs_nonneg d]

  have hℓ0 : (0 : ℤ) ≤ |a| + |a * (|d| + 1) + b| + 1 := by positivity

  have hℓe : (1 : ℤ) * (|a| + |a * (|d| + 1) + b| + 1)

      ≤ e * (|a| + |a * (|d| + 1) + b| + 1) :=

    mul_le_mul_of_nonneg_right he1 hℓ0

  have hD1 : (1 : ℤ) ≤ e * (|d| + 1) + d := by omega

  have hℓD : (|a| + |a * (|d| + 1) + b| + 1) * 1

      ≤ (|a| + |a * (|d| + 1) + b| + 1) * (e * (|d| + 1) + d) :=

    mul_le_mul_of_nonneg_left hD1 hℓ0

  -- entries of X = γ1 * T^k and G = T^ℓ * X

  have hX00 : (γ1 * TelΓ58 m (|d| + 1)).val.val 0 0 = a := by

    rw [prod_entries_58, TelΓ58_00, TelΓ58_10, ha, hb]; ring

  have hX01 : (γ1 * TelΓ58 m (|d| + 1)).val.val 0 1 = a * (|d| + 1) + b := by

    rw [prod_entries_58, TelΓ58_01, TelΓ58_11, ha, hb]; ring

  have hX10 : (γ1 * TelΓ58 m (|d| + 1)).val.val 1 0 = e := by

    rw [prod_entries_58, TelΓ58_00, TelΓ58_10, he, hd]; ring

  have hX11 : (γ1 * TelΓ58 m (|d| + 1)).val.val 1 1 = e * (|d| + 1) + d := by

    rw [prod_entries_58, TelΓ58_01, TelΓ58_11, he, hd]; ring

  have hG00 : (TelΓ58 m (|a| + |a * (|d| + 1) + b| + 1)

      * (γ1 * TelΓ58 m (|d| + 1))).val.val 0 0

      = a + (|a| + |a * (|d| + 1) + b| + 1) * e := by

    rw [prod_entries_58, hX00, hX10, TelΓ58_00, TelΓ58_01]; ring

  have hG01 : (TelΓ58 m (|a| + |a * (|d| + 1) + b| + 1)

      * (γ1 * TelΓ58 m (|d| + 1))).val.val 0 1

      = (a * (|d| + 1) + b)

        + (|a| + |a * (|d| + 1) + b| + 1) * (e * (|d| + 1) + d) := by

    rw [prod_entries_58, hX01, hX11, TelΓ58_00, TelΓ58_01]; ring

  have hG10 : (TelΓ58 m (|a| + |a * (|d| + 1) + b| + 1)

      * (γ1 * TelΓ58 m (|d| + 1))).val.val 1 0 = e := by

    rw [prod_entries_58, hX00, hX10, TelΓ58_10, TelΓ58_11]; ring

  have hG11 : (TelΓ58 m (|a| + |a * (|d| + 1) + b| + 1)

      * (γ1 * TelΓ58 m (|d| + 1))).val.val 1 1 = e * (|d| + 1) + d := by

    rw [prod_entries_58, hX01, hX11, TelΓ58_10, TelΓ58_11]; ring

  refine ⟨TelΓ58 m (|a| + |a * (|d| + 1) + b| + 1)

      * (γ1 * TelΓ58 m (|d| + 1)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩

  · rw [hG00]; nlinarith [neg_abs_le a, abs_nonneg (a * (|d| + 1) + b), hℓe]

  · rw [hG01]; nlinarith [neg_abs_le (a * (|d| + 1) + b), abs_nonneg a, hℓD]

  · rw [hG10]; exact hepos

  · rw [hG11]; exact hD

  · rw [map_mul, map_mul, chiTel, chiTel, hγ1']

    simp

/-- Lemma 5.12 for the frozen actual character `actualFixedChi55R6`. -/

theorem paper1_lemma_5_12_fixed_chi_58

    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)

    (h48 : (m ^ 4) % 48 = 1)

    (hnt : actualFixedChi55R6 m hm hcop ≠ 1) :

    ∃ G : ↥(actualGamma0_44_R3 m), StrictlyPositive58 G.val ∧

      actualFixedChi55R6 m hm hcop G = -1 :=

  paper1_lemma_5_12_58 m hm hcop h48 (actualFixedChi55R6 m hm hcop)

    (actualFixedChi_spec_55R6 m hm hcop) hnt


/-- Exact fixed-character Lemma 5.12 in Astra's positivity notation. -/
theorem paper1_lemma_5_12_shared_58
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (h48 : (m ^ 4) % 48 = 1)
    (hnt : actualFixedChi55R6 m hm hcop ≠ 1) :
    ∃ G : ↥(actualGamma0_44_R3 m),
      Consolidation.Positive G.val ∧ actualFixedChi55R6 m hm hcop G = -1 := by
  obtain ⟨G,hG,hneg⟩ := paper1_lemma_5_12_fixed_chi_58 m hm hcop h48 hnt
  exact ⟨G,(positive_iff_58 G.val).1 hG,hneg⟩

end Consolidation58
end FinalProof
