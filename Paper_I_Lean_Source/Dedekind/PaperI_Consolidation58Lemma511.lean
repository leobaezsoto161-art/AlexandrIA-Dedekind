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
/-! # C.  Lemma 5.11 — homomorphism and symmetrization -/

/-- The scaled adjoint `[[a,c],[N b,d]]` as an element of SL₂(ℤ). -/

def sigmaSL58 (a b c d N : ℤ) (h : a * d - c * (N * b) = 1) : SL2Z44_R3 :=

  ⟨!![a, c; N * b, d], by rw [Matrix.det_fin_two_of]; exact h⟩

/-- `φ_N(γ) = Φ(K_N γ) − Φ(γ)` (frozen `phase57C`) equals the frozen `delta15`

on natural-number entries. -/

theorem phase57C_eq_delta15_58

    (m : ℕ) (γ : ↥(actualGamma0_44_R3 m)) (a b c d : ℕ)

    (ha : γ.val.val 0 0 = (a : ℤ)) (hb : γ.val.val 0 1 = (b : ℤ))

    (hd : γ.val.val 1 1 = (d : ℤ))

    (hc : γ.val.val 1 0 = ((m ^ 4 : ℕ) : ℤ) * (c : ℤ)) :

    phase57C m γ (c : ℤ) = delta15 (m ^ 2) a b c d := by

  have e1 : ((m ^ 4 : ℕ) : ℤ) * (b : ℤ) = (((m ^ 2 * m ^ 2) * b : ℕ) : ℤ) := by

    push_cast; ring

  have e2 : ((m ^ 4 : ℕ) : ℤ) * (c : ℤ) = (((m ^ 2 * m ^ 2) * c : ℕ) : ℤ) := by

    push_cast; ring

  unfold phase57C

  rw [ha, hb, hd, hc, e1, e2, phi_signed_nat57, phi_signed_nat57]

  rfl

/-- Paper I, Lemma 5.11.  `c` is the manuscript's `c` in `G = [[a,b],[Nc,d]]`;

`phase57C m G c` is `φ_N(G)`, and `W₁(C) = −Ψ(C)/12` is written out with

`Ψ(C) = Φ(C) − 3` and `Φ` the signed Rademacher expression `phiSigned57`. -/

theorem paper1_lemma_5_11_58

    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)

    (G : ↥(actualGamma0_44_R3 m)) (hG : StrictlyPositive58 G.val)

    (c : ℤ) (hc : G.val.val 1 0 = ((m ^ 4 : ℕ) : ℤ) * c) :

    ∃ S : ↥(actualGamma0_44_R3 m),

      S.val.val 0 0 = G.val.val 0 0 ∧

      S.val.val 0 1 = c ∧

      S.val.val 1 0 = ((m ^ 4 : ℕ) : ℤ) * G.val.val 0 1 ∧

      S.val.val 1 1 = G.val.val 1 1 ∧

      StrictlyPositive58 S.val ∧

      StrictlyPositive58 (G * S).val ∧

      InFq58 (m ^ 2) (G * S).val ∧

      phase57C m S (G.val.val 0 1) = phase57C m G c ∧

      phase57C m (G * S) ((G * S).val.val 0 1) = 2 * phase57C m G c ∧

      -(phiSigned57 ((G * S).val.val 0 0) ((G * S).val.val 0 1)

          ((G * S).val.val 1 0) ((G * S).val.val 1 1) - 3) / 12

        = phase57C m G c / 12 := by

  refine And.right (And.intro hcop ?_)
  clear hcop
  obtain ⟨hpa, hpb, hpc, hpd⟩ := hG

  have hmpos : 0 < m := by omega

  have hN4 : 0 < m ^ 4 := pow_pos hmpos 4

  have hNpos : (0 : ℤ) < ((m ^ 4 : ℕ) : ℤ) := by exact_mod_cast hN4

  have hq : 0 < m ^ 2 := pow_pos hmpos 2

  have hq2 : 0 < m ^ 2 * m ^ 2 := Nat.mul_pos hq hq

  have hcpos : 0 < c := by

    by_contra hneg

    push Not at hneg

    nlinarith [hNpos, hneg, hpc, hc]

  -- natural-number entries

  obtain ⟨a, ha⟩ : ∃ a : ℕ, G.val.val 0 0 = (a : ℤ) :=

    ⟨(G.val.val 0 0).toNat, (Int.toNat_of_nonneg hpa.le).symm⟩

  obtain ⟨b, hb⟩ : ∃ b : ℕ, G.val.val 0 1 = (b : ℤ) :=

    ⟨(G.val.val 0 1).toNat, (Int.toNat_of_nonneg hpb.le).symm⟩

  obtain ⟨d, hd⟩ : ∃ d : ℕ, G.val.val 1 1 = (d : ℤ) :=

    ⟨(G.val.val 1 1).toNat, (Int.toNat_of_nonneg hpd.le).symm⟩

  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c = (c' : ℤ) :=

    ⟨c.toNat, (Int.toNat_of_nonneg hcpos.le).symm⟩

  subst hc'

  have hapos : 0 < a := by

    have h := hpa; rw [ha] at h; exact_mod_cast h

  have hbpos : 0 < b := by

    have h := hpb; rw [hb] at h; exact_mod_cast h

  have hdpos : 0 < d := by

    have h := hpd; rw [hd] at h; exact_mod_cast h

  have hc'pos : 0 < c' := by exact_mod_cast hcpos

  -- determinant in ℕ

  have hdet := Matrix.SpecialLinearGroup.det_coe G.val

  rw [Matrix.det_fin_two, ha, hb, hd, hc] at hdet

  have hdetN : a * d = (m ^ 2 * m ^ 2) * b * c' + 1 := by

    have h2 : (a : ℤ) * d = ((m : ℤ) ^ 2 * (m : ℤ) ^ 2) * b * c' + 1 := by

      push_cast at hdet

      linear_combination hdet

    exact_mod_cast h2

  have hdetS : (a : ℤ) * d - (c' : ℤ) * (((m ^ 4 : ℕ) : ℤ) * b) = 1 := by

    push_cast at hdet ⊢

    linear_combination hdet

  -- the scaled adjoint, as an element of Γ₀(m⁴)

  have hmem : sigmaSL58 (a : ℤ) b c' d ((m ^ 4 : ℕ) : ℤ) hdetS

      ∈ actualGamma0_44_R3 m := by

    rw [actualGamma0_mem_44_R3]

    unfold lowerLeftZero_44_R3

    have h10 : (sigmaSL58 (a : ℤ) b c' d ((m ^ 4 : ℕ) : ℤ) hdetS).1 1 0

        = ((m ^ 4 : ℕ) : ℤ) * (b : ℤ) := rfl

    rw [h10]

    first

    | exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨(b : ℤ), rfl⟩

  obtain ⟨S, hS00, hS01, hS10, hS11⟩ :

      ∃ S : ↥(actualGamma0_44_R3 m),

        S.val.val 0 0 = (a : ℤ) ∧ S.val.val 0 1 = (c' : ℤ) ∧

        S.val.val 1 0 = ((m ^ 4 : ℕ) : ℤ) * (b : ℤ) ∧

        S.val.val 1 1 = (d : ℤ) :=

    ⟨⟨sigmaSL58 (a : ℤ) b c' d ((m ^ 4 : ℕ) : ℤ) hdetS, hmem⟩,

      rfl, rfl, rfl, rfl⟩

  -- entries of C = G * S

  have hC00 : (G * S).val.val 0 0 = ((productA16 (m ^ 2) a b : ℕ) : ℤ) := by

    rw [prod_entries_58, ha, hb, hS00, hS10]

    unfold productA16; push_cast; ring

  have hC01 : (G * S).val.val 0 1 = ((productU16 a b c' d : ℕ) : ℤ) := by

    rw [prod_entries_58, ha, hb, hS01, hS11]

    unfold productU16; push_cast; ring

  have hC10 : (G * S).val.val 1 0

      = (((m ^ 2 * m ^ 2) * productU16 a b c' d : ℕ) : ℤ) := by

    rw [prod_entries_58, hc, hd, hS00, hS10]

    unfold productU16; push_cast; ring

  have hC11 : (G * S).val.val 1 1 = ((productD16 (m ^ 2) c' d : ℕ) : ℤ) := by

    rw [prod_entries_58, hc, hd, hS01, hS11]

    unfold productD16; push_cast; ring

  have hC10' : (G * S).val.val 1 0

      = ((m ^ 4 : ℕ) : ℤ) * ((productU16 a b c' d : ℕ) : ℤ) := by

    rw [hC10]; push_cast; ring

  -- positivity in ℕ

  have hApos : 0 < productA16 (m ^ 2) a b := by

    unfold productA16

    first | positivity

  have hUpos : 0 < productU16 a b c' d := by

    unfold productU16

    first | positivity

  have hDpos : 0 < productD16 (m ^ 2) c' d := by

    unfold productD16

    first | positivity

  have hAposZ : (0 : ℤ) < ((productA16 (m ^ 2) a b : ℕ) : ℤ) := by exact_mod_cast hApos

  have hUposZ : (0 : ℤ) < ((productU16 a b c' d : ℕ) : ℤ) := by exact_mod_cast hUpos

  have hDposZ : (0 : ℤ) < ((productD16 (m ^ 2) c' d : ℕ) : ℤ) := by exact_mod_cast hDpos

  have hLposZ : (0 : ℤ) < (((m ^ 2 * m ^ 2) * productU16 a b c' d : ℕ) : ℤ) := by

    exact_mod_cast Nat.mul_pos hq2 hUpos

  -- frozen arithmetic

  have hinv := scaled_adjoint_defect_invariance_15 (m ^ 2) a b c' d hq hbpos hc'pos hdpos hdetN

  have hdbl := unconditional_product_doubling_22 (m ^ 2) a b c' d hq hbpos hc'pos hdpos hdetN

  have hw1 := scaled_adjoint_weight_bridge_22 (m ^ 2) a b c' d hq hbpos hc'pos hdpos hdetN

  have hdetC := scaled_product_determinant_16 (m ^ 2) a b c' d hdetN

  have hGph := phase57C_eq_delta15_58 m G a b c' d ha hb hd hc

  have hSph := phase57C_eq_delta15_58 m S a c' b d hS00 hS01 hS11 hS10

  have hCph := phase57C_eq_delta15_58 m (G * S) (productA16 (m ^ 2) a b)

    (productU16 a b c' d) (productU16 a b c' d) (productD16 (m ^ 2) c' d)

    hC00 hC01 hC11 hC10'

  have hdeq : deltaProduct16 (m ^ 2) a b c' d

      = delta15 (m ^ 2) (productA16 (m ^ 2) a b) (productU16 a b c' d)

          (productU16 a b c' d) (productD16 (m ^ 2) c' d) := rfl

  have hphi : phiSigned57 ((G * S).val.val 0 0) ((G * S).val.val 0 1)

      ((G * S).val.val 1 0) ((G * S).val.val 1 1)

      = phiProduct16 (m ^ 2) a b c' d := by

    rw [hC00, hC01, hC10, hC11, phi_signed_nat57]

    rfl

  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · rw [hS00, ha]

  · exact hS01

  · rw [hS10, hb]

  · rw [hS11, hd]

  · refine ⟨?_, ?_, ?_, ?_⟩

    · rw [hS00]; exact_mod_cast hapos

    · rw [hS01]; exact hcpos

    · rw [hS10]; exact mul_pos hNpos (by exact_mod_cast hbpos)

    · rw [hS11]; exact_mod_cast hdpos

  · refine ⟨?_, ?_, ?_, ?_⟩

    · rw [hC00]; exact hAposZ

    · rw [hC01]; exact hUposZ

    · rw [hC10]; exact hLposZ

    · rw [hC11]; exact hDposZ

  · refine ⟨?_, ?_, ?_, ?_, ?_⟩

    · rw [hC00]; exact hAposZ

    · rw [hC01]; exact hUposZ

    · rw [hC11]; exact hDposZ

    · rw [hC10, hC01]; push_cast; ring

    · rw [hC00, hC11, hC01]

      have h' : ((productA16 (m ^ 2) a b : ℕ) : ℤ) * ((productD16 (m ^ 2) c' d : ℕ) : ℤ)

          = ((m : ℤ) ^ 2 * (m : ℤ) ^ 2) * ((productU16 a b c' d : ℕ) : ℤ) ^ 2 + 1 := by

        exact_mod_cast hdetC

      push_cast

      linear_combination h'

  · rw [hb, hSph, hGph]

    exact hinv.symm

  · rw [hC01, hCph, hGph, ← hdeq]

    exact hdbl

  · rw [hphi, hGph]

    have hw1' := hw1

    unfold w1ViaRademacher22 psiProduct22 at hw1'

    exact hw1'


/-- Exact Lemma 5.11 endpoint using the same F_q and W_d as Lemmas 2.1 and 2.2. -/
theorem paper1_lemma_5_11_shared_58
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (G : ↥(actualGamma0_44_R3 m)) (hG : Consolidation.Positive G.val)
    (c : ℤ) (hc : G.val.val 1 0 = ((m ^ 4 : ℕ) : ℤ) * c) :
    ∃ S : ↥(actualGamma0_44_R3 m),
      S.val.val 0 0 = G.val.val 0 0 ∧ S.val.val 0 1 = c ∧
      S.val.val 1 0 = ((m ^ 4 : ℕ) : ℤ) * G.val.val 0 1 ∧
      S.val.val 1 1 = G.val.val 1 1 ∧
      Consolidation.Positive S.val ∧ (G * S).val ∈ Consolidation.family (m ^ 2) ∧
      phase57C m S (G.val.val 0 1) = phase57C m G c ∧
      phase57C m (G * S) ((G * S).val.val 0 1) = 2 * phase57C m G c ∧
      Consolidation.weight 1 (G * S).val = phase57C m G c / 12 := by
  obtain ⟨S,h00,h01,h10,h11,hS,hC,hF,hphase,hdbl,hw⟩ :=
    paper1_lemma_5_11_58 m hm hcop G ((positive_iff_58 G.val).2 hG) c hc
  refine ⟨S,h00,h01,h10,h11,(positive_iff_58 S.val).1 hS,
    family_of_inFq_58 (m ^ 2) (G * S).val hC hF,hphase,hdbl,?_⟩
  simpa [Consolidation.weight, Consolidation.psi, Consolidation.phi] using hw

end Consolidation58
end FinalProof
