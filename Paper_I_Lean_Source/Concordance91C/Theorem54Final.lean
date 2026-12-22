/-
  Formalization of Paper I (AI-assisted development).
  Module: Concordance91C.Theorem54Final

  STATUS: Included in the successful R19 clean-source build.
  Target: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
  No sorry / admit / axiom. Expected axioms: propext, Classical.choice, Quot.sound.

  PURPOSE: Theorem 5.4 via the direct bounded-denominator argument:
     Lemma 5.3  ⇒  g_N is a meromorphic modular unit on X₀(N)
               ⇒  the rational expansion has unbounded denominators ⇒ contradiction.
  This direct argument uses bounded denominators (Theorem 1.10):
     invariance ⇒ the character is trivial (derived here, not assumed)
              ⇒ the q-expansion at ∞ is rational with unbounded denominators (61C)
              ⇒ contradiction with Theorem 1.10.
  The CONCLUSION of Theorem 5.6 is not used.
  Ledger note: 5.4 and 5.6 share the bounded-denominator core (cf. Remark 5.7).

  DEPENDENCIES (all must be importable in the Colab root):
    Citadel85G.Assembly                         -- Theorem 1.10, certified R3
    Citadel86B.Root                             -- Batch86.paperI_lemma_5_3_shared (compile first)
    Dedekind.PaperI_ActualFourier61             -- root61, actual_root_analytic_at_infty_61
    Dedekind.PaperI_FourierIdentification61C    -- actual_root_rational_unbounded_61C
    Dedekind.PaperI_Consolidation58Lemma55      -- boundedDen_iff_58
    Dedekind.PaperI_Lemma53ActualCusp55_R7      -- scaledRoot, actual_scaled_root_periodic_55R7
  The last four are the Historical63 modules behind the certified Theorem 5.6.
-/
import Citadel85G.Assembly
import Citadel86B.Root
import Dedekind.PaperI_ActualFourier61
import Dedekind.PaperI_FourierIdentification61C
import Dedekind.EtaGauss26_R1
import Dedekind.PaperI_Lemma53ActualCusp55_R7

set_option maxHeartbeats 4000000

noncomputable section

open UpperHalfPlane Function
open scoped MatrixGroups Manifold Topology

namespace FinalProof.Concordance91C

open FinalProof
open FinalProof.Lemma52Canonical FinalProof.Lemma53CuspR6 FinalProof.Lemma53CuspR7
open FinalProof.Fourier61 FinalProof.Fourier61C FinalProof.FourierIdentification61C

/-- Invariance of the fixed root under the actual Γ₀(m⁴) forces its character to be trivial.
(Proved from the defining transformation law; nothing about the character is assumed.) -/
theorem chi_trivial_of_invariant (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6)
    (hinv : ∀ B : SL(2,ℤ), B ∈ actualGamma0_44_R3 m → ∀ z : UpperHalfPlane,
      manuscriptRoot54C1 (m ^ 4) ((B • z : UpperHalfPlane) : ℂ) =
        manuscriptRoot54C1 (m ^ 4) (z : ℂ)) :
    actualFixedChi55R6 m hm hc = 1 := by
  apply MonoidHom.ext
  intro γ
  let z : UpperHalfPlane := ⟨Complex.I, by simp⟩
  have hspec := actualFixedChi_spec_55R6 m hm hc γ z
  have hinvz : manuscriptRoot54C1 (m ^ 4)
      ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ) =
        manuscriptRoot54C1 (m ^ 4) (z : ℂ) := hinv γ.1 γ.2 z
  have hne : manuscriptRoot54C1 (m ^ 4) (z : ℂ) ≠ 0 :=
    (paper1_lemma_5_2_fixed_root_54C1 m hm hc).2.1 (z : ℂ) z.coe_im_pos
  have h1 : (((actualFixedChi55R6 m hm hc γ : ℤˣ) : ℤ) : ℂ) = 1 := by
    apply mul_right_cancel₀ hne
    calc (((actualFixedChi55R6 m hm hc γ : ℤˣ) : ℤ) : ℂ) * manuscriptRoot54C1 (m ^ 4) (z : ℂ)
        = manuscriptRoot54C1 (m ^ 4)
            ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ) := hspec.symm
      _ = manuscriptRoot54C1 (m ^ 4) (z : ℂ) := hinvz
      _ = 1 * manuscriptRoot54C1 (m ^ 4) (z : ℂ) := (one_mul _).symm
  have h2 : ((actualFixedChi55R6 m hm hc γ : ℤˣ) : ℤ) = 1 := by exact_mod_cast h1
  rw [MonoidHom.one_apply]
  exact Units.ext (h2.trans Units.val_one.symm)

/-- **Theorem 1.9 (i), the instance used by Theorem 5.4.**
The generalized eta product with exponents r₁ = -1/2, r_N = 1/2 (the fixed root g_N,
N = m⁴) is not a congruence modular unit for Γ₀(N). Proof by bounded denominators:
Theorem 1.10 (certified R3) applied at the cusp ∞ with A = 1, M = 1, s = 0. -/
theorem root_not_congruence_unit (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6)
    (hu : Batch86.IsCongruenceModularUnit (actualGamma0_44_R3 m)
      (fun z : UpperHalfPlane => manuscriptRoot54C1 (m ^ 4) (z : ℂ))) : False := by
  obtain ⟨⟨L, hL, hΓ⟩, hf, _, hinv, hmer⟩ := hu
  have : NeZero L := ⟨hL.ne'⟩
  have hχ : actualFixedChi55R6 m hm hc = 1 := chi_trivial_of_invariant m hm hc hinv
  obtain ⟨H, hH, hUnb⟩ := actual_root_rational_unbounded_61C m hm hc hχ
  -- the regularized function at A = 1, M = 1, s = 0 is the root itself
  have e : ((fun z : UpperHalfPlane => Periodic.qParam ((1 : ℕ) : ℝ) (z : ℂ) ^ (0 : ℕ)) *
      fun z : UpperHalfPlane =>
        manuscriptRoot54C1 (m ^ 4) (((1 : SL(2,ℤ)) • z : UpperHalfPlane) : ℂ)) =
      scaledRoot m 1 := by
    funext z
    simp [scaledRoot]
  have e2 : scaledRoot m 1 = root61 m := by
    funext z
    simp [scaledRoot, root61]
  have hT : ModularGroup.T ∈ actualGamma0_44_R3 m := by
    apply (actualGamma0_mem_44_R3 m _).2
    simp [lowerLeftZero_44_R3, ModularGroup.T]
  have hstab : (1 : SL(2,ℤ)) * ModularGroup.T ^ (1 : ℤ) * (1 : SL(2,ℤ))⁻¹ ∈
      actualGamma0_44_R3 m := by
    simpa using hT
  have hper : Periodic (((fun z : UpperHalfPlane =>
        Periodic.qParam ((1 : ℕ) : ℝ) (z : ℂ) ^ (0 : ℕ)) *
      fun z : UpperHalfPlane =>
        manuscriptRoot54C1 (m ^ 4) (((1 : SL(2,ℤ)) • z : UpperHalfPlane) : ℂ)) ∘
        UpperHalfPlane.ofComplex) (((1 : ℕ) : ℝ) : ℂ) := by
    rw [e]
    exact actual_scaled_root_periodic_55R7 m hm hc hχ 1 1 hstab
  have ha : AnalyticAt ℂ (cuspFunction ((1 : ℕ) : ℝ) ((fun z : UpperHalfPlane =>
        Periodic.qParam ((1 : ℕ) : ℝ) (z : ℂ) ^ (0 : ℕ)) *
      fun z : UpperHalfPlane =>
        manuscriptRoot54C1 (m ^ 4) (((1 : SL(2,ℤ)) • z : UpperHalfPlane) : ℂ))) 0 := by
    rw [e, e2, Nat.cast_one]
    exact actual_root_analytic_at_infty_61 m hm hc hχ
  have hq : qExpansion ((1 : ℕ) : ℝ) ((fun z : UpperHalfPlane =>
        Periodic.qParam ((1 : ℕ) : ℝ) (z : ℂ) ^ (0 : ℕ)) *
      fun z : UpperHalfPlane =>
        manuscriptRoot54C1 (m ^ 4) (((1 : SL(2,ℤ)) • z : UpperHalfPlane) : ℂ)) =
      PowerSeries.map (Rat.castHom ℂ) H := by
    rw [e, e2, Nat.cast_one]
    exact hH.symm
  obtain ⟨D, hD, hInt⟩ := Batch85G.paperI_theorem_1_10_analytic
    (actualGamma0_44_R3 m) L 1 hΓ
    (fun z : UpperHalfPlane => manuscriptRoot54C1 (m ^ 4) (z : ℂ))
    hf hinv hmer 1 0 H hper ha hq
  classical
  apply hUnb
  choose a ha' using hInt
  refine ⟨D, Nat.pos_of_ne_zero hD, PowerSeries.mk a, ?_⟩
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk a)) = _
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_natCast_mul]
  exact (ha' n).symm

/-- **Theorem 5.4 (Paper I V2).** For every odd m > 1 with gcd(m,6) = 1, the character
χ_{m⁴} is nontrivial. Route: Lemma 5.3 (through the shared unit bridge) and the
instance of Theorem 1.9 (i) above. -/
theorem paperI_theorem_5_4 (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6) :
    actualFixedChi55R6 m hm hc ≠ 1 := by
  intro hχ
  obtain ⟨_, _, _, hu⟩ := Batch86.paperI_lemma_5_3_shared m hm hc hχ
  exact root_not_congruence_unit m hm hc hu

#print axioms chi_trivial_of_invariant
#print axioms root_not_congruence_unit
#print axioms paperI_theorem_5_4

end FinalProof.Concordance91C
