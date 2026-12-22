
import Newman.PhaseBridge
import Dedekind.PaperI_ExactLogRademacher57B
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open Complex
open scoped Real
open FinalProof
open FinalProof.Citadel75E

namespace FinalProof.Newman76G

set_option maxHeartbeats 4000000

-- ==========================================================
-- I. EXACT COMPLEX EXPONENTIAL MULTIPLIER
--
-- The arithmetic congruence is already kernel certified.
-- No new number-theoretic assumptions are introduced.
-- ==========================================================

theorem dedekind_newman_exponential
    (a b : ℤ) (c d : ℕ)
    (hc : 0 < c)
    (hd : 0 < d)
    (ho : Odd d)
    (hdet : a * (d : ℤ) - b * (c : ℤ) = 1) :
    Complex.exp (
      (π : ℂ) * I *
        (Newman76F.dedekindPhase a c d : ℂ) / 12
    ) =
      (jacobiSym (c : ℤ) d : ℂ) *
        Complex.exp (
          (π : ℂ) * I *
            (Newman76A.uniformPhase
              a b (c : ℤ) (d : ℤ) : ℂ) / 12
        ) := by

  obtain ⟨p, hp, hdiv, hpar⟩ :=
    Newman76F.dedekind_newman_phase
      a b c d hc hd ho hdet

  obtain ⟨k, hk⟩ := hdiv

  let E : ℤ :=
    Newman76A.uniformPhase a b (c : ℤ) (d : ℤ)

  let J : ℕ :=
    signedInversionCount (c : ℤ) d

  have hk' :
      p - E - 12 * (J : ℤ) = 24 * k := hk

  have hint :
      p = E + 12 * (J : ℤ) + 24 * k := by
    omega

  have hpC :
      (Newman76F.dedekindPhase a c d : ℂ) =
        (p : ℂ) := by
    have h := congrArg
      (fun x : ℚ => (x : ℂ)) hp
    simpa using h

  have hintC :
      (p : ℂ) =
        (E : ℂ) + 12 * (J : ℂ) + 24 * (k : ℂ) := by
    exact_mod_cast hint

  have hsplit :
      (π : ℂ) * I *
        (Newman76F.dedekindPhase a c d : ℂ) / 12 =
          (π : ℂ) * I * (E : ℂ) / 12 +
          (J : ℂ) * ((π : ℂ) * I) +
          (k : ℂ) * (2 * (π : ℂ) * I) := by
    rw [hpC, hintC]
    ring

  have hsign :
      (-1 : ℂ) ^ J =
        (jacobiSym (c : ℤ) d : ℂ) := by
    exact_mod_cast hpar

  rw [
    hsplit,
    Complex.exp_add,
    Complex.exp_add,
    Complex.exp_nat_mul,
    Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I,
    hsign
  ]

  change
    Complex.exp ((π : ℂ) * I * (E : ℂ) / 12) *
        (jacobiSym (c : ℤ) d : ℂ) * 1 =
      (jacobiSym (c : ℤ) d : ℂ) *
        Complex.exp ((π : ℂ) * I * (E : ℂ) / 12)

  ring


-- ==========================================================
-- II. EXACT LOGARITHMIC NORMALIZATION
--
-- Historical phiSigned57 uses Log((cz+d)/i)/2
-- rather than Log(cz+d)/2.
--
-- The -3 correction is derived explicitly.
-- ==========================================================

theorem exact_newman_log_normalization
    (ell : ℂ → ℂ)
    (hl : ExactLog.IsEtaLog ell)
    (a b : ℤ) (c d : ℕ)
    (hc : 0 < c)
    (hdet : a * (d : ℤ) - b * (c : ℤ) = 1)
    (z w : ℂ)
    (hz : 0 < z.im)
    (hw : 0 < w.im)
    (hact :
      w * ((c : ℂ) * z + (d : ℂ)) =
        (a : ℂ) * z + (b : ℂ)) :
    ell w =
      ell z +
        Complex.log ((c : ℂ) * z + (d : ℂ)) / 2 +
        (π : ℂ) * I *
          (Newman76F.dedekindPhase a c d : ℂ) / 12 := by

  have hcZ : (0 : ℤ) < (c : ℤ) := by
    exact_mod_cast hc

  have hactZ :
      w * (((c : ℤ) : ℂ) * z + ((d : ℤ) : ℂ)) =
        (a : ℂ) * z + (b : ℂ) := by
    simpa using hact

  have hlog :=
    LogRademacher57B.signed_exact57
      ell hl a b (c : ℤ) (d : ℤ)
      hcZ hdet z w hz hw hactZ

  have hphaseQ :
      LogRademacher57B.phiSigned57
        a b (c : ℤ) (d : ℤ) =
      Newman76F.dedekindPhase a c d + 3 := by
    simp [
      LogRademacher57B.phiSigned57,
      Newman76F.dedekindPhase
    ]

  have hphaseC :
      (LogRademacher57B.phiSigned57
        a b (c : ℤ) (d : ℤ) : ℂ) =
      (Newman76F.dedekindPhase a c d : ℂ) + 3 := by

    have h := congrArg
      (fun x : ℚ => (x : ℂ)) hphaseQ

    push_cast at h
    exact h

  have hupper :
      0 < ((c : ℂ) * z + (d : ℂ)).im :=
    FinalProof.den_im_50 c d hc z hz

  have hbranch :=
    LogRademacher57B.log_upper57
      ((c : ℂ) * z + (d : ℂ)) hupper

  rw [hphaseC] at hlog

  unfold ExactLog.L56 at hlog

  push_cast at hlog

  linear_combination
    hlog - (1 / 2 : ℂ) * hbranch


-- ==========================================================
-- III. ACTUAL MATHLIB DEDEKIND ETA MULTIPLIER
--
-- No assumed logarithm existence.
-- No assumed modular transformation formula.
-- Use the certified fixed holomorphic eta logarithm.
-- ==========================================================

theorem actual_eta_newman_multiplier
    (a b : ℤ) (c d : ℕ)
    (hc : 0 < c)
    (hd : 0 < d)
    (ho : Odd d)
    (hdet : a * (d : ℤ) - b * (c : ℤ) = 1)
    (z w : ℂ)
    (hz : 0 < z.im)
    (hw : 0 < w.im)
    (hact :
      w * ((c : ℂ) * z + (d : ℂ)) =
        (a : ℂ) * z + (b : ℂ)) :
    ModularForm.eta w =
      (jacobiSym (c : ℤ) d : ℂ) *
        Complex.exp (
          (π : ℂ) * I *
            (Newman76A.uniformPhase
              a b (c : ℤ) (d : ℤ) : ℂ) / 12
        ) *
        Complex.exp (
          Complex.log ((c : ℂ) * z + (d : ℂ)) / 2
        ) *
        ModularForm.eta z := by

  let ell :=
    Lemma52Canonical.chosenEtaLog54C1

  have hl : ExactLog.IsEtaLog ell := by
    exact ⟨
      Lemma52Canonical.chosenEtaLog54C1_spec.1,
      Lemma52Canonical.chosenEtaLog54C1_spec.2
    ⟩

  have hzH : z ∈ H40 := hz
  have hwH : w ∈ H40 := hw

  have hlog :=
    exact_newman_log_normalization
      ell hl a b c d hc hdet
      z w hz hw hact

  have hexp :=
    dedekind_newman_exponential
      a b c d hc hd ho hdet

  calc
    ModularForm.eta w =
        Complex.exp (ell w) :=
      (hl.exp_eq w hwH).symm

    _ = Complex.exp (
          ell z +
          Complex.log ((c : ℂ) * z + (d : ℂ)) / 2 +
          (π : ℂ) * I *
            (Newman76F.dedekindPhase a c d : ℂ) / 12
        ) := by rw [hlog]

    _ = Complex.exp (ell z) *
          Complex.exp (
            Complex.log ((c : ℂ) * z + (d : ℂ)) / 2
          ) *
          Complex.exp (
            (π : ℂ) * I *
              (Newman76F.dedekindPhase a c d : ℂ) / 12
          ) := by
      rw [Complex.exp_add, Complex.exp_add]

    _ = _ := by
      rw [hl.exp_eq z hzH, hexp]
      ring

end FinalProof.Newman76G
