
import Citadel79.ParabolicWord
import Dedekind.PaperI_Lemma53CuspBridge55_R6

set_option maxHeartbeats 4000000

noncomputable section

open Complex UpperHalfPlane
open scoped Real MatrixGroups

namespace FinalProof.Test79BR1

open Test79A
open LogRademacher57B
open Lemma52Canonical
open Lemma52Character
open Lemma53CuspR6

/-- Integer matrix corresponding to the certified entries. -/
def mat (M : Entries) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(M.a : ℤ), (M.b : ℤ);
     (M.c : ℤ), (M.d : ℤ)]

/-- The actual manuscript generators. -/
def U : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 0, 1]

def L : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; 1, 1]

theorem U_power (n : ℕ) :
    U ^ n = !![1, (n : ℤ); 0, 1] := by
  induction n with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U]
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem L_power (n : ℕ) :
    L ^ n = !![1, 0; (n : ℤ), 1] := by
  induction n with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L]
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, Matrix.mul_apply, Fin.sum_univ_two]

/-- The actual product of powers of U and L. -/
def matrixWord (p q : ℕ) (last : Block) :
    List Block → Matrix (Fin 2) (Fin 2) ℤ
  | [] => U ^ (p * last.x) * L ^ (q * last.y)
  | B :: tail =>
      (U ^ (p * B.x) * L ^ (q * B.y)) *
        matrixWord p q last tail

/-- The Test 79-A recursion is exactly matrix multiplication. -/
theorem word_matrix_exact
    (p q : ℕ) (last : Block) (rest : List Block) :
    mat (word p q last rest) =
      matrixWord p q last rest := by
  induction rest with
  | nil =>
      simp only [word, matrixWord, U_power, L_power]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat, single, Matrix.mul_apply,
          Fin.sum_univ_two]
  | cons B tail ih =>
      simp only [word, matrixWord, U_power, L_power]
      rw [← ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat, prepend, Matrix.mul_apply,
          Fin.sum_univ_two]
        <;> ring

/-- Transport the certified determinant to actual SL(2,Z). -/
def toSL (M : Entries) (hM : PositiveDet M) :
    SL2Z44_R3 :=
  ⟨mat M, by
    have hdet := hM.2.2.2.2
    have hz :
        (M.a : ℤ) * M.d =
          (M.b : ℤ) * M.c + 1 := by
      exact_mod_cast hdet
    simp only [mat, Matrix.det_fin_two]
    change (M.a : ℤ) * M.d -
      (M.b : ℤ) * M.c = 1
    linarith⟩

/-- The actual parabolic-word matrix belongs to Gamma0(m^4). -/
def actualWord
    (m : ℕ) (hm : 1 < m)
    (last : Block) (rest : List Block) :
    actualGamma0_44_R3 m := by
  let N := m ^ 4
  have hN : 0 < N := pow_pos (by omega) 4
  let G := word 1 N last rest
  let K := word N 1 last rest
  have hG : PositiveDet G :=
    (word_positive_phase 1 N
      (by omega) hN last rest).1
  have hs := rescale_word N last rest
  change K.a = G.a ∧
    K.b = N * G.b ∧
    G.c = N * K.c ∧ K.d = G.d at hs
  refine ⟨toSL G hG, ?_⟩
  apply (actualGamma0_mem_44_R3 m _).2
  unfold lowerLeftZero_44_R3
  change ((G.c : ℤ) : ZMod (m ^ 4)) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd
    (G.c : ℤ) (m ^ 4)).2
  refine ⟨(K.c : ℤ), ?_⟩
  exact_mod_cast hs.2.2.1

/-- The actual Gamma0 matrix has the literal word product. -/
theorem actualWord_matrix
    (m : ℕ) (hm : 1 < m)
    (last : Block) (rest : List Block) :
    (actualWord m hm last rest).val.val =
      matrixWord 1 (m ^ 4) last rest := by
  change mat (word 1 (m ^ 4) last rest) =
    matrixWord 1 (m ^ 4) last rest
  exact word_matrix_exact _ _ _ _

/-- Signed Rademacher normalization agrees with Test 79-A. -/
theorem signed_phase_entries (M : Entries) :
    phiSigned57 (M.a : ℤ) (M.b : ℤ)
      (M.c : ℤ) (M.d : ℤ) = phi M := by
  exact phi_signed_nat57 M.a M.b M.c M.d

/-- The actual canonical root is unchanged by every
    positive parabolic word at an admissible level. -/
theorem actual_word_root_invariant
    (m : ℕ) (hm : 1 < m)
    (hc6 : Nat.Coprime m 6)
    (h48 : m ^ 4 % 48 = 1)
    (last : Block) (rest : List Block)
    (z : UpperHalfPlane) :
    manuscriptRoot54C1 (m ^ 4)
      ((actualGamma0Action_44_R3 m
        (actualWord m hm last rest) z :
          UpperHalfPlane) : ℂ) =
    manuscriptRoot54C1 (m ^ 4) (z : ℂ) := by

  refine And.right (And.intro hc6 ?_)
  clear hc6
  let N := m ^ 4
  have hN : 0 < N := pow_pos (by omega) 4
  let G := word 1 N last rest
  let K := word N 1 last rest

  have hG : PositiveDet G :=
    (word_positive_phase 1 N
      (by omega) hN last rest).1

  have hK : PositiveDet K :=
    (word_positive_phase N 1
      hN (by omega) last rest).1

  have hs := rescale_word N last rest

  change K.a = G.a ∧
    K.b = N * G.b ∧
    G.c = N * K.c ∧ K.d = G.d at hs

  rcases hs with ⟨ha, hb, hcc, hd⟩

  obtain ⟨k, hk⟩ :=
    paperI_A1_phase_multiple_48
      N hN h48 last rest

  change phi K - phi G =
    48 * (k : ℚ) at hk

  let gamma := actualWord m hm last rest

  let w : UpperHalfPlane :=
    actualGamma0Action_44_R3 m gamma z

  have hw : 0 < (w : ℂ).im := w.im_pos
  have hz : 0 < (z : ℂ).im := z.im_pos

  have frac :
      (w : ℂ) =
        ((G.a : ℂ) * (z : ℂ) + G.b) /
          ((G.c : ℂ) * (z : ℂ) + G.d) := by
    simpa [w, gamma, actualGamma0Action_44_R3,
      actualWord, toSL, mat, G, N] using
      UpperHalfPlane.coe_specialLinearGroup_apply
        gamma.val z

  have hden :
      (G.c : ℂ) * (z : ℂ) + G.d ≠ 0 :=
    den_ne_50 G.c G.d hG.2.2.1 z hz

  have act :
      (w : ℂ) *
        ((G.c : ℂ) * (z : ℂ) + G.d) =
        (G.a : ℂ) * (z : ℂ) + G.b :=
    (eq_div_iff hden).mp frac

  have hcN : 0 < (N : ℝ) := by
    exact_mod_cast hN

  have hzN :
      0 < ((N : ℂ) * (z : ℂ)).im := by
    simpa [Complex.mul_im] using
      mul_pos hcN hz

  have hwN :
      0 < ((N : ℂ) * (w : ℂ)).im := by
    simpa [Complex.mul_im] using
      mul_pos hcN hw

  have hac : (K.a : ℂ) = G.a := by
    exact_mod_cast ha

  have hbc : (K.b : ℂ) =
      (N : ℂ) * G.b := by
    exact_mod_cast hb

  have hccC : (G.c : ℂ) =
      (N : ℂ) * K.c := by
    exact_mod_cast hcc

  have hdc : (K.d : ℂ) = G.d := by
    exact_mod_cast hd

  have sameDen :
      (K.c : ℂ) * ((N : ℂ) * (z : ℂ)) +
          K.d =
      (G.c : ℂ) * (z : ℂ) + G.d := by
    rw [hccC, hdc]
    ring

  have actK :
      ((N : ℂ) * (w : ℂ)) *
        ((K.c : ℂ) *
          ((N : ℂ) * (z : ℂ)) + K.d) =
        (K.a : ℂ) *
          ((N : ℂ) * (z : ℂ)) + K.b := by
    rw [sameDen, hac, hbc]
    linear_combination (N : ℂ) * act

  have detG :
      (G.a : ℤ) * G.d -
        (G.b : ℤ) * G.c = 1 := by
    have e :
        (G.a : ℤ) * G.d =
          (G.b : ℤ) * G.c + 1 := by
      exact_mod_cast hG.2.2.2.2
    linarith

  have detK :
      (K.a : ℤ) * K.d -
        (K.b : ℤ) * K.c = 1 := by
    have e :
        (K.a : ℤ) * K.d =
          (K.b : ℤ) * K.c + 1 := by
      exact_mod_cast hK.2.2.2.2
    linarith

  let ell := chosenEtaLog54C1

  -- Apply the existing exact logarithmic transformation
  -- to G and its rescaled companion.

  have logG :=
    positive_integer57 ell
      ⟨chosenEtaLog54C1_spec.1,
       chosenEtaLog54C1_spec.2⟩
      (G.a : ℤ) (G.b : ℤ)
      (G.c : ℤ) (G.d : ℤ)
      (by positivity) (by positivity)
      (by exact_mod_cast hG.2.2.1)
      (by positivity)
      detG (z : ℂ) (w : ℂ) hz
      (by simpa using act)

  have logK :=
    positive_integer57 ell
      ⟨chosenEtaLog54C1_spec.1,
       chosenEtaLog54C1_spec.2⟩
      (K.a : ℤ) (K.b : ℤ)
      (K.c : ℤ) (K.d : ℤ)
      (by positivity) (by positivity)
      (by exact_mod_cast hK.2.2.1)
      (by positivity)
      detK
      ((N : ℂ) * (z : ℂ))
      ((N : ℂ) * (w : ℂ))
      hzN
      (by simpa using actK)

  rw [signed_phase_entries G] at logG
  rw [signed_phase_entries K] at logK

  push_cast at logG logK

  rw [sameDen] at logK

  -- The common logarithmic automorphy term cancels.

  have phaseC :
      (phi K : ℂ) - (phi G : ℂ) =
        48 * (k : ℂ) := by
    exact_mod_cast hk

  have exponentDifference :
      (ell ((N : ℂ) * (w : ℂ)) -
        ell (w : ℂ)) / 2 -
      (ell ((N : ℂ) * (z : ℂ)) -
        ell (z : ℂ)) / 2 =
      (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    linear_combination
      logK / 2 - logG / 2 +
        ((π : ℂ) * Complex.I / 24) * phaseC

  change manuscriptRoot54C1 N (w : ℂ) =
    manuscriptRoot54C1 N (z : ℂ)

  unfold manuscriptRoot54C1 g54

  change
    Complex.exp
      ((ell ((N : ℂ) * (w : ℂ)) -
        ell (w : ℂ)) / 2) =
    Complex.exp
      ((ell ((N : ℂ) * (z : ℂ)) -
        ell (z : ℂ)) / 2)

  apply Complex.exp_eq_exp_iff_exists_int.mpr

  refine ⟨(k : ℤ), ?_⟩

  push_cast

  linear_combination exponentDifference

/-- Character identity for the actual character of Lemma 5.2.
    No assumed phase-to-character bridge. -/
theorem actual_word_character
    (m : ℕ) (hm : 1 < m)
    (hc6 : Nat.Coprime m 6)
    (h48 : m ^ 4 % 48 = 1)
    (last : Block) (rest : List Block) :
    actualFixedChi55R6 m hm hc6
      (actualWord m hm last rest) = 1 := by

  let z : UpperHalfPlane :=
    ⟨Complex.I, by simp⟩

  let gamma := actualWord m hm last rest

  have hinv :=
    actual_word_root_invariant
      m hm hc6 h48 last rest z

  have hχ :=
    actualFixedChi_spec_55R6 m hm hc6 gamma z

  change manuscriptRoot54C1 (m ^ 4)
    ((actualGamma0Action_44_R3 m gamma z :
      UpperHalfPlane) : ℂ) =
    manuscriptRoot54C1 (m ^ 4) (z : ℂ) at hinv

  rw [hinv] at hχ

  have hnz :
      manuscriptRoot54C1 (m ^ 4) (z : ℂ) ≠ 0 :=
    (paper1_lemma_5_2_fixed_root_54C1
      m hm hc6).2.1 _ z.im_pos

  have hc :
      (((actualFixedChi55R6
        m hm hc6 gamma : ℤˣ) : ℤ) : ℂ) = 1 := by
    apply mul_right_cancel₀ hnz
    simpa using hχ.symm

  have hi :
      (actualFixedChi55R6 m hm hc6 gamma : ℤˣ).val = 1 := by
    exact_mod_cast hc

  change actualFixedChi55R6 m hm hc6 gamma = 1
  exact Units.ext hi

/-- PAPER I V2 — PROPOSITION A.1.

    Arbitrary nonempty positive parabolic words.
    Exact literal matrix product, exact Rademacher
    phase identity, actual character value +1.

    All three assertions use the same actual word.
-/
theorem paperI_proposition_A_1
    (m : ℕ) (hm : 1 < m)
    (hc6 : Nat.Coprime m 6)
    (h48 : m ^ 4 % 48 = 1)
    (last : Block) (rest : List Block) :
    (actualWord m hm last rest).val.val =
      matrixWord 1 (m ^ 4) last rest ∧
    (let G := word 1 (m ^ 4) last rest
     let K := word (m ^ 4) 1 last rest
     phiSigned57 (K.a : ℤ) (K.b : ℤ)
       (K.c : ℤ) (K.d : ℤ) -
     phiSigned57 (G.a : ℤ) (G.b : ℤ)
       (G.c : ℤ) (G.d : ℤ) =
       (((m ^ 4 : ℕ) : ℚ) - 1) *
         (exponentSum last rest : ℚ)) ∧
    actualFixedChi55R6 m hm hc6
      (actualWord m hm last rest) = 1 := by
  refine ⟨actualWord_matrix m hm last rest, ?_, ?_⟩
  · dsimp only
    rw [signed_phase_entries, signed_phase_entries]
    exact paperI_A1_phase (m ^ 4)
      (pow_pos (by omega) 4) last rest
  · exact actual_word_character
      m hm hc6 h48 last rest

#print axioms word_matrix_exact
#print axioms actualWord_matrix
#print axioms actual_word_root_invariant
#print axioms actual_word_character
#print axioms paperI_proposition_A_1

end FinalProof.Test79BR1
