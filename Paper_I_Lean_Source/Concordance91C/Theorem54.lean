/-
  Formalization of Paper I (AI-assisted development).
  Module: Concordance91C.Theorem54             (round 3)

  STATUS: Included in the successful R19 clean-source build.
  Depends on Candidate86 `Citadel86B.Root` (Batch86.paperI_lemma_5_3_shared,
  included in the R19 clean build).

  CONTENT
   * `rRoot N`: the exponent vector r₁ = -1/2, r_N = 1/2, zero elsewhere.
   * `manuscriptRoot_eq_genEta`: manuscriptRoot54C1 N = genEta chosenEtaLog54C1 N (rRoot N)
     on all of ℂ (definitional unfolding plus a two-term divisor sum).
   * `paperI_theorem_5_4_of_necessaryI`: Theorem 5.4, CONDITIONAL on the
     `Theorem19NecessaryI` target (necessity of condition (i) in Theorem 1.9),
     which is the next module. It is an explicit implication, not an axiom.
     Once `Theorem19NecessaryI` compiles, applying this theorem gives Theorem 5.4
     outright, modulo the acceptance of Batch86.paperI_lemma_5_3_shared.

  Theorem 5.4 is derived ONLY via the necessary eta-integrality argument.
  The conclusion of Theorem 5.6 is not used.
-/
import Concordance91C.GenEtaBridge
import Citadel86B.Root
import Dedekind.PaperI_Lemma52CanonicalLog54C1_R1

noncomputable section

open Complex UpperHalfPlane
open scoped Real MatrixGroups Manifold Topology

namespace FinalProof.Concordance91C

open FinalProof.ExactLog

/-- Exponents of the square root `η(Nz)^{1/2} η(z)^{-1/2}`. -/
def rRoot (N : ℕ) : ℕ → ℚ :=
  fun δ => (if δ = N then (1 / 2 : ℚ) else 0) - (if δ = 1 then (1 / 2 : ℚ) else 0)

theorem rRoot_one (N : ℕ) (hN : 1 < N) : rRoot N 1 = -1 / 2 := by
  have h : (1 : ℕ) ≠ N := by omega
  simp only [rRoot, ite_eq_right h]
  norm_num

theorem chosenEtaLog_isEtaLog : IsEtaLog Lemma52Canonical.chosenEtaLog54C1 :=
  ⟨Lemma52Canonical.chosenEtaLog54C1_spec.1, Lemma52Canonical.chosenEtaLog54C1_spec.2⟩

theorem manuscriptRoot_eq_genEta (N : ℕ) (hN : 0 < N) (z : ℂ) :
    Lemma52Canonical.manuscriptRoot54C1 N z =
      genEta Lemma52Canonical.chosenEtaLog54C1 N (rRoot N) z := by
  have hsum : ∑ δ ∈ N.divisors, ((rRoot N δ : ℚ) : ℂ) * Lemma52Canonical.chosenEtaLog54C1 ((δ : ℂ) * z) =
      ∑ δ ∈ N.divisors,
        ((if δ = N then Lemma52Canonical.chosenEtaLog54C1 ((δ : ℂ) * z) / 2 else 0) -
          (if δ = 1 then Lemma52Canonical.chosenEtaLog54C1 ((δ : ℂ) * z) / 2 else 0)) := by
    apply Finset.sum_congr rfl
    intro δ _
    unfold rRoot
    split_ifs <;> push_cast <;> ring
  have hNmem : N ∈ N.divisors := Nat.mem_divisors_self N (by omega)
  have h1mem : 1 ∈ N.divisors := Nat.one_mem_divisors.2 (by omega)
  unfold Lemma52Canonical.manuscriptRoot54C1 Lemma52Character.g54 genEta
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left hNmem, ite_eq_left h1mem]
  congr 1
  push_cast
  ring

/-- **Theorem 5.4 (Paper I V2), conditional on the necessity of condition (i).** -/
theorem paperI_theorem_5_4_of_necessaryI (hI : Theorem19NecessaryI)
    (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6) :
    Lemma53CuspR6.actualFixedChi55R6 m hm hc ≠ 1 := by
  intro hχ
  obtain ⟨_, _, _, hu⟩ := Batch86.paperI_lemma_5_3_shared m hm hc hχ
  have hN : 1 < m ^ 4 := by
    have h := Nat.pow_le_pow_left (show 2 ≤ m by omega) 4
    norm_num at h
    omega
  have hroot : (fun z : UpperHalfPlane => Lemma52Canonical.manuscriptRoot54C1 (m ^ 4) (z : ℂ)) =
      genEtaH Lemma52Canonical.chosenEtaLog54C1 (m ^ 4) (rRoot (m ^ 4)) := by
    funext z
    exact manuscriptRoot_eq_genEta (m ^ 4) (by omega) (z : ℂ)
  rw [hroot] at hu
  have hX0 : IsMeromorphicModularFunctionX0 (m ^ 4)
      (genEtaH Lemma52Canonical.chosenEtaLog54C1 (m ^ 4) (rRoot (m ^ 4))) :=
    X0_of_unit (m ^ 4) _ hu
  have hint := hI (m ^ 4) hN (rRoot (m ^ 4)) Lemma52Canonical.chosenEtaLog54C1
    chosenEtaLog_isEtaLog hX0
  obtain ⟨k, hk⟩ := hint 1 (Nat.one_mem_divisors.2 (by omega))
  rw [rRoot_one (m ^ 4) hN] at hk
  have h2 : (2 * k : ℚ) = -1 := by linarith
  have h2' : 2 * k = -1 := by exact_mod_cast h2
  omega

#print axioms paperI_theorem_5_4_of_necessaryI

end FinalProof.Concordance91C
