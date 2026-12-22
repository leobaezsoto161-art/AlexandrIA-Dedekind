import Dedekind.PaperI_Consolidation58Lemma511
import Dedekind.PaperI_Consolidation58Lemma512

set_option maxHeartbeats 4000000
open scoped Real MatrixGroups
namespace FinalProof.Consolidation58
open FinalProof.Lemma52Character FinalProof.Lemma52Canonical
open FinalProof.Lemma53CuspR6 FinalProof.Lemma59Exact57C
open FinalProof.LogRademacher57B FinalProof.ExactLog

/-- Conditional witness only: nontriviality is still an explicit hypothesis. -/
theorem conditional_square_witness_58
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (hnt : actualFixedChi55R6 m hm hcop ≠ 1) :
    ∃ C : Consolidation.SL, C ∈ Consolidation.family (m ^ 2) ∧
      ∃ w : ℤ, Consolidation.weight 1 C = (w : ℚ) ∧ w ≡ 2 [ZMOD 4] := by
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have hodd : m % 2 = 1 := by omega
  have hthree : m % 3 ≠ 0 := by omega
  have h48 := eta_fourth_power_mod48_33 m hodd hthree
  obtain ⟨G, hG, hneg⟩ := paper1_lemma_5_12_shared_58 m hm hcop h48 hnt
  obtain ⟨c, k, hc, hC, hphase, hsign⟩ :=
    paper1_lemma_5_9_all_positive m hm hcop G (hG 1 0)
  have hs := (hsign UpperHalfPlane.I).2.2
  have hs' : (-1 : ℂ) = (-1 : ℂ) ^ k := by
    simpa [hneg] using hs
  have hk : k % 2 = 1 := by
    by_contra h
    have he : k = 2 * (k / 2) := by omega
    have hh : (-1 : ℂ) = (-1 : ℂ) ^ (2 * (k / 2)) := by
      calc
        (-1 : ℂ) = (-1 : ℂ) ^ k := hs'
        _ = (-1 : ℂ) ^ (2 * (k / 2)) := congrArg (fun x : ℤ => (-1 : ℂ) ^ x) he
    rw [zpow_mul] at hh
    norm_num at hh
  obtain ⟨S, h00, h01, h10, h11, hS, hF, hsym, hdbl, hw⟩ :=
    paper1_lemma_5_11_shared_58 m hm hcop G hG c hC
  refine ⟨(G * S).val, hF, 2 * k, ?_, ?_⟩
  · rw [hw, hphase]
    push_cast
    ring
  · change (2 * k) % 4 = 2 % 4
    omega

end FinalProof.Consolidation58
