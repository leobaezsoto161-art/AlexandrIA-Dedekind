import Dedekind.PaperI_Lemma59ExactMultiplier57C
import Dedekind.ConsolidationMatrices

/-! This module was included in the successful R19 clean-source build. -/
set_option maxHeartbeats 4000000
noncomputable section
open scoped Real MatrixGroups
namespace FinalProof
namespace Consolidation58
open Lemma52Character Lemma52Canonical Lemma53CuspR6 Lemma59Exact57C LogRademacher57B ExactLog
/-- `G` has four strictly positive entries. -/

abbrev StrictlyPositive58 (M : SL2Z44_R3) : Prop :=

  0 < M.1 0 0 ∧ 0 < M.1 0 1 ∧ 0 < M.1 1 0 ∧ 0 < M.1 1 1

/-- Membership in `F_q` of manuscript (2.2): `M = [[D,u],[q²u,t]]`,

`D,u,t > 0`, `Dt − q²u² = 1`, written entrywise (`D = M₀₀, u = M₀₁, t = M₁₁`). -/

abbrev InFq58 (q : ℕ) (M : SL2Z44_R3) : Prop :=

  0 < M.1 0 0 ∧ 0 < M.1 0 1 ∧ 0 < M.1 1 1 ∧

  M.1 1 0 = ((q : ℤ) ^ 2) * M.1 0 1 ∧

  M.1 0 0 * M.1 1 1 - ((q : ℤ) ^ 2) * (M.1 0 1) ^ 2 = 1

theorem prod_entries_58 (m : ℕ) (G S : ↥(actualGamma0_44_R3 m)) (i j : Fin 2) :

    (G * S).val.val i j

      = G.val.val i 0 * S.val.val 0 j + G.val.val i 1 * S.val.val 1 j := by

  have h : ((G * S).val.val : Matrix (Fin 2) (Fin 2) ℤ)

      = G.val.val * S.val.val := rfl

  rw [h, Matrix.mul_apply, Fin.sum_univ_two]


/-- Compatibility with Astra's already certified actual-matrix family definitions. -/
theorem positive_iff_58 (M : SL2Z44_R3) :
    StrictlyPositive58 M ↔ Consolidation.Positive M := by
  constructor
  · rintro ⟨h00,h01,h10,h11⟩ i j
    fin_cases i <;> fin_cases j <;> assumption
  · intro h
    exact ⟨h 0 0,h 0 1,h 1 0,h 1 1⟩

theorem family_of_inFq_58 (q : ℕ) (M : SL2Z44_R3)
    (hp : StrictlyPositive58 M) (hf : InFq58 q M) :
    M ∈ Consolidation.family q := by
  exact ⟨(positive_iff_58 M).1 hp,hf.2.2.2.1⟩

end Consolidation58
end FinalProof
