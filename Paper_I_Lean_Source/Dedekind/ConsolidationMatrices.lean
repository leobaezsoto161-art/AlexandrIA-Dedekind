import Dedekind.PaperI_ExactLogRademacher57B
import Dedekind.UniversalPositiveCocycle

open scoped MatrixGroups

namespace FinalProof.Consolidation

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

def Positive (A : SL) : Prop := ∀ i j, 0 < A i j

/-- Equation (1.9), used on its manuscript domain c > 0. -/
def phi (A : SL) : ℚ :=
  LogRademacher57B.phiSigned57 (A 0 0) (A 0 1) (A 1 0) (A 1 1)

def psi (A : SL) : ℚ := phi A - 3

/-- Equation (2.2). The type of A supplies its determinant-one condition. -/
def family (q : ℕ) : Set SL :=
  {A | Positive A ∧ A 1 0 = (q : ℤ)^2 * A 0 1}

/-- Equation (2.3), with the subscript supplied explicitly. -/
def weight (d : ℕ) (A : SL) : ℚ := -(d : ℚ) * psi A / 12

theorem entry_mul (A B : SL) (i j : Fin 2) :
    (A*B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change (A.val * B.val) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem positive_mul {A B : SL} (hA : Positive A) (hB : Positive B) :
    Positive (A*B) := by
  intro i j
  rw [entry_mul]
  exact add_pos (mul_pos (hA i 0) (hB 0 j)) (mul_pos (hA i 1) (hB 1 j))

theorem det_entries (A : SL) : A 0 0 * A 1 1 = A 0 1 * A 1 0 + 1 := by
  have h : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  omega

end FinalProof.Consolidation
