import Dedekind.ConsolidationMatrices
import Dedekind.ConsolidationTheorem12

open Complex
open scoped Real MatrixGroups

namespace FinalProof.NumeratorTransfer
open Consolidation LogRademacher57B

/-- The exact correction when all three lower-left entries are positive.
The other entries may have either sign. -/
theorem signed_cocycle (A B : SL) (ha : 0 < A 1 0) (hb : 0 < B 1 0)
    (hab : 0 < (A*B) 1 0) : phi (A*B) = phi A + phi B - 3 := by
  let z : UpperHalfPlane := ⟨I,by simp⟩
  let j (M : SL) (w : UpperHalfPlane) : ℂ := (M 1 0:ℂ)*(w:ℂ)+(M 1 1:ℂ)
  have pos (M : SL) (w : UpperHalfPlane) (hm : 0 < M 1 0) : 0 < (j M w).im := by
    simpa [j,Complex.mul_im] using
      (mul_pos (show (0:ℝ)<(M 1 0:ℝ) by exact_mod_cast hm) w.im_pos)
  have jB0 : j B z ≠ 0 := by
    intro e
    have h := pos B z hb
    rw [e] at h
    simp at h
  have act : ((B • z : UpperHalfPlane):ℂ)*j B z = (B 0 0:ℂ)*(z:ℂ)+(B 0 1:ℂ) := by
    apply (eq_div_iff jB0).mp
    exact UpperHalfPlane.coe_specialLinearGroup_apply B z
  have mult : j A (B • z)*j B z = j (A*B) z := by
    change ((A 1 0:ℂ)*_+(A 1 1:ℂ)) * j B z = _
    rw [add_mul,mul_assoc,act]
    simp only [j,entry_mul,Int.cast_add,Int.cast_mul]
    ring
  have steps (M : SL) (w : UpperHalfPlane) (hm : 0 < M 1 0) :
      Lemma52Canonical.chosenEtaLog54C1 ((M • w : UpperHalfPlane):ℂ)
        - Lemma52Canonical.chosenEtaLog54C1 (w:ℂ) =
        Complex.log (j M w)/2 - (π:ℂ)*I/4 + (π:ℂ)*I*(phi M:ℂ)/12 := by
    have h := fixed_log_theorem_1_12 M hm w
    change _ = Complex.log (j M w / I)/2 + (π:ℂ)*I*(phi M:ℂ)/12 at h
    linear_combination h - (log_upper57 _ (pos M w hm))/2
  have logs := log_mul_half57 (j A (B • z)) (j B z) (pos A _ ha) (pos B _ hb)
    (by rw [mult]; exact pos _ _ hab)
  rw [mult] at logs
  have both := steps (A*B) z hab
  rw [mul_smul] at both
  have eq : (π:ℂ)*I*((phi (A*B):ℂ) - ((phi A:ℂ)+(phi B:ℂ)-3))=0 := by
    linear_combination 12*(steps A (B • z) ha + steps B z hb - both + logs)
  have nz : (π:ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have h := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)
  exact_mod_cast h

end FinalProof.NumeratorTransfer
