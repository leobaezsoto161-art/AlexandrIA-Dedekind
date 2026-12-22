import Dedekind.EtaGroupCharacter43
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

namespace FinalProof

-- The actual integer special linear group SL(2,Z).

abbrev SL2Z44_R3 :=
  Matrix.SpecialLinearGroup (Fin 2) ℤ

-- Mathlib's actual Gamma_0 subgroup at level m^4.

def actualGamma0_44_R3 (m : ℕ) :
    Subgroup SL2Z44_R3 :=
  CongruenceSubgroup.Gamma0 (m ^ 4)

-- A matrix's lower-left entry is an integer.
-- We explicitly reduce it modulo m^4.
--
-- A.1 is the underlying integer matrix of A.
-- Position (1,0) is the bottom-left entry.

def lowerLeftZero_44_R3
    (m : ℕ)
    (A : SL2Z44_R3) : Prop :=
  ((A.1 1 0 : ℤ) : ZMod (m ^ 4)) = 0

-- Membership in Gamma_0(m^4) is exactly the
-- vanishing of the lower-left entry modulo m^4.

theorem actualGamma0_mem_44_R3
    (m : ℕ)
    (A : SL2Z44_R3) :
    A ∈ actualGamma0_44_R3 m ↔
      lowerLeftZero_44_R3 m A := by
  simpa only [
    actualGamma0_44_R3,
    lowerLeftZero_44_R3
  ] using
    (CongruenceSubgroup.Gamma0_mem
      (N := m ^ 4) (A := A))

-- The identity belongs to Gamma_0(m^4).

theorem actualGamma0_one_mem_44_R3
    (m : ℕ) :
    (1 : SL2Z44_R3) ∈ actualGamma0_44_R3 m := by
  exact (actualGamma0_44_R3 m).one_mem

-- Closure under matrix multiplication.

theorem actualGamma0_mul_mem_44_R3
    (m : ℕ)
    (A B : SL2Z44_R3)
    (hA : A ∈ actualGamma0_44_R3 m)
    (hB : B ∈ actualGamma0_44_R3 m) :
    A * B ∈ actualGamma0_44_R3 m := by
  exact (actualGamma0_44_R3 m).mul_mem hA hB

-- Closure under matrix inversion.

theorem actualGamma0_inv_mem_44_R3
    (m : ℕ)
    (A : SL2Z44_R3)
    (hA : A ∈ actualGamma0_44_R3 m) :
    A⁻¹ ∈ actualGamma0_44_R3 m := by
  exact (actualGamma0_44_R3 m).inv_mem hA

-- Mathlib's actual SL(2,Z) action on
-- UpperHalfPlane is noncomputable.
--
-- The subtype A carries a proof of Gamma_0 membership.
-- A.1 is the underlying SL(2,Z) matrix.

noncomputable def actualGamma0Action_44_R3
    (m : ℕ)
    (A : actualGamma0_44_R3 m)
    (z : UpperHalfPlane) :
    UpperHalfPlane :=
  (A.1 : SL2Z44_R3) • z

-- The identity matrix acts as the identity.

theorem actualGamma0Action_one_44_R3
    (m : ℕ)
    (z : UpperHalfPlane) :
    actualGamma0Action_44_R3 m 1 z = z := by
  simp [actualGamma0Action_44_R3]

-- Matrix multiplication corresponds to
-- successive applications of the action.

theorem actualGamma0Action_mul_44_R3
    (m : ℕ)
    (A B : actualGamma0_44_R3 m)
    (z : UpperHalfPlane) :
    actualGamma0Action_44_R3 m (A * B) z =
      actualGamma0Action_44_R3 m A
        (actualGamma0Action_44_R3 m B z) := by
  simp [actualGamma0Action_44_R3, mul_smul]

-- Show actual theorem statements and their axioms.

#check FinalProof.actualGamma0_44_R3
#check FinalProof.lowerLeftZero_44_R3
#check FinalProof.actualGamma0_mem_44_R3
#check FinalProof.actualGamma0_one_mem_44_R3
#check FinalProof.actualGamma0_mul_mem_44_R3
#check FinalProof.actualGamma0_inv_mem_44_R3
#check FinalProof.actualGamma0Action_44_R3
#check FinalProof.actualGamma0Action_one_44_R3
#check FinalProof.actualGamma0Action_mul_44_R3

#print axioms FinalProof.actualGamma0_mem_44_R3
#print axioms FinalProof.actualGamma0_one_mem_44_R3
#print axioms FinalProof.actualGamma0_mul_mem_44_R3
#print axioms FinalProof.actualGamma0_inv_mem_44_R3
#print axioms FinalProof.actualGamma0Action_one_44_R3
#print axioms FinalProof.actualGamma0Action_mul_44_R3

end FinalProof
