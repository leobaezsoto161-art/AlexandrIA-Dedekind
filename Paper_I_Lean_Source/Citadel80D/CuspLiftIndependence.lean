
import Citadel80C.CuspPointTransition

set_option maxHeartbeats 4000000

noncomputable section

open Complex Filter Function Matrix
open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Real Topology Manifold

namespace FinalProof.Test80D

open Lemma52Canonical
open Lemma53CuspR6
open Lemma53CuspR7
open AllCuspsR8 DiscriminantCuspR8 ModularGroup
open Test80A Test80C

/-- Every integer multiple of the primitive translation
    identifies the same actual modular quotient point. -/
theorem project_translation_multiple
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w)
    (k : ℤ)
    (z : UpperHalfPlane) :
    project m
      (A • (ModularGroup.T ^ ((w : ℤ) * k) • z)) =
      project m (A • z) := by

  let γ : actualGamma0_44_R3 m :=
    ⟨A * ModularGroup.T ^ (w : ℤ) * A⁻¹,
      hw.2.1⟩

  let δ : actualGamma0_44_R3 m := γ ^ k

  have hconj :
      (γ.val ^ k) =
        A * (ModularGroup.T ^ (w : ℤ)) ^ k * A⁻¹ := by

    change
      (A * ModularGroup.T ^ (w : ℤ) * A⁻¹) ^ k =
        A * (ModularGroup.T ^ (w : ℤ)) ^ k * A⁻¹

    rw [conj_zpow]

  have hact :
      actualGamma0Action_44_R3 m δ (A • z) =
        A • (ModularGroup.T ^ ((w : ℤ) * k) • z) := by

    change (γ.val ^ k) • (A • z) =
      A • (ModularGroup.T ^ ((w : ℤ) * k) • z)

    rw [hconj, _root_.zpow_mul]

    simp only [mul_smul, inv_smul_smul]

  rw [← hact]

  exact project_action m δ (A • z)

/-- Equality of exponential coordinates implies equality
    of actual quotient points, for arbitrary lifts. -/
theorem qParam_equal_project
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w)
    (z₁ z₂ : UpperHalfPlane)
    (heq :
      Periodic.qParam (w : ℝ) (z₁ : ℂ) =
        Periodic.qParam (w : ℝ) (z₂ : ℂ)) :
    project m (A • z₁) =
      project m (A • z₂) := by

  have hp : (0 : ℝ) < w := by
    exact_mod_cast hw.1

  have hwc : (w : ℂ) ≠ 0 := by
    exact_mod_cast hp.ne'

  have hperiod :
      ∃ k : ℤ,
        (2 * (Real.pi : ℂ) * Complex.I *
          (z₁ : ℂ) / (w : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I *
          (z₂ : ℂ) / (w : ℂ)) +
          (k : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I) := by

    apply Complex.exp_eq_exp_iff_exists_int.mp

    simpa [Periodic.qParam, mul_comm, mul_left_comm,
      mul_assoc, div_eq_mul_inv] using heq

  obtain ⟨k, hk⟩ := hperiod

  have hfactor :
      (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    Complex.two_pi_I_ne_zero

  have hz :
      (z₁ : ℂ) =
        (z₂ : ℂ) + (w : ℂ) * (k : ℂ) := by

    field_simp [hwc] at hk
    exact hk

  have hpoint :
      z₁ = ModularGroup.T ^ ((w : ℤ) * k) • z₂ := by

    apply UpperHalfPlane.ext

    rw [ModularGroup.coe_T_zpow_smul_eq]

    push_cast

    exact hz

  rw [hpoint]

  exact project_translation_multiple m A w hw k z₂

/-- The actual punctured unit disc. -/
def PuncturedDisc :=
  {t : ℂ // ‖t‖ < 1 ∧ t ≠ 0}

/-- A chosen lift of a punctured-disc parameter.
    The theorem below establishes independence of
    this choice at the quotient-point level. -/
def cuspLift
    (w : ℕ)
    (hw : 0 < w)
    (t : PuncturedDisc) : UpperHalfPlane :=
  ⟨Periodic.invQParam (w : ℝ) t.val,
    Periodic.im_invQParam_pos_of_norm_lt_one
      (by exact_mod_cast hw)
      t.property.1 t.property.2⟩

/-- Actual quotient-valued cusp parameterization. -/
def cuspPoint
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w)
    (t : PuncturedDisc) : OpenCurve m :=
  project m (A • cuspLift w hw.1 t)

/-- Every logarithmic lift of the same parameter
    reconstructs the identical quotient point. -/
theorem cuspPoint_reconstruct
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w)
    (t : PuncturedDisc)
    (z : UpperHalfPlane)
    (hz :
      Periodic.qParam (w : ℝ) (z : ℂ) = t.val) :
    cuspPoint m A w hw t =
      project m (A • z) := by

  have hp : (0 : ℝ) < w := by
    exact_mod_cast hw.1

  have hlift :
      Periodic.qParam (w : ℝ)
        (cuspLift w hw.1 t : ℂ) = t.val := by

    exact Periodic.qParam_right_inv
      hp.ne' t.property.2

  unfold cuspPoint

  exact qParam_equal_project m A w hw
    (cuspLift w hw.1 t) z
    (hlift.trans hz.symm)

/-- The punctured-disc map is uniquely determined by
    all its lifts. Its pullback of the descended root
    is the actual meromorphic cusp representative.

    No complex atlas or compactification is assumed. -/
theorem paperI_lemma_5_3_lift_independence
    (m : ℕ)
    (hm : 1 < m)
    (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w) :
    (∃! F : PuncturedDisc → OpenCurve m,
      ∀ (t : PuncturedDisc)
        (z : UpperHalfPlane),
        Periodic.qParam (w : ℝ) (z : ℂ) = t.val →
        F t = project m (A • z)) ∧
    MeromorphicAt (rootCusp m A w) 0 ∧
    (∀ t : PuncturedDisc,
      descendedRoot m hm hc hχ
        (cuspPoint m A w hw t) =
          rootCusp m A w t.val) := by

  have hp : (0 : ℝ) < w := by
    exact_mod_cast hw.1

  have hlift (t : PuncturedDisc) :
      Periodic.qParam (w : ℝ)
        (cuspLift w hw.1 t : ℂ) = t.val := by

    exact Periodic.qParam_right_inv
      hp.ne' t.property.2

  refine ⟨?_, ?_, ?_⟩

  · refine ⟨cuspPoint m A w hw, ?_, ?_⟩

    · intro t z hz

      exact cuspPoint_reconstruct m A w hw t z hz

    · intro F hF

      funext t

      exact hF t (cuspLift w hw.1 t) (hlift t)

  · exact
      (root_at_primitive_width m hm hc hχ
        A w hw).2.1

  · intro t

    change
      descendedRoot m hm hc hχ
        (project m (A • cuspLift w hw.1 t)) =
          rootCusp m A w t.val

    rw [root_reconstruct]

    have h :=
      actual_root_cusp_reconstruct_55R7
        m hm hc hχ A w hw
        (cuspLift w hw.1 t)

    rw [hlift t] at h

    exact h.symm

#print axioms project_translation_multiple
#print axioms qParam_equal_project
#print axioms cuspPoint_reconstruct
#print axioms paperI_lemma_5_3_lift_independence

end FinalProof.Test80D
