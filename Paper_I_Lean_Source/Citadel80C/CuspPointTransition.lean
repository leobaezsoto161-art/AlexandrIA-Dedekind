
import AnalyticDescent

set_option maxHeartbeats 4000000

noncomputable section

open Complex Filter Function Matrix
open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Real Topology Manifold

namespace FinalProof.Test80C

open Lemma52Canonical
open Lemma53CuspR6
open Lemma53CuspR7
open AllCuspsR8 DiscriminantCuspR8 ModularGroup
open Test80A

/-- The primitive translation is identified by the
    actual orbit projection.

    No character or root hypothesis is required. -/
theorem primitive_translation_project
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w)
    (z : UpperHalfPlane) :
    project m (A • (ModularGroup.T ^ (w : ℤ) • z)) =
      project m (A • z) := by

  let γ : actualGamma0_44_R3 m :=
    ⟨A * ModularGroup.T ^ (w : ℤ) * A⁻¹,
      hw.2.1⟩

  have hact :
      actualGamma0Action_44_R3 m γ (A • z) =
        A • (ModularGroup.T ^ (w : ℤ) • z) := by

    change
      (A * ModularGroup.T ^ (w : ℤ) * A⁻¹) •
        (A • z) =
      A • (ModularGroup.T ^ (w : ℤ) • z)

    simp only [mul_smul, inv_smul_smul]

  rw [← hact]

  exact project_action m γ (A • z)

/-- The signed translation induces equality of actual
    points in the open modular quotient.

    Simultaneously verify the q-coordinate rotation
    for every upper-half-plane representative. -/
theorem cusp_transition_project
    (m : ℕ)
    (A B : SL(2,ℤ))
    (γ : actualGamma0_44_R3 m)
    (w : ℕ)
    (n : ℤ)
    (hn :
      ((γ.val * A)⁻¹ * B = ModularGroup.T ^ n) ∨
      ((γ.val * A)⁻¹ * B = -(ModularGroup.T ^ n)))
    (z : UpperHalfPlane) :
    project m (B • z) =
      project m (A • (ModularGroup.T ^ n • z)) ∧
    Periodic.qParam (w : ℝ)
        ((ModularGroup.T ^ n • z : UpperHalfPlane) : ℂ) =
      Periodic.qParam (w : ℝ) (n : ℂ) *
        Periodic.qParam (w : ℝ) (z : ℂ) := by

  have he :
      B = (γ.val * A) * ((γ.val * A)⁻¹ * B) := by
    group

  have hact :
      B • z = γ.val • (A • (ModularGroup.T ^ n • z)) := by

    rw [he, mul_smul, mul_smul]

    rcases hn with h | h

    · rw [h]

    · rw [h, SL_neg_smul]

  constructor

  · rw [hact]

    change
      project m
        (actualGamma0Action_44_R3 m γ
          (A • (ModularGroup.T ^ n • z))) =
      project m (A • (ModularGroup.T ^ n • z))

    exact project_action m γ _

  · rw [ModularGroup.coe_T_zpow_smul_eq]

    simp only [
      Periodic.qParam,
      ← Complex.exp_add
    ]

    congr 1

    ring

/-- Geometric cusp-transition component of Lemma 5.3.

    The same cusp orbit gives the same primitive width
    and a root-of-unity coordinate rotation.

    The theorem provides actual upper-half-plane lifts
    of every nonzero parameter in the unit disc.

    Their projected points coincide, and the actual
    descended root agrees with both meromorphic cusp
    representatives.

    This is not yet a construction of the complete
    compactified complex atlas. -/
theorem paperI_lemma_5_3_cusp_transition
    (m : ℕ)
    (hm : 1 < m)
    (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1)
    (A B : SL(2,ℤ))
    (γ : actualGamma0_44_R3 m)
    (sameCusp :
      mapGL ℚ B • (OnePoint.infty : OnePoint ℚ) =
      mapGL ℚ (γ.val * A) • OnePoint.infty)
    (u v : ℕ)
    (hu : IsCuspWidth m A u)
    (hv : IsCuspWidth m B v) :
    u = v ∧
    MeromorphicAt (rootCusp m A u) 0 ∧
    MeromorphicAt (rootCusp m B v) 0 ∧
    ∃ n : ℤ,
      (Periodic.qParam (u : ℝ) (n : ℂ)) ^ u = 1 ∧
      ‖Periodic.qParam (u : ℝ) (n : ℂ)‖ = 1 ∧
      (∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
        ∃ z z' : UpperHalfPlane,
          Periodic.qParam (v : ℝ) (z : ℂ) = t ∧
          Periodic.qParam (u : ℝ) (z' : ℂ) =
            Periodic.qParam (u : ℝ) (n : ℂ) * t ∧
          project m (B • z) = project m (A • z') ∧
          descendedRoot m hm hc hχ (project m (B • z)) =
            rootCusp m B v t ∧
          descendedRoot m hm hc hχ (project m (A • z')) =
            rootCusp m A u
              (Periodic.qParam (u : ℝ) (n : ℂ) * t)) := by

  obtain ⟨hwidth, n, hn, hpower, _, hroot⟩ :=
    R8Acceptance.compatibility
      m hm hc A B γ sameCusp u v hu hv

  subst v

  refine ⟨rfl,
    (root_at_primitive_width m hm hc hχ A u hu).2.1,
    (root_at_primitive_width m hm hc hχ B u hv).2.1,
    n, hpower, ?_, ?_⟩

  · simp [Periodic.norm_qParam]

  · intro t ht ht0

    have hp : (0 : ℝ) < u := by
      exact_mod_cast hu.1

    let z : UpperHalfPlane :=
      ⟨Periodic.invQParam (u : ℝ) t,
        Periodic.im_invQParam_pos_of_norm_lt_one
          hp ht ht0⟩

    let z' : UpperHalfPlane :=
      ModularGroup.T ^ n • z

    have hz :
        Periodic.qParam (u : ℝ) (z : ℂ) = t :=
      Periodic.qParam_right_inv hp.ne' ht0

    obtain ⟨hpoint, hrot⟩ :=
      cusp_transition_project m A B γ u n hn z

    have hz' :
        Periodic.qParam (u : ℝ) (z' : ℂ) =
          Periodic.qParam (u : ℝ) (n : ℂ) * t := by

      change
        Periodic.qParam (u : ℝ)
          ((ModularGroup.T ^ n • z :
            UpperHalfPlane) : ℂ) = _

      rw [hrot, hz]

    refine ⟨z, z', hz, hz', hpoint, ?_, ?_⟩

    · rw [root_reconstruct]

      have h :=
        actual_root_cusp_reconstruct_55R7
          m hm hc hχ B u hv z

      rw [hz] at h

      exact h.symm

    · rw [root_reconstruct]

      have h :=
        actual_root_cusp_reconstruct_55R7
          m hm hc hχ A u hu z'

      rw [hz'] at h

      exact h.symm

#print axioms primitive_translation_project
#print axioms cusp_transition_project
#print axioms paperI_lemma_5_3_cusp_transition

end FinalProof.Test80C
