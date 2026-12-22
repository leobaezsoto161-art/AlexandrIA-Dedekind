import Citadel86A.Interface
import Citadel83.Lemma53

noncomputable section
open UpperHalfPlane Function
open scoped MatrixGroups Manifold Topology
namespace FinalProof.Batch86
open Lemma52Canonical Lemma53CuspR6 Lemma53CuspR7 FunctionalUnitR9 Test80A

/-- Preserve the original quotient conclusion of Lemma 5.3 and supply the
shared analytic unit predicate for its exact canonical root. -/
theorem paperI_lemma_5_3_shared (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    ∃ F : OpenCurve m → ℂ,
      Test83.IsMeromorphicModularUnit m F ∧
      (∀ z : ℍ, F (project m z) = manuscriptRoot54C1 (m ^ 4) (z : ℂ)) ∧
      IsCongruenceModularUnit (actualGamma0_44_R3 m)
        (fun z : ℍ => manuscriptRoot54C1 (m ^ 4) (z : ℂ)) := by
  obtain ⟨F,hF,hrec⟩ := Test83.paperI_lemma_5_3 m hm hc hχ
  have hu := fixed_root_functional_unit m hm hc hχ
  refine ⟨F,hF,hrec,⟨m^4,pow_pos (by omega) 4,?_⟩,?_,?_,?_,?_⟩
  · intro B hB
    exact (actualGamma0_mem_44_R3 m B).mpr
      (CongruenceSubgroup.Gamma_mem.mp hB).2.2.1
  · intro z
    apply UpperHalfPlane.mdifferentiableAt_iff.mpr
    have hd := (paper1_lemma_5_2_fixed_root_54C1 m hm hc).1
    have hd' := (hd (z : ℂ) z.coe_im_pos).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos)
    apply hd'.congr_of_eventuallyEq
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with x hx
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hx]
  · intro z
    exact hu.2.1 _ z.im_pos
  · intro B hB z
    exact actual_fixed_root_invariant_55R6 m hm hc hχ ⟨B,hB⟩ z
  · intro A
    obtain ⟨⟨w,hw⟩,hall⟩ := hu.2.2.2 A
    refine ⟨w,hw.1,?_,(hall w hw).1⟩
    exact actual_scaled_root_periodic_55R7 m hm hc hχ A w hw.2.1

#print axioms paperI_lemma_5_3_shared
end FinalProof.Batch86
