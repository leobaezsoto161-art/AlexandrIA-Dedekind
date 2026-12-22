import Dedekind.PaperI_Lemma52CanonicalLog54C1_R1
import Dedekind.PaperI_Lemma53OrbitCore55
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic

/-!
Paper I V2, November 23, 2026, Lemma 5.3: Test 55-R6.

Target A: the ACTUAL fixed g_N of certified 54-C1-R1, including the
ACTUAL character on Gamma_0(m^4), is invariant if this character is
trivial. It is then periodic at ANY scaling matrix A whenever a
conjugate of T^k is in the ACTUAL congruence subgroup.

Target B: the local square-root pole bound and Riemann removal theorem:
if F=G^2 on the punctured cusp disc, and a Laurent-compensated F is
bounded, then the same compensation of G extends holomorphically.
This is the essential analytic step of the printed V2 lemma.

NOT FORMALIZED in this module: the explicit eta-product cusp bound for
ALL scaling matrices, the actual q-coordinate chart and its holomorphy,
or gluing meromorphic cusp germs on the actual compactified X_0(N).
There is NO declaration claiming that full Lemma 5.3 is proved.
-/

set_option maxHeartbeats 1600000

open Filter Topology

namespace FinalProof
namespace Lemma53CuspR6

/-- The actual fixed-root character already proved to exist in Test 54-C1-R1.
No new character hypothesis is introduced. -/
noncomputable def actualFixedChi55R6
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6) :
    ↥(actualGamma0_44_R3 m) →* ℤˣ :=
  Classical.choose
    ((Lemma52Canonical.paper1_lemma_5_2_fixed_root_54C1 m hm hcop).2.2.2)

/-- The chosen genuine character acts on the fixed root. -/
theorem actualFixedChi_spec_55R6
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane) :
    Lemma52Canonical.manuscriptRoot54C1 (m ^ 4)
        ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ) =
      (((actualFixedChi55R6 m hm hcop γ : ℤˣ) : ℤ) : ℂ) *
        Lemma52Canonical.manuscriptRoot54C1 (m ^ 4) (z : ℂ) := by
  exact Classical.choose_spec
    ((Lemma52Canonical.paper1_lemma_5_2_fixed_root_54C1 m hm hcop).2.2.2)
    γ z

/-- Conditional on triviality of the ACTUAL chosen character, the
certified fixed root is invariant under the ACTUAL Gamma_0 action. -/
theorem actual_fixed_root_invariant_55R6
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (htriv : actualFixedChi55R6 m hm hcop = 1)
    (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane) :
    Lemma52Canonical.manuscriptRoot54C1 (m ^ 4)
        ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ) =
      Lemma52Canonical.manuscriptRoot54C1 (m ^ 4) (z : ℂ) := by
  have hχ : actualFixedChi55R6 m hm hcop γ = 1 := by
    simp [htriv]
  simpa [hχ] using actualFixedChi_spec_55R6 m hm hcop γ z

/-- If A*T^k*A⁻¹ is an ACTUAL Gamma_0 element, the ACTUAL fixed root
is periodic along the corresponding cusp stabilizer.
This is an actual upper-half-plane equality, not an assumed orbit law. -/
theorem actual_fixed_root_periodic_at_scaling_55R6
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (htriv : actualFixedChi55R6 m hm hcop = 1)
    (A T : SL2Z44_R3) (k : ℤ)
    (hconj : A * T ^ k * A⁻¹ ∈ actualGamma0_44_R3 m)
    (z : UpperHalfPlane) :
    Lemma52Canonical.manuscriptRoot54C1 (m ^ 4)
        ((A • (T ^ k • z) : UpperHalfPlane) : ℂ) =
      Lemma52Canonical.manuscriptRoot54C1 (m ^ 4)
        ((A • z : UpperHalfPlane) : ℂ) := by
  have hmat : (A * T ^ k * A⁻¹) * A = A * T ^ k := by group
  have hact : A • (T ^ k • z) = (A * T ^ k * A⁻¹) • (A • z) := by
    calc
      A • (T ^ k • z) = (A * T ^ k) • z := (mul_smul A (T ^ k) z).symm
      _ = ((A * T ^ k * A⁻¹) * A) • z := by rw [hmat]
      _ = (A * T ^ k * A⁻¹) • (A • z) := mul_smul _ _ _
  rw [hact]
  simpa [actualGamma0Action_44_R3] using
    (actual_fixed_root_invariant_55R6
      m hm hcop htriv ⟨A * T ^ k * A⁻¹, hconj⟩ (A • z))

/-- The ACTUAL fixed root squares to the ACTUAL eta quotient at EVERY
scaled upper-half-plane point. This square relation is not an assumption. -/
theorem actual_fixed_root_square_at_scaling_55R6
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (A : SL2Z44_R3) (z : UpperHalfPlane) :
    Lemma52Canonical.manuscriptRoot54C1 (m ^ 4)
        ((A • z : UpperHalfPlane) : ℂ) ^ 2 =
      actualEtaQuotient33 (m ^ 4) ((A • z : UpperHalfPlane) : ℂ) := by
  exact (Lemma52Canonical.paper1_lemma_5_2_fixed_root_54C1
    m hm hcop).2.2.1 _ (A • z).coe_im_pos

/-- The actual analytic removable-singularity mechanism at a cusp.
`G` is a local q-coordinate representative of g_N, and `F` one of f_N.
The two LOCAL analytic inputs (holomorphy and boundedness) are explicit;
they are NOT proved here for every cusp and are NOT smuggled into the
headline manuscript lemma. -/
theorem compensated_root_extends_holomorphically_55R6
    (G F : ℂ → ℂ) (U : Set ℂ) (r : ℕ)
    (hU : U ∈ 𝓝 (0 : ℂ))
    (hhol : DifferentiableOn ℂ
      (fun t : ℂ => t ^ r * G t) (U \ {0}))
    (hsquare : ∀ t ∈ U \ {0}, G t ^ 2 = F t)
    (hFbound : BddAbove
      ((fun t : ℂ => ‖t ^ (2 * r) * F t‖) '' (U \ {0}))) :
    DifferentiableOn ℂ
      (Function.update (fun t : ℂ => t ^ r * G t) 0
        ((nhdsWithin (0 : ℂ) ({0}ᶜ)).limUnder
          (fun t : ℂ => t ^ r * G t))) U := by
  have hboundSquare :
      BddAbove ((fun t : ℂ => ‖(t ^ r * G t) ^ 2‖) '' (U \ {0})) := by
    obtain ⟨C, hC⟩ := hFbound
    refine ⟨C, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    have hmul : (t ^ r * G t) ^ 2 = t ^ (2 * r) * F t := by
      calc
        (t ^ r * G t) ^ 2 = (t ^ r) ^ 2 * (G t) ^ 2 := mul_pow _ _ _
        _ = t ^ (r * 2) * F t := by rw [← pow_mul, hsquare t ht]
        _ = t ^ (2 * r) * F t := by rw [Nat.mul_comm r 2]
    change ‖(t ^ r * G t) ^ 2‖ ≤ C
    rw [hmul]
    exact hC (Set.mem_image_of_mem _ ht)
  have hboundRoot :
      BddAbove ((norm ∘ (fun t : ℂ => t ^ r * G t)) '' (U \ {0})) := by
    obtain ⟨C, hC⟩ := hboundSquare
    refine ⟨max 1 C, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    change ‖t ^ r * G t‖ ≤ max 1 C
    have hsq : ‖t ^ r * G t‖ ^ 2 ≤ C := by
      have h := hC (Set.mem_image_of_mem _ ht)
      simpa only [norm_pow] using h
    by_cases hle : ‖t ^ r * G t‖ ≤ 1
    · exact hle.trans (le_max_left _ _)
    · have hgt : 1 < ‖t ^ r * G t‖ := lt_of_not_ge hle
      have hnorm : ‖t ^ r * G t‖ ≤ C := by nlinarith
      exact hnorm.trans (le_max_right _ _)
  exact Complex.differentiableOn_update_limUnder_of_bddAbove
    hU hhol hboundRoot

end Lemma53CuspR6
end FinalProof
