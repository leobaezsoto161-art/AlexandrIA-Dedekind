import Dedekind.PaperI_Lemma52SquareRootCharacter
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
DEDEKINDLAB TEST 54-C1-R1 — Paper I Lemma 5.2: logarithm-choice independence.

The certified Test 54 chose a holomorphic logarithm `ell` existentially.
The manuscript uses a fixed canonical eta logarithm. We prove the root
  exp ((ell(N*z) - ell(z))/2)
is independent of *every* holomorphic eta logarithm on the connected
upper half-plane. We then freeze a representative root whose definition
is independent of that choice, and transport the actual Test 54 character.

NO new assumptions about a canonical log, a character, or eta invariance
appear in the headline theorem. We do not claim a separately specified
q-product normalization for the chosen logarithm: it is unnecessary because
the resulting function is proved independent of the choice.
-/

set_option maxHeartbeats 1800000

open Filter Topology

namespace FinalProof
namespace Lemma52Canonical

open Lemma52Character

/-- Two holomorphic logarithms of the actual eta function differ by a
constant on H40. The derivative is zero because exp of the difference is 1;
connectedness then forces constancy. -/
theorem eta_log_difference_constant_54C1
    (ell₁ ell₂ : ℂ → ℂ)
    (hdiff₁ : DifferentiableOn ℂ ell₁ H40)
    (hdiff₂ : DifferentiableOn ℂ ell₂ H40)
    (hexp₁ : ∀ z ∈ H40, Complex.exp (ell₁ z) = ModularForm.eta z)
    (hexp₂ : ∀ z ∈ H40, Complex.exp (ell₂ z) = ModularForm.eta z) :
    ∀ z ∈ H40, ∀ w ∈ H40,
      ell₁ z - ell₂ z = ell₁ w - ell₂ w := by
  let h : ℂ → ℂ := fun z => ell₁ z - ell₂ z
  have hdiff : DifferentiableOn ℂ h H40 := hdiff₁.sub hdiff₂
  have hexp : ∀ z ∈ H40, Complex.exp (h z) = 1 := by
    intro z hz
    have heta : ModularForm.eta z ≠ 0 := by
      rw [← hexp₁ z hz]
      exact Complex.exp_ne_zero _
    change Complex.exp (ell₁ z - ell₂ z) = 1
    rw [Complex.exp_sub, hexp₁ z hz, hexp₂ z hz]
    exact div_self heta
  have hderiv : ∀ z ∈ H40, deriv h z = 0 := by
    intro z hz
    have hnhds : H40 ∈ 𝓝 z :=
      UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz
    have hAt : DifferentiableAt ℂ h z := hdiff.differentiableAt hnhds
    have hevent :
        (fun w : ℂ => Complex.exp (h w)) =ᶠ[𝓝 z]
          (fun _ : ℂ => (1 : ℂ)) := by
      filter_upwards [hnhds] with w hw
      exact hexp w hw
    have hconst : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 z :=
      hasDerivAt_const z (1 : ℂ)
    have hderivEq : Complex.exp (h z) * deriv h z = 0 :=
      hAt.hasDerivAt.cexp.unique
        (hconst.congr_of_eventuallyEq hevent)
    simpa [hexp z hz] using hderivEq
  intro z hz w hw
  exact UpperHalfPlane.isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    upper_preconnected_40 hdiff hderiv hz hw

/-- The actual root `g54`, not a surrogate, does not depend on the
holomorphic eta logarithm. -/
theorem g54_independent_of_eta_log_54C1
    (N : ℕ) (hN : 0 < N)
    (ell₁ ell₂ : ℂ → ℂ)
    (hdiff₁ : DifferentiableOn ℂ ell₁ H40)
    (hdiff₂ : DifferentiableOn ℂ ell₂ H40)
    (hexp₁ : ∀ z ∈ H40, Complex.exp (ell₁ z) = ModularForm.eta z)
    (hexp₂ : ∀ z ∈ H40, Complex.exp (ell₂ z) = ModularForm.eta z)
    (z : ℂ) (hz : z ∈ H40) :
    g54 N ell₁ z = g54 N ell₂ z := by
  have hNz : (N : ℂ) * z ∈ H40 :=
    eta_positive_scale_upper_33 N z hN hz
  have hconst := eta_log_difference_constant_54C1
    ell₁ ell₂ hdiff₁ hdiff₂ hexp₁ hexp₂
    ((N : ℂ) * z) hNz z hz
  have hargs :
      ell₁ ((N : ℂ) * z) - ell₁ z =
        ell₂ ((N : ℂ) * z) - ell₂ z := by
    linear_combination hconst
  exact congrArg Complex.exp (congrArg (fun a : ℂ => a / 2) hargs)

/-- A fixed eta logarithm, obtained from the already certified existence
result. Independence below proves the resulting g_N does not depend on this
arbitrary but fixed choice. -/
noncomputable def chosenEtaLog54C1 : ℂ → ℂ :=
  Classical.choose eta_log_holomorphic_54

theorem chosenEtaLog54C1_spec :
    DifferentiableOn ℂ chosenEtaLog54C1 H40 ∧
    (∀ z ∈ H40,
      Complex.exp (chosenEtaLog54C1 z) = ModularForm.eta z) := by
  exact Classical.choose_spec eta_log_holomorphic_54

/-- This is a fixed function, independent of the chosen eta logarithm.
It agrees with the manuscript's canonical-log root once that logarithm is
instantiated: any holomorphic eta logarithm produces this same function. -/
noncomputable def manuscriptRoot54C1 (N : ℕ) (z : ℂ) : ℂ :=
  g54 N chosenEtaLog54C1 z

theorem manuscriptRoot_eq_any_log_54C1
    (N : ℕ) (hN : 0 < N)
    (ell : ℂ → ℂ)
    (hdiff : DifferentiableOn ℂ ell H40)
    (hexp : ∀ z ∈ H40, Complex.exp (ell z) = ModularForm.eta z)
    (z : ℂ) (hz : z ∈ H40) :
    manuscriptRoot54C1 N z = g54 N ell z := by
  exact g54_independent_of_eta_log_54C1 N hN
    chosenEtaLog54C1 ell
    chosenEtaLog54C1_spec.1 hdiff
    chosenEtaLog54C1_spec.2 hexp z hz

/-- HEADLINE: Paper I Lemma 5.2 stated for one fixed, log-independent
root function and the actual Γ₀(m⁴) action. No existentially selected
`ell` remains in the theorem's conclusion. This transports the Test 54
kernel-verified character to the manuscript's root. -/
theorem paper1_lemma_5_2_fixed_root_54C1
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6) :
    DifferentiableOn ℂ (manuscriptRoot54C1 (m ^ 4)) H40 ∧
    (∀ z ∈ H40, manuscriptRoot54C1 (m ^ 4) z ≠ 0) ∧
    (∀ z ∈ H40,
      manuscriptRoot54C1 (m ^ 4) z ^ 2 =
        actualEtaQuotient33 (m ^ 4) z) ∧
    ∃ χ : ↥(actualGamma0_44_R3 m) →* ℤˣ,
      ∀ (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),
        manuscriptRoot54C1 (m ^ 4)
            ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ)
          = (((χ γ : ℤˣ) : ℤ) : ℂ) *
              manuscriptRoot54C1 (m ^ 4) (z : ℂ) := by
  obtain ⟨ell, hdiff, hexp, _hrootDiff, _hrootNZ, _hrootSquare, χ, hχ⟩ :=
    paper1_lemma_5_2_54 m hm hcop
  have hN : 0 < m ^ 4 := pow_pos (by omega) 4
  have hEq : ∀ z ∈ H40,
      manuscriptRoot54C1 (m ^ 4) z = g54 (m ^ 4) ell z :=
    fun z hz => manuscriptRoot_eq_any_log_54C1
      (m ^ 4) hN ell hdiff hexp z hz
  refine ⟨?_, ?_, ?_, χ, ?_⟩
  · exact g54_differentiableOn (m ^ 4) hN
      chosenEtaLog54C1 chosenEtaLog54C1_spec.1
  · intro z hz
    exact g54_ne_zero _ _ z
  · exact g54_sq (m ^ 4) hN
      chosenEtaLog54C1 chosenEtaLog54C1_spec.2
  · intro γ z
    rw [hEq _ (actualGamma0Action_44_R3 m γ z).coe_im_pos,
        hEq _ z.coe_im_pos]
    exact hχ γ z

end Lemma52Canonical
end FinalProof
