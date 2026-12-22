import Dedekind.ScaledAdjointFamily38_R1
import Dedekind.EtaEulerAnalytic34_R1
import Mathlib.Analysis.Complex.BranchLogRoot

set_option maxHeartbeats 3500000

namespace FinalProof

/-!
Test 39 — Actual analytic eta square root.

The eta quotient is the genuine Mathlib
ModularForm.eta quotient from Test 33.

Continuous logarithm existence uses a Mathlib
covering-space theorem. Simple connectedness of
the upper half-plane is an EXPLICIT hypothesis.

The multiplier is a pointwise function of a
transformation and z.

We prove pointwise sign and cocycle identities,
but DO NOT yet claim independence from z,
a group character, nontriviality, or coverage.
-/

private def H39 : Set ℂ :=
  UpperHalfPlane.upperHalfPlaneSet


/-- Differentiability of the actual eta quotient. -/
theorem actual_eta_quotient_differentiableOn_39
    (N : ℕ) (hN : 0 < N) :
    DifferentiableOn ℂ
      (actualEtaQuotient33 N) H39 := by

  intro z hz

  have hscale :
      DifferentiableAt ℂ
        (fun w : ℂ => (N : ℂ) * w) z := by
    fun_prop

  have hn : DifferentiableAt ℂ
      (fun w : ℂ =>
        ModularForm.eta ((N : ℂ) * w)) z :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      (eta_positive_scale_upper_33 N z hN hz)).comp
        z hscale

  have hd : DifferentiableAt ℂ
      ModularForm.eta z :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      hz

  change DifferentiableWithinAt ℂ
    (fun w : ℂ =>
      ModularForm.eta ((N : ℂ) * w) /
      ModularForm.eta w) H39 z

  exact
    (hn.div hd
      (ModularForm.eta_ne_zero hz)).differentiableWithinAt


/-- Continuity of the actual eta quotient. -/
theorem actual_eta_quotient_continuousOn_39
    (N : ℕ) (hN : 0 < N) :
    ContinuousOn
      (actualEtaQuotient33 N) H39 := by

  exact
    (actual_eta_quotient_differentiableOn_39
      N hN).continuousOn


/-- The actual eta quotient does not vanish on H. -/
theorem actual_eta_quotient_avoids_zero_39
    (N : ℕ) (hN : 0 < N) :
    0 ∉ (actualEtaQuotient33 N) '' H39 := by

  rintro ⟨z, hz, hzero⟩

  exact
    (actual_eta_quotient_ne_zero_33
      N z hN hz) hzero


/-- A continuous logarithm of the actual eta quotient.

Simple connectedness is an explicit hypothesis,
not an additional axiom.
-/
theorem actual_eta_log_exists_39
    (N : ℕ) (hN : 0 < N)
    (hSimple : IsSimplyConnected H39) :
    ∃ ell : ℂ → ℂ,
      ContinuousOn ell H39 ∧
      Set.EqOn
        (Complex.exp ∘ ell)
        (actualEtaQuotient33 N)
        H39 := by

  exact
    Complex.exists_continuousOn_eqOn_exp_comp
      hSimple
      UpperHalfPlane.isOpen_upperHalfPlaneSet
      (actual_eta_quotient_continuousOn_39 N hN)
      (actual_eta_quotient_avoids_zero_39 N hN)


/-- Continuous square root of the actual eta quotient. -/
theorem actual_eta_root_exists_39
    (N : ℕ) (hN : 0 < N)
    (hSimple : IsSimplyConnected H39) :
    ∃ g : ℂ → ℂ,
      ContinuousOn g H39 ∧
      ∀ z ∈ H39,
        g z ^ 2 = actualEtaQuotient33 N z := by

  obtain ⟨ell, hcont, hexp⟩ :=
    actual_eta_log_exists_39 N hN hSimple

  refine
    ⟨fun z : ℂ =>
      Complex.exp (ell z / 2), ?_, ?_⟩

  · have hdiv :
        ContinuousOn
          (fun z : ℂ => ell z / (2 : ℂ))
          H39 :=
      hcont.div_const (2 : ℂ)

    exact hdiv.cexp

  · intro z hz

    calc
      (Complex.exp (ell z / 2)) ^ 2 =
          Complex.exp (ell z) := by
        rw [pow_two, ← Complex.exp_add]
        congr 1
        ring

      _ = actualEtaQuotient33 N z :=
        hexp hz


/-- Any square root of the nonvanishing quotient is nonzero. -/
theorem eta_root_ne_zero_39
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ)
    (hroot : ∀ z ∈ H39,
      g z ^ 2 = actualEtaQuotient33 N z)
    (z : ℂ) (hz : z ∈ H39) :
    g z ≠ 0 := by

  intro hg

  have hval :
      actualEtaQuotient33 N z = 0 := by

    calc
      actualEtaQuotient33 N z =
          g z ^ 2 :=
        (hroot z hz).symm

      _ = 0 := by
        simp [hg]

  exact
    (actual_eta_quotient_ne_zero_33
      N z hN hz) hval


/-- Pointwise multiplier of an actual chosen root. -/
noncomputable def etaMultiplier39
    (g : ℂ → ℂ)
    (gamma : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  g (gamma z) / g z


/-- Nonvanishing of the eta-root multiplier. -/
theorem eta_multiplier_nonzero_39
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ)
    (hroot : ∀ z ∈ H39,
      g z ^ 2 = actualEtaQuotient33 N z)
    (gamma : ℂ → ℂ)
    (hMaps : Set.MapsTo gamma H39 H39)
    (z : ℂ) (hz : z ∈ H39) :
    etaMultiplier39 g gamma z ≠ 0 := by

  unfold etaMultiplier39

  exact div_ne_zero
    (eta_root_ne_zero_39
      N hN g hroot (gamma z) (hMaps hz))
    (eta_root_ne_zero_39
      N hN g hroot z hz)


/-- With modular invariance assumed, multiplier squared is one. -/
theorem eta_multiplier_square_one_39
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ)
    (hroot : ∀ z ∈ H39,
      g z ^ 2 = actualEtaQuotient33 N z)
    (gamma : ℂ → ℂ)
    (hMaps : Set.MapsTo gamma H39 H39)
    (hInvariant : ∀ z ∈ H39,
      actualEtaQuotient33 N (gamma z) =
        actualEtaQuotient33 N z)
    (z : ℂ) (hz : z ∈ H39) :
    etaMultiplier39 g gamma z ^ 2 = 1 := by

  unfold etaMultiplier39

  calc
    (g (gamma z) / g z) ^ 2 =
        g (gamma z) ^ 2 / g z ^ 2 := by
      simp only [div_pow]

    _ =
        actualEtaQuotient33 N (gamma z) /
          actualEtaQuotient33 N z := by

      rw [
        hroot (gamma z) (hMaps hz),
        hroot z hz
      ]

    _ = 1 := by
      rw [hInvariant z hz]

      exact div_self
        (actual_eta_quotient_ne_zero_33
          N z hN hz)


/-- The multiplier is ±1 pointwise. -/
theorem eta_multiplier_sign_39
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ)
    (hroot : ∀ z ∈ H39,
      g z ^ 2 = actualEtaQuotient33 N z)
    (gamma : ℂ → ℂ)
    (hMaps : Set.MapsTo gamma H39 H39)
    (hInvariant : ∀ z ∈ H39,
      actualEtaQuotient33 N (gamma z) =
        actualEtaQuotient33 N z)
    (z : ℂ) (hz : z ∈ H39) :
    etaMultiplier39 g gamma z = 1 ∨
    etaMultiplier39 g gamma z = -1 := by

  have hsq :=
    eta_multiplier_square_one_39
      N hN g hroot gamma
      hMaps hInvariant z hz

  have hfactor :
      (etaMultiplier39 g gamma z - 1) *
        (etaMultiplier39 g gamma z + 1) = 0 := by

    calc
      _ = etaMultiplier39 g gamma z ^ 2 - 1 := by
        ring

      _ = 0 := by
        rw [hsq]
        ring

  rcases mul_eq_zero.mp hfactor with
    hleft | hright

  · left
    exact sub_eq_zero.mp hleft

  · right
    linear_combination hright


/-- Identity transformation has multiplier one. -/
theorem eta_multiplier_identity_39
    (g : ℂ → ℂ)
    (z : ℂ)
    (hgz : g z ≠ 0) :
    etaMultiplier39 g id z = 1 := by

  simp [etaMultiplier39, hgz]


/-- Pointwise cocycle identity for composition. -/
theorem eta_multiplier_cocycle_39
    (g : ℂ → ℂ)
    (gamma delta : ℂ → ℂ)
    (z : ℂ)
    (hgz : g z ≠ 0)
    (hgdelta : g (delta z) ≠ 0) :
    etaMultiplier39 g (gamma ∘ delta) z =
      etaMultiplier39 g gamma (delta z) *
        etaMultiplier39 g delta z := by

  dsimp [etaMultiplier39, Function.comp_def]

  field_simp [hgz, hgdelta]


/-- Continuity of the pointwise multiplier. -/
theorem eta_multiplier_continuousOn_39
    (g : ℂ → ℂ)
    (hg : ContinuousOn g H39)
    (hgz : ∀ z ∈ H39, g z ≠ 0)
    (gamma : ℂ → ℂ)
    (hGamma : ContinuousOn gamma H39)
    (hMaps : Set.MapsTo gamma H39 H39) :
    ContinuousOn
      (fun z : ℂ => etaMultiplier39 g gamma z)
      H39 := by

  have hnum :
      ContinuousOn (g ∘ gamma) H39 :=
    hg.comp hGamma hMaps

  have hresult :
      ContinuousOn
        (fun z : ℂ =>
          (g ∘ gamma) z / g z)
        H39 :=
    hnum.div hg hgz

  simpa [
    etaMultiplier39,
    Function.comp_def
  ] using hresult


#print axioms FinalProof.actual_eta_quotient_differentiableOn_39
#print axioms FinalProof.actual_eta_quotient_continuousOn_39
#print axioms FinalProof.actual_eta_quotient_avoids_zero_39
#print axioms FinalProof.actual_eta_log_exists_39
#print axioms FinalProof.actual_eta_root_exists_39
#print axioms FinalProof.eta_root_ne_zero_39
#print axioms FinalProof.eta_multiplier_nonzero_39
#print axioms FinalProof.eta_multiplier_square_one_39
#print axioms FinalProof.eta_multiplier_sign_39
#print axioms FinalProof.eta_multiplier_identity_39
#print axioms FinalProof.eta_multiplier_cocycle_39
#print axioms FinalProof.eta_multiplier_continuousOn_39

#check FinalProof.actual_eta_root_exists_39
#check FinalProof.eta_multiplier_sign_39
#check FinalProof.eta_multiplier_cocycle_39

end FinalProof
