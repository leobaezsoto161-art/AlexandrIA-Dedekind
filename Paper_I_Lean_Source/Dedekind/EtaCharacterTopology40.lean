import Dedekind.EtaActualRoot39
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Basic

set_option maxHeartbeats 4500000

namespace FinalProof

/-!
TEST 40 — ETA ROOT TOPOLOGY AND TRANSFORMATION SIGN.

1. The upper half-plane is convex and therefore preconnected.
2. It is contractible (existing Mathlib construction) and simply connected.
3. Test 39's actual analytic eta quotient thus has a continuous root
   WITHOUT a simple-connectedness hypothesis.
4. For any continuous transformation preserving H and the actual quotient,
   the pointwise ±1 multiplier is constant across H.
5. Its value at i has an identity and composition law. These do not yet
   assert modular invariance: that hypothesis is retained explicitly.

NOTE: Test 39's H39 is a PRIVATE definition. We instead use a public
H40 definition, definitionally equal to it, without reopening the prior file.

NO analytic modular invariance is assumed as a global axiom.
NO universal existence of a negative multiplier is claimed.
-/

def H40 : Set ℂ := UpperHalfPlane.upperHalfPlaneSet

/-- Convexity gives preconnectedness of the actual upper half-plane. -/
theorem upper_preconnected_40 : IsPreconnected H40 := by
  simpa [H40, UpperHalfPlane.upperHalfPlaneSet] using
    (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected

/-- The upper half-plane is simply connected, unconditionally.
    We transport Mathlib's contractible-space instance across the
    canonical homeomorphism ℍ ≃ₜ {z : ℂ | 0 < z.im}. -/
theorem upper_simply_connected_40 : IsSimplyConnected H40 := by
  have hctr : ContractibleSpace H40 := by
    let e : UpperHalfPlane ≃ₜ H40 :=
      UpperHalfPlane.isEmbedding_coe.toHomeomorph.trans
        (.setCongr UpperHalfPlane.range_coe)
    exact e.contractibleSpace_iff.mp inferInstance
  let : ContractibleSpace H40 := hctr
  change SimplyConnectedSpace H40
  infer_instance

/-- The actual eta quotient has a continuous square root on H.
    The topology hypothesis from Test 39 has been discharged. -/
theorem actual_eta_root_unconditional_40
    (N : ℕ) (hN : 0 < N) :
    ∃ g : ℂ → ℂ, ContinuousOn g H40 ∧
      ∀ z ∈ H40, g z ^ 2 = actualEtaQuotient33 N z := by
  exact actual_eta_root_exists_39 N hN upper_simply_connected_40

/-- The canonical basepoint i belongs to the upper half-plane. -/
def etaBase40 : ℂ := (UpperHalfPlane.I : ℂ)

theorem eta_base_mem_40 : etaBase40 ∈ H40 := by
  exact (UpperHalfPlane.I).coe_im_pos

/-- The actual root multiplier is CONSTANT in z when the underlying
    transformation preserves the upper half-plane and eta quotient.
    All transformation/invariance hypotheses are visible. -/
theorem eta_multiplier_constant_40
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ)
    (hg : ContinuousOn g H40)
    (hroot : ∀ z ∈ H40, g z ^ 2 = actualEtaQuotient33 N z)
    (gamma : ℂ → ℂ)
    (hGamma : ContinuousOn gamma H40)
    (hMaps : Set.MapsTo gamma H40 H40)
    (hInvariant : ∀ z ∈ H40,
      actualEtaQuotient33 N (gamma z) = actualEtaQuotient33 N z)
    (z w : ℂ) (hz : z ∈ H40) (hw : w ∈ H40) :
    etaMultiplier39 g gamma z = etaMultiplier39 g gamma w := by
  have hcont : ContinuousOn
      (fun t : ℂ => etaMultiplier39 g gamma t) H40 :=
    eta_multiplier_continuousOn_39 g hg
      (fun t ht => eta_root_ne_zero_39 N hN g hroot t ht)
      gamma hGamma hMaps
  have hsign : Set.MapsTo
      (fun t : ℂ => etaMultiplier39 g gamma t)
      H40 ({(1 : ℂ), -1} : Set ℂ) := by
    intro t ht
    rcases eta_multiplier_sign_39 N hN g hroot gamma
      hMaps hInvariant t ht with hp | hm
    · simp [hp]
    · simp [hm]
  have hfinite : ({(1 : ℂ), -1} : Set ℂ).Finite :=
    (Set.finite_singleton (-1 : ℂ)).insert 1
  exact upper_preconnected_40.constant_of_mapsTo
    hfinite.isDiscrete hcont hsign hz hw

/-- Fix the sign by evaluation at the imaginary unit. -/
noncomputable def etaSignValue40
    (g : ℂ → ℂ) (gamma : ℂ → ℂ) : ℂ :=
  etaMultiplier39 g gamma etaBase40

/-- The basepoint multiplier is a genuine sign, conditionally on
    modular invariance; no independence assumption is used. -/
theorem eta_sign_value_sign_40
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ)
    (hroot : ∀ z ∈ H40, g z ^ 2 = actualEtaQuotient33 N z)
    (gamma : ℂ → ℂ)
    (hMaps : Set.MapsTo gamma H40 H40)
    (hInvariant : ∀ z ∈ H40,
      actualEtaQuotient33 N (gamma z) = actualEtaQuotient33 N z) :
    etaSignValue40 g gamma = 1 ∨ etaSignValue40 g gamma = -1 := by
  exact eta_multiplier_sign_39 N hN g hroot
    gamma hMaps hInvariant etaBase40 eta_base_mem_40

/-- Evaluation at i determines the multiplier at EVERY z in H. -/
theorem eta_sign_value_independent_40
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ) (hg : ContinuousOn g H40)
    (hroot : ∀ z ∈ H40, g z ^ 2 = actualEtaQuotient33 N z)
    (gamma : ℂ → ℂ)
    (hGamma : ContinuousOn gamma H40)
    (hMaps : Set.MapsTo gamma H40 H40)
    (hInvariant : ∀ z ∈ H40,
      actualEtaQuotient33 N (gamma z) = actualEtaQuotient33 N z)
    (z : ℂ) (hz : z ∈ H40) :
    etaMultiplier39 g gamma z = etaSignValue40 g gamma := by
  exact eta_multiplier_constant_40 N hN g hg hroot
    gamma hGamma hMaps hInvariant z etaBase40 hz eta_base_mem_40

/-- The identity transformation has sign +1. -/
theorem eta_sign_value_identity_40
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ)
    (hroot : ∀ z ∈ H40, g z ^ 2 = actualEtaQuotient33 N z) :
    etaSignValue40 g id = 1 := by
  exact eta_multiplier_identity_39 g etaBase40
    (eta_root_ne_zero_39 N hN g hroot etaBase40 eta_base_mem_40)

/-- Exact composition law for the basepoint signs. It becomes a
    group-character law when gamma/delta come from the modular group.
    The invariance of the ACTUAL quotient by gamma remains a hypothesis. -/
theorem eta_sign_value_comp_40
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ) (hg : ContinuousOn g H40)
    (hroot : ∀ z ∈ H40, g z ^ 2 = actualEtaQuotient33 N z)
    (gamma delta : ℂ → ℂ)
    (hGamma : ContinuousOn gamma H40)
    (hGammaMaps : Set.MapsTo gamma H40 H40)
    (hGammaInvariant : ∀ z ∈ H40,
      actualEtaQuotient33 N (gamma z) = actualEtaQuotient33 N z)
    (hDeltaMaps : Set.MapsTo delta H40 H40) :
    etaSignValue40 g (gamma ∘ delta) =
      etaSignValue40 g gamma * etaSignValue40 g delta := by
  have hbase : g etaBase40 ≠ 0 :=
    eta_root_ne_zero_39 N hN g hroot etaBase40 eta_base_mem_40
  have hdeltaBase : g (delta etaBase40) ≠ 0 :=
    eta_root_ne_zero_39 N hN g hroot
      (delta etaBase40) (hDeltaMaps eta_base_mem_40)
  calc
    etaSignValue40 g (gamma ∘ delta) =
        etaMultiplier39 g gamma (delta etaBase40) *
          etaMultiplier39 g delta etaBase40 := by
      exact eta_multiplier_cocycle_39 g gamma delta
        etaBase40 hbase hdeltaBase
    _ = etaSignValue40 g gamma * etaSignValue40 g delta := by
      rw [eta_sign_value_independent_40 N hN g hg hroot
        gamma hGamma hGammaMaps hGammaInvariant
        (delta etaBase40) (hDeltaMaps eta_base_mem_40)]
      rfl

/-- Formal equivalence between nontriviality and existence of -1,
    within any family of transformations satisfying the invariant sign
    hypothesis. This DOES NOT prove that the family has such an element. -/
theorem eta_nontrivial_iff_negative_40
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ)
    (hroot : ∀ z ∈ H40, g z ^ 2 = actualEtaQuotient33 N z)
    (S : Set (ℂ → ℂ))
    (hMaps : ∀ gamma ∈ S, Set.MapsTo gamma H40 H40)
    (hInvariant : ∀ gamma ∈ S, ∀ z ∈ H40,
      actualEtaQuotient33 N (gamma z) = actualEtaQuotient33 N z) :
    (∃ gamma ∈ S, etaSignValue40 g gamma ≠ 1) ↔
      (∃ gamma ∈ S, etaSignValue40 g gamma = -1) := by
  constructor
  · rintro ⟨gamma, hS, hne⟩
    obtain hp | hm := eta_sign_value_sign_40 N hN g hroot
      gamma (hMaps gamma hS) (hInvariant gamma hS)
    · exact (hne hp).elim
    · exact ⟨gamma, hS, hm⟩
  · rintro ⟨gamma, hS, hm⟩
    refine ⟨gamma, hS, ?_⟩
    rw [hm]
    norm_num

#print axioms FinalProof.upper_preconnected_40
#print axioms FinalProof.upper_simply_connected_40
#print axioms FinalProof.actual_eta_root_unconditional_40
#print axioms FinalProof.eta_base_mem_40
#print axioms FinalProof.eta_multiplier_constant_40
#print axioms FinalProof.eta_sign_value_sign_40
#print axioms FinalProof.eta_sign_value_independent_40
#print axioms FinalProof.eta_sign_value_identity_40
#print axioms FinalProof.eta_sign_value_comp_40
#print axioms FinalProof.eta_nontrivial_iff_negative_40

#check FinalProof.actual_eta_root_unconditional_40
#check FinalProof.eta_sign_value_independent_40
#check FinalProof.eta_sign_value_comp_40
#check FinalProof.eta_nontrivial_iff_negative_40

end FinalProof
