import Dedekind.EtaCharacterTopology40

set_option maxHeartbeats 4500000

namespace FinalProof

/-!
TEST 43 — GROUP CHARACTER OF THE ACTUAL ETA QUOTIENT

We work with a group G acting on the complex upper
half-plane by continuous transformations.

The action must preserve the actual analytic
eta quotient of Test 33.

That invariance is the explicit external input
supplied mathematically by Newman's theorem.

No unproved axiom is introduced.

The main result constructs an actual MonoidHom
from the group to the multiplicative complex numbers,
whose image consists of +1 and -1.
-/

/--
The character associated to an invariant group
action on the actual analytic eta quotient.

The action rho is required to obey the group law.
The invariance hypothesis is explicit.
-/
noncomputable def etaCharacter43
    {G : Type*} [Group G]
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ)
    (hg : ContinuousOn g H40)
    (hroot :
      ∀ z ∈ H40,
        g z ^ 2 = actualEtaQuotient33 N z)
    (rho : G → ℂ → ℂ)
    (hOne :
      rho 1 = id)
    (hMul :
      ∀ a b : G,
        rho (a * b) = (rho a) ∘ (rho b))
    (hContinuous :
      ∀ a : G,
        ContinuousOn (rho a) H40)
    (hMaps :
      ∀ a : G,
        Set.MapsTo (rho a) H40 H40)
    (hNewman :
      ∀ a : G,
        ∀ z ∈ H40,
          actualEtaQuotient33 N ((rho a) z) =
          actualEtaQuotient33 N z) :
    G →* ℂ :=

  {
    toFun := fun a =>
      etaSignValue40 g (rho a)

    map_one' := by
      change etaSignValue40 g (rho 1) = 1
      rw [hOne]
      exact eta_sign_value_identity_40
        N hN g hroot

    map_mul' := by
      intro a b
      change
        etaSignValue40 g (rho (a * b)) =
          etaSignValue40 g (rho a) *
          etaSignValue40 g (rho b)
      rw [hMul]
      exact eta_sign_value_comp_40
        N hN g hg hroot
        (rho a) (rho b)
        (hContinuous a)
        (hMaps a)
        (hNewman a)
        (hMaps b)
  }

/--
The genuine group character has image {+1,-1}.
This uses the actual eta quotient and the explicit
Newman invariance input.
-/
theorem eta_character_sign_43
    {G : Type*} [Group G]
    (N : ℕ) (hN : 0 < N)
    (g : ℂ → ℂ)
    (hg : ContinuousOn g H40)
    (hroot :
      ∀ z ∈ H40,
        g z ^ 2 = actualEtaQuotient33 N z)
    (rho : G → ℂ → ℂ)
    (hOne :
      rho 1 = id)
    (hMul :
      ∀ a b : G,
        rho (a * b) = (rho a) ∘ (rho b))
    (hContinuous :
      ∀ a : G,
        ContinuousOn (rho a) H40)
    (hMaps :
      ∀ a : G,
        Set.MapsTo (rho a) H40 H40)
    (hNewman :
      ∀ a : G,
        ∀ z ∈ H40,
          actualEtaQuotient33 N ((rho a) z) =
          actualEtaQuotient33 N z)
    (a : G) :
    etaCharacter43 N hN g hg hroot rho
      hOne hMul hContinuous hMaps hNewman a = 1
    ∨
    etaCharacter43 N hN g hg hroot rho
      hOne hMul hContinuous hMaps hNewman a = -1 := by

  exact eta_sign_value_sign_40
    N hN g hroot
    (rho a)
    (hMaps a)
    (hNewman a)

/--
Existence of a genuine character associated to
the actual analytic eta quotient.

The square root is obtained from Test 40,
not introduced as an assumption.

The action and Newman invariance remain explicit
inputs.
-/
theorem eta_character_exists_43
    {G : Type*} [Group G]
    (N : ℕ) (hN : 0 < N)
    (rho : G → ℂ → ℂ)
    (hOne :
      rho 1 = id)
    (hMul :
      ∀ a b : G,
        rho (a * b) = (rho a) ∘ (rho b))
    (hContinuous :
      ∀ a : G,
        ContinuousOn (rho a) H40)
    (hMaps :
      ∀ a : G,
        Set.MapsTo (rho a) H40 H40)
    (hNewman :
      ∀ a : G,
        ∀ z ∈ H40,
          actualEtaQuotient33 N ((rho a) z) =
          actualEtaQuotient33 N z) :
    ∃ g : ℂ → ℂ,
      ContinuousOn g H40 ∧
      (∀ z ∈ H40,
        g z ^ 2 = actualEtaQuotient33 N z) ∧
      ∃ chi : G →* ℂ,
        (∀ a : G,
          chi a = etaSignValue40 g (rho a)) ∧
        (∀ a : G,
          chi a = 1 ∨ chi a = -1) := by

  obtain ⟨g, hg, hroot⟩ :=
    actual_eta_root_unconditional_40 N hN

  let chi : G →* ℂ :=
    etaCharacter43
      N hN g hg hroot rho
      hOne hMul hContinuous hMaps hNewman

  refine ⟨g, hg, hroot, chi, ?_, ?_⟩

  · intro a
    rfl

  · intro a
    exact eta_character_sign_43
      N hN g hg hroot rho
      hOne hMul hContinuous hMaps hNewman a

end FinalProof

#print axioms FinalProof.eta_character_sign_43
#print axioms FinalProof.eta_character_exists_43
