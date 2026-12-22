import Dedekind.PaperI_Lemma53InvariancePower55
import Mathlib.Tactic

/-!
DEDekindLab / Paper I Lemma 5.3 / Test 55 / Verdugo orbit core.

Exact, general group-theoretic part of the cusp-orbit compatibility:
  * stabilizers of equivalent cusp scalings are conjugate;
  * the primitive positive width is uniquely determined by the stabilizer ideal;
  * the sign in ±T^n commutes with T^k when the sign is central;
  * the actual Test 54 square root obeys the orbit equation on the upper half-plane.

The analytic punctured-disc extension and the cusp-coordinate rotation are NOT
assumed or claimed in this module.
-/

namespace FinalProof
namespace Lemma53OrbitCore

/-- Exact conjugacy of stabilizers under a transporter. -/
theorem transporter_conjugates_stabilizer
    {G : Type*} [Group G]
    (A B γ P Q : G)
    (hAB : γ * B = A * P) (hcomm : Commute P Q) :
    B * Q * B⁻¹ = γ⁻¹ * (A * Q * A⁻¹) * γ := by
  have hB : B = γ⁻¹ * A * P := by
    calc
      B = γ⁻¹ * (γ * B) := by group
      _ = γ⁻¹ * (A * P) := by rw [hAB]
      _ = γ⁻¹ * A * P := by group
  have hp : P * Q * P⁻¹ = Q := by
    calc
      P * Q * P⁻¹ = Q * P * P⁻¹ := by rw [hcomm.eq]
      _ = Q := by group
  rw [hB]
  calc
    (γ⁻¹ * A * P) * Q * (γ⁻¹ * A * P)⁻¹ =
      γ⁻¹ * (A * (P * Q * P⁻¹) * A⁻¹) * γ := by group
    _ = γ⁻¹ * (A * Q * A⁻¹) * γ := by rw [hp]

/-- The same result for membership in an actual subgroup. -/
theorem transporter_stabilizer_mem_iff
    {G : Type*} [Group G]
    (Γ : Subgroup G) (A B γ P Q : G)
    (hγ : γ ∈ Γ) (hAB : γ * B = A * P)
    (hcomm : Commute P Q) :
    (B * Q * B⁻¹ ∈ Γ ↔ A * Q * A⁻¹ ∈ Γ) := by
  rw [transporter_conjugates_stabilizer A B γ P Q hAB hcomm]
  constructor
  · intro h
    have hx : γ * (γ⁻¹ * (A * Q * A⁻¹) * γ) * γ⁻¹ ∈ Γ :=
      Γ.mul_mem (Γ.mul_mem hγ h) (Γ.inv_mem hγ)
    simpa [mul_assoc] using hx
  · intro h
    exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) h) hγ

/-- All central signs (including -I) commute with every translation power.
    This lemma deliberately does not identify -I with +I as a matrix. -/
theorem signed_translations_commute
    {G : Type*} [Group G] (σ T : G)
    (hcentral : ∀ x : G, σ * x = x * σ) (n k : ℤ) :
    Commute (σ * T ^ n) (T ^ k) := by
  have hpowcomm : T ^ n * T ^ k = T ^ k * T ^ n := by
    calc
      T ^ n * T ^ k = T ^ (n + k) := (zpow_add T n k).symm
      _ = T ^ (k + n) := by rw [add_comm]
      _ = T ^ k * T ^ n := zpow_add T k n
  change (σ * T ^ n) * T ^ k = T ^ k * (σ * T ^ n)
  calc
    (σ * T ^ n) * T ^ k = σ * (T ^ n * T ^ k) := by group
    _ = σ * (T ^ k * T ^ n) := by rw [hpowcomm]
    _ = (σ * T ^ k) * T ^ n := by group
    _ = (T ^ k * σ) * T ^ n := by rw [hcentral (T ^ k)]
    _ = T ^ k * (σ * T ^ n) := by group

/-- Uniqueness of the primitive positive width from the ideal of admissible
    translations.  This eliminates any need for an independent width formula
    inside the orbit-compatibility argument. -/
theorem primitive_widths_equal
    (wA wB : ℕ)
    (h : ∀ k : ℤ, ((wA : ℤ) ∣ k ↔ (wB : ℤ) ∣ k)) :
    wA = wB := by
  have habZ : (wA : ℤ) ∣ (wB : ℤ) :=
    (h (wB : ℤ)).2 (dvd_refl _)
  have hbaZ : (wB : ℤ) ∣ (wA : ℤ) :=
    (h (wA : ℤ)).1 (dvd_refl _)
  have hab : wA ∣ wB := by exact_mod_cast habZ
  have hba : wB ∣ wA := by exact_mod_cast hbaZ
  exact Nat.dvd_antisymm hab hba

/-- Use the actual Gamma_0(m^4) subgroup, not a surrogate matrix subgroup. -/
theorem actual_cusp_stabilizer_membership_equiv
    (m : ℕ) (A B γ P Q : SL2Z44_R3)
    (hγ : γ ∈ actualGamma0_44_R3 m)
    (hAB : γ * B = A * P)
    (hcomm : Commute P Q) :
    (B * Q * B⁻¹ ∈ actualGamma0_44_R3 m ↔
     A * Q * A⁻¹ ∈ actualGamma0_44_R3 m) := by
  exact transporter_stabilizer_mem_iff
    (actualGamma0_44_R3 m) A B γ P Q hγ hAB hcomm

/-- Actual g54 identity between equivalent scaling matrices, proved
    only from the genuine Test 54 transformation character.  This does not
    posit a cusp compactification or a meromorphic cusp function. -/
theorem actual_root_orbit_equation
    (m : ℕ) (ell : ℂ → ℂ)
    (χ : ↥(actualGamma0_44_R3 m) →* ℤˣ)
    (htransform :
      ∀ (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),
        Lemma52Character.g54 (m ^ 4) ell
          ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ) =
          (((χ γ : ℤˣ) : ℤ) : ℂ) *
            Lemma52Character.g54 (m ^ 4) ell (z : ℂ))
    (htriv : χ = 1)
    (A B γ P : SL2Z44_R3)
    (hγ : γ ∈ actualGamma0_44_R3 m)
    (hAB : γ * B = A * P)
    (z : UpperHalfPlane) :
    Lemma52Character.g54 (m ^ 4) ell ((B • z : UpperHalfPlane) : ℂ) =
      Lemma52Character.g54 (m ^ 4) ell
        ((A • (P • z) : UpperHalfPlane) : ℂ) := by
  have hact : γ • (B • z) = A • (P • z) := by
    calc
      γ • (B • z) = (γ * B) • z := by rw [mul_smul]
      _ = (A * P) • z := by rw [hAB]
      _ = A • (P • z) := by rw [mul_smul]
  have hInv := Lemma53Verdugo.trivial_character_invariant_55
    m ell χ htransform htriv
  calc
    Lemma52Character.g54 (m ^ 4) ell ((B • z : UpperHalfPlane) : ℂ) =
      Lemma52Character.g54 (m ^ 4) ell ((γ • (B • z) : UpperHalfPlane) : ℂ) := by
        simpa [actualGamma0Action_44_R3] using
          (hInv ⟨γ, hγ⟩ (B • z)).symm
    _ = Lemma52Character.g54 (m ^ 4) ell
          ((A • (P • z) : UpperHalfPlane) : ℂ) := by rw [hact]

/-- A full punctured-disc equality follows from upper-half-plane equality,
    factorizations, and surjectivity of the cusp parameter. The hypotheses
    are exactly the analytic obligations still needing discharge. -/
theorem full_punctured_disc_equality
    {H D : Type*} (q : H → D) (hq : Function.Surjective q)
    (gA gB : H → ℂ) (PhiA PhiB : D → ℂ)
    (shift : H → H) (rotate : D → D)
    (hA : ∀ z, gA z = PhiA (q z))
    (hB : ∀ z, gB z = PhiB (q z))
    (horbit : ∀ z, gB z = gA (shift z))
    (hcoord : ∀ z, q (shift z) = rotate (q z)) :
    ∀ t : D, PhiB t = PhiA (rotate t) := by
  intro t
  obtain ⟨z, rfl⟩ := hq t
  calc
    PhiB (q z) = gB z := (hB z).symm
    _ = gA (shift z) := horbit z
    _ = PhiA (q (shift z)) := hA (shift z)
    _ = PhiA (rotate (q z)) := by rw [hcoord]

end Lemma53OrbitCore
end FinalProof
