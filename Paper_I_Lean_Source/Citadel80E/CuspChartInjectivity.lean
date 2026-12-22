
import Citadel80D.CuspLiftIndependence

set_option maxHeartbeats 6000000

noncomputable section

open Complex Filter Function Matrix
open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Real Topology Manifold

namespace FinalProof.Test80E

open Lemma52Canonical
open Lemma53CuspR6 Lemma53CuspR7
open AllCuspsR8 DiscriminantCuspR8 ModularGroup
open Test80A Test80C Test80D

/-- Equality in the actual quotient recovers a
    single element of the actual congruence subgroup.

    The equivalence closure creates no additional
    identifications beyond the group orbits. -/
theorem project_eq_actual_orbit
    (m : ℕ)
    (z₁ z₂ : UpperHalfPlane)
    (h : project m z₁ = project m z₂) :
    ∃ γ : actualGamma0_44_R3 m,
      actualGamma0Action_44_R3 m γ z₁ = z₂ := by

  have he :
      Relation.EqvGen (orbitRel m) z₁ z₂ :=
    Quotient.exact h

  clear h

  induction he with

  | rel x y hxy =>
      exact hxy

  | refl x =>
      exact ⟨1, actualGamma0Action_one_44_R3 m x⟩

  | symm x y hxy ih =>
      obtain ⟨γ, hγ⟩ := ih

      refine ⟨γ⁻¹, ?_⟩

      rw [← hγ, ← actualGamma0Action_mul_44_R3]

      simp [actualGamma0Action_one_44_R3]

  | trans x y z hxy hyz ihxy ihyz =>
      obtain ⟨γ, hγ⟩ := ihxy
      obtain ⟨δ, hδ⟩ := ihyz

      refine ⟨δ * γ, ?_⟩

      rw [actualGamma0Action_mul_44_R3, hγ, hδ]

/-- Two points of imaginary part greater than one
    cannot be related by an integral SL2 matrix
    having nonzero lower-left entry. -/
theorem high_imaginary_forces_c_zero
    (G : SL(2,ℤ))
    (z : UpperHalfPlane)
    (hz : 1 < z.im)
    (hGz : 1 < (G • z).im) :
    G 1 0 = 0 := by

  by_contra hc

  let g : GL (Fin 2) ℝ :=
    Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map
        (Int.castRingHom ℝ) G)

  let D : ℝ :=
    Complex.normSq
      (UpperHalfPlane.denom g (z : ℂ))

  have hbound :
      ((G 1 0 : ℤ) : ℝ)^2 * z.im^2 ≤ D := by

    have h :=
      UpperHalfPlane.c_mul_im_sq_le_normSq_denom
        g z

    change
      (((G 1 0 : ℤ) : ℝ) * z.im)^2 ≤ D at h

    calc
      _ = (((G 1 0 : ℤ) : ℝ) * z.im)^2 := by
        ring
      _ ≤ D := h

  have hcint :
      1 ≤ (G 1 0)^2 := by
    by_cases hp : 0 < G 1 0
    · have hc1 : 1 ≤ G 1 0 := by omega
      have hh :
          0 ≤ (G 1 0 - 1) *
            (G 1 0 + 1) :=
        mul_nonneg (by omega) (by omega)
      nlinarith only [hh]
    · have hc1 : G 1 0 ≤ -1 := by omega
      have hh :
          0 ≤ (-(G 1 0) - 1) *
            (-(G 1 0) + 1) :=
        mul_nonneg (by omega) (by omega)
      nlinarith only [hh]

  have hcreal :
      (1 : ℝ) ≤ ((G 1 0 : ℤ) : ℝ)^2 := by
    exact_mod_cast hcint

  have hDz : z.im^2 ≤ D := by

    calc
      z.im^2 = 1 * z.im^2 := by ring
      _ ≤ ((G 1 0 : ℤ) : ℝ)^2 * z.im^2 :=
        mul_le_mul_of_nonneg_right
          hcreal (sq_nonneg _)
      _ ≤ D := hbound

  have hDpos : 0 < D := by
    nlinarith [z.im_pos]

  have him :
      (G • z).im = z.im / D := by
    exact ModularGroup.im_smul_eq_div_normSq G z

  rw [him] at hGz

  have hsmall : D < z.im := by

    have h := (lt_div_iff₀ hDpos).mp hGz

    simpa using h

  nlinarith

/-- The primitive positive width divides every
    integral translation exponent in the conjugated
    stabilizer. This follows by Euclidean division
    and the actual minimality condition. -/
theorem primitive_width_divides_period
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w)
    (n : ℤ)
    (hn :
      A * ModularGroup.T ^ n * A⁻¹ ∈
        actualGamma0_44_R3 m) :
    (w : ℤ) ∣ n := by

  let q : ℤ := n / (w : ℤ)
  let r : ℤ := n % (w : ℤ)

  have hwpos : (0 : ℤ) < w := by
    exact_mod_cast hw.1

  have hr0 : 0 ≤ r :=
    Int.emod_nonneg n hwpos.ne'

  have hrw : r < (w : ℤ) :=
    Int.emod_lt_of_pos n hwpos

  have hdiv : r + (w : ℤ) * q = n := by

    dsimp [r, q]

    exact Int.emod_add_mul_ediv n (w : ℤ)

  let H := actualGamma0_44_R3 m

  have hpow :
      (A * ModularGroup.T ^ (w : ℤ) * A⁻¹)^q
        ∈ H :=
    H.zpow_mem hw.2.1 q

  have hmult :
      A * ModularGroup.T ^ ((w : ℤ) * q) * A⁻¹
        ∈ H := by

    rw [_root_.zpow_mul]

    rw [← conj_zpow]

    exact hpow

  have hrem :
      A * ModularGroup.T ^ r * A⁻¹ ∈ H := by

    have heq :
        A * ModularGroup.T ^ r * A⁻¹ =
          (A * ModularGroup.T ^ n * A⁻¹) *
          (A * ModularGroup.T ^
            ((w : ℤ) * q) * A⁻¹)⁻¹ := by

      have hr :
          r = n - (w : ℤ) * q := by
        linarith

      rw [hr, _root_.zpow_sub]

      group

    rw [heq]

    exact H.mul_mem hn (H.inv_mem hmult)

  have hrzero : r = 0 := by

    by_contra hne

    have hrpos : 0 < r := by omega

    let k : ℕ := r.toNat

    have hkcast : (k : ℤ) = r := by
      exact Int.toNat_of_nonneg hr0

    have hkpos : 0 < k := by omega

    have hkmem :
        A * ModularGroup.T ^ (k : ℤ) * A⁻¹
          ∈ actualGamma0_44_R3 m := by

      rw [hkcast]

      exact hrem

    have hminimal := hw.2.2 k hkpos hkmem

    omega

  refine ⟨q, ?_⟩

  rw [hrzero, zero_add] at hdiv

  exact hdiv.symm

/-- The actual geometric cusp correspondence.

    On Im(z)>1, equality of quotient points
    is equivalent to equality of primitive
    exponential coordinates.

    No character hypothesis is required.

    This proves set-theoretic local injectivity,
    not yet the homeomorphism or complex atlas. -/
theorem high_cusp_project_eq_iff
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w)
    (z₁ z₂ : UpperHalfPlane)
    (h₁ : 1 < z₁.im)
    (h₂ : 1 < z₂.im) :
    project m (A • z₁) = project m (A • z₂) ↔
      Periodic.qParam (w : ℝ) (z₁ : ℂ) =
        Periodic.qParam (w : ℝ) (z₂ : ℂ) := by

  constructor

  · intro h

    obtain ⟨γ, hγ⟩ :=
      project_eq_actual_orbit m
        (A • z₁) (A • z₂) h

    let G : SL(2,ℤ) :=
      A⁻¹ * γ.val * A

    have hG : G • z₁ = z₂ := by

      change γ.val • (A • z₁) = A • z₂ at hγ

      change (A⁻¹ * γ.val * A) • z₁ = z₂

      simp only [mul_smul]

      rw [hγ, inv_smul_smul]

    have hc : G 1 0 = 0 :=
      high_imaginary_forces_c_zero G z₁ h₁
        (by rw [hG]; exact h₂)

    have hdet := G.det_coe

    have hd :
        G 0 0 * G 1 1 = 1 := by

      rw [Matrix.det_fin_two, hc, mul_zero,
        sub_zero] at hdet

      exact hdet

    have hsigned :
        ∃ n : ℤ,
          G = ModularGroup.T ^ n ∨
          G = -(ModularGroup.T ^ n) := by

      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd
        with (⟨ha, hb⟩ | ⟨ha, hb⟩)

      · refine ⟨G 0 1, Or.inl ?_⟩

        ext i j

        fin_cases i <;> fin_cases j <;>
          simp [ha, hb, hc, ModularGroup.coe_T_zpow,
            show (1 : Fin (0+2)) = (1 : Fin 2)
              from rfl]

      · refine ⟨-(G 0 1), Or.inr ?_⟩

        ext i j

        fin_cases i <;> fin_cases j <;>
          simp [ha, hb, hc, ModularGroup.coe_T_zpow,
            show (1 : Fin (0+2)) = (1 : Fin 2)
              from rfl]

    obtain ⟨n, hn⟩ := hsigned

    have hconj :
        A * G * A⁻¹ = γ.val := by

      dsimp [G]

      group

    have hmem :
        A * ModularGroup.T ^ n * A⁻¹ ∈
          actualGamma0_44_R3 m := by

      rcases hn with hp | hm

      · rw [hp] at hconj

        rw [hconj]

        exact γ.property

      · rw [hm] at hconj

        have hneg :
            -(A * ModularGroup.T ^ n * A⁻¹) =
              γ.val := by

          simpa using hconj

        apply (actualGamma0_mem_44_R3 m _).mpr

        have hh :=
          (actualGamma0_mem_44_R3 m γ.val).mp
            γ.property

        rw [← hneg] at hh

        simpa [lowerLeftZero_44_R3] using hh

    obtain ⟨k, hk⟩ :=
      primitive_width_divides_period
        m A w hw n hmem

    have hz₂ :
        z₂ = ModularGroup.T ^ n • z₁ := by

      rw [← hG]

      rcases hn with hp | hm

      · rw [hp]

      · rw [hm, SL_neg_smul]

    rw [hz₂, ModularGroup.coe_T_zpow_smul_eq]

    have hwc : (w : ℂ) ≠ 0 := by
      exact_mod_cast hw.1.ne'

    have hcast :
        (n : ℂ) = (w : ℂ) * (k : ℂ) := by
      exact_mod_cast hk

    have hphase :
        Periodic.qParam (w : ℝ) (n : ℂ) = 1 := by

      simp only [
        Periodic.qParam,
        Complex.ofReal_natCast
      ]

      rw [hcast]

      rw [show
        2 * (Real.pi : ℂ) * Complex.I *
          ((w : ℂ) * (k : ℂ)) / (w : ℂ) =
        (k : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I)
        by field_simp]

      exact Complex.exp_int_mul_two_pi_mul_I k

    have hadd :
        Periodic.qParam (w : ℝ)
          ((z₁ : ℂ) + (n : ℂ)) =
        Periodic.qParam (w : ℝ) (z₁ : ℂ) *
          Periodic.qParam (w : ℝ) (n : ℂ) := by

      simp only [
        Periodic.qParam,
        ← Complex.exp_add
      ]

      congr 1

      ring

    rw [hadd, hphase, mul_one]

  · intro heq

    exact qParam_equal_project
      m A w hw z₁ z₂ heq

#print axioms project_eq_actual_orbit
#print axioms high_imaginary_forces_c_zero
#print axioms primitive_width_divides_period
#print axioms high_cusp_project_eq_iff

end FinalProof.Test80E
