
import Dedekind.PaperI_FourierIdentification61C
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.PowerSeries.Inverse

set_option maxHeartbeats 6000000

noncomputable section

namespace FinalProof.Contradiction62A

open FinalProof
open FinalProof.Fourier61
open FinalProof.FourierIdentification61C
open FinalProof.FunctionalUnitR9
open FinalProof.Lemma52Canonical
open FinalProof.Lemma53CuspR6
open FinalProof.Consolidation59
open FinalProof.Consolidation60

open UpperHalfPlane

open scoped BigOperators MatrixGroups

/-!
Reference:
Marco Streng, Annales Henri Lebesgue 6 (2023),
95-116, Proposition 4.6, p. 111.

The proof passes from a modular unit to a cusp form
by multiplication by a power of the discriminant.

This module proves the arithmetic and linear-algebra
portion independently of the modular-form spanning
theorem.

The remaining analytic and literature inputs appear
as explicit premises in the final conditional endpoints.
-/

/-- A complex Fourier series is a finite complex linear
combination of integer-coefficient series. -/
def IntegralFourierSpan62
    (F : PowerSeries ℂ) : Prop :=
  ∃ r : ℕ,
    ∃ G : Fin r → PowerSeries ℤ,
      ∃ c : Fin r → ℂ,
        ∀ n : ℕ,
          PowerSeries.coeff n F =
            ∑ i : Fin r,
              c i * ((PowerSeries.coeff n (G i) : ℤ) : ℂ)

/-- The inclusion of the rationals in the complex
numbers has a rational-linear left inverse.

No multiplicativity or continuity is asserted. -/
theorem rational_linear_retraction_62 :
    ∃ p : ℂ →ₗ[ℚ] ℚ,
      ∀ x : ℚ, p (x : ℂ) = x := by

  let f : ℚ →ₗ[ℚ] ℂ :=
    Algebra.linearMap ℚ ℂ

  have hinj : Function.Injective f := by

    intro x y h

    change (x : ℂ) = (y : ℂ) at h

    exact_mod_cast h

  have hk : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj

  refine ⟨f.leftInverse, ?_⟩

  intro x

  exact LinearMap.leftInverse_apply_of_inj hk x

/-- A finite complex linear combination of integral
series that has rational coefficients can be represented
by a finite rational linear combination of the SAME
integral series. -/
theorem rational_span_descent_62
    (H : PowerSeries ℚ)
    (h :
      IntegralFourierSpan62
        (PowerSeries.map (Rat.castHom ℂ) H)) :
    ∃ r : ℕ,
      ∃ G : Fin r → PowerSeries ℤ,
        ∃ b : Fin r → ℚ,
          ∀ n : ℕ,
            PowerSeries.coeff n H =
              ∑ i : Fin r,
                b i *
                  ((PowerSeries.coeff n (G i) : ℤ) : ℚ) := by

  classical

  obtain ⟨r,G,c,hc⟩ := h

  obtain ⟨p,hp⟩ :=
    rational_linear_retraction_62

  refine ⟨r,G,fun i => p (c i),?_⟩

  intro n

  have h0 :
      ((PowerSeries.coeff n H : ℚ) : ℂ) =
        ∑ i : Fin r,
          c i * ((PowerSeries.coeff n (G i) : ℤ) : ℂ) := by

    simpa [PowerSeries.coeff_map] using hc n

  have e :=
    congrArg (fun z : ℂ => p z) h0

  rw [hp,map_sum] at e

  calc

    PowerSeries.coeff n H =
        ∑ i : Fin r,
          p (c i * ((PowerSeries.coeff n (G i) : ℤ) : ℂ)) :=
      e

    _ = ∑ i : Fin r,
          p (c i) * ((PowerSeries.coeff n (G i) : ℤ) : ℚ) := by

      apply Finset.sum_congr rfl

      intro i hi

      let a : ℤ := PowerSeries.coeff n (G i)

      have hz :
          p (a • c i) = a • p (c i) :=
        map_zsmul p a (c i)

      change
        p (c i * (a : ℂ)) =
          p (c i) * (a : ℚ)

      rw [
        mul_comm (c i) (a : ℂ),
        mul_comm (p (c i)) (a : ℚ)
      ]

      simpa only [zsmul_eq_mul] using hz

/-- A finite rational linear combination of integer
series has one positive integer that clears every
coefficient denominator. -/
theorem finite_rational_span_bounded_62
    (H : PowerSeries ℚ)
    (r : ℕ)
    (G : Fin r → PowerSeries ℤ)
    (b : Fin r → ℚ)
    (hb : ∀ n : ℕ,
      PowerSeries.coeff n H =
        ∑ i : Fin r,
          b i * ((PowerSeries.coeff n (G i) : ℤ) : ℚ)) :
    BoundedDenominators26 H := by

  classical

  let D : ℕ := ∏ i : Fin r, (b i).den

  have hD : 0 < D := by

    unfold D

    apply Finset.prod_pos

    intro i hi

    exact Nat.pos_of_ne_zero (b i).den_nz

  have hclear (i : Fin r) :
      ∃ a : ℤ, (D : ℚ) * b i = (a : ℚ) := by

    have hdvd : (b i).den ∣ D := by

      unfold D

      exact Finset.dvd_prod_of_mem
        (fun j : Fin r => (b j).den)
        (Finset.mem_univ i)

    obtain ⟨k,hk⟩ := hdvd

    refine ⟨(k : ℤ) * (b i).num,?_⟩

    calc

      (D : ℚ) * b i =
          (k : ℚ) * (b i * ((b i).den : ℚ)) := by

        rw [hk,Nat.cast_mul]

        ring

      _ = (((k : ℤ) * (b i).num : ℤ) : ℚ) := by

        rw [Rat.mul_den_eq_num]

        push_cast ; rfl

  choose a ha using hclear

  let A : PowerSeries ℤ :=
    PowerSeries.mk
      (fun n =>
        ∑ i : Fin r,
          a i * PowerSeries.coeff n (G i))

  refine ⟨D,hD,A,?_⟩

  apply PowerSeries.ext

  intro n

  simp only [
    liftRat26,
    PowerSeries.coeff_map,
    PowerSeries.coeff_natCast_mul,
    A, PowerSeries.coeff_mk
  ]

  change
    ((∑ i : Fin r,
        a i * PowerSeries.coeff n (G i) : ℤ) : ℚ)
      = (D : ℚ) * PowerSeries.coeff n H

  rw [hb n,Finset.mul_sum]

  push_cast

  apply Finset.sum_congr rfl

  intro i hi

  rw [← ha i]

  ring

/-- Algebraic part of Streng's Fourier-spanning
argument.

A rational series in the finite complex span of
integral series has bounded denominators. -/
theorem bounded_of_integral_fourier_span_62
    (H : PowerSeries ℚ)
    (h :
      IntegralFourierSpan62
        (PowerSeries.map (Rat.castHom ℂ) H)) :
    BoundedDenominators26 H := by

  obtain ⟨r,G,b,hb⟩ :=
    rational_span_descent_62 H h

  exact finite_rational_span_bounded_62
    H r G b hb

/-- Multiplication by an integral power series
preserves bounded denominators. -/
theorem bounded_integer_multiplier_62
    (U : PowerSeries ℤ)
    (H : PowerSeries ℚ)
    (h : BoundedDenominators26 H) :
    BoundedDenominators26 (liftRat26 U * H) := by

  obtain ⟨D,hD,A,hA⟩ := h

  refine ⟨D,hD,U*A,?_⟩

  calc

    liftRat26 (U*A) =
        liftRat26 U * liftRat26 A :=
      map_mul liftRat26 U A

    _ = (D : PowerSeries ℚ) *
          (liftRat26 U * H) := by

      rw [hA]

      ring

/-- Multiplication by an integer power series whose
constant coefficient is 1 preserves AND reflects
bounded denominators.

The inverse exists over the integers themselves. -/
theorem bounded_integer_unit_iff_62
    (U : PowerSeries ℤ)
    (H : PowerSeries ℚ)
    (hU : PowerSeries.constantCoeff U = 1) :
    BoundedDenominators26 (liftRat26 U * H) ↔
      BoundedDenominators26 H := by

  constructor

  · intro h

    let V : PowerSeries ℤ :=
      PowerSeries.invOfUnit U (1 : ℤˣ)

    have hVU : V * U = 1 := by

      exact PowerSeries.invOfUnit_mul U 1
        (by simpa using hU)

    have hRat :
        liftRat26 V * liftRat26 U = 1 := by

      rw [← map_mul,hVU,map_one]

    have h' :=
      bounded_integer_multiplier_62 V
        (liftRat26 U * H) h

    rw [← mul_assoc,hRat,one_mul] at h'

    exact h'

  · exact bounded_integer_multiplier_62 U H

/-- Neither an integral Fourier shift nor an
invertible integral multiplier can hide the
unbounded-denominator obstruction. -/
theorem bounded_shift_unit_iff_62
    (k : ℕ)
    (U : PowerSeries ℤ)
    (H : PowerSeries ℚ)
    (hU : PowerSeries.constantCoeff U = 1) :
    BoundedDenominators26
      ((PowerSeries.X : PowerSeries ℚ)^k *
        (liftRat26 U * H)) ↔
      BoundedDenominators26 H := by

  exact
    (bounded_shift_iff_32 k
      (liftRat26 U * H)).trans
        (bounded_integer_unit_iff_62 U H hU)

/-- The general contradiction: an unbounded rational
series cannot be made into a finite complex span
of integer series by multiplication by X^k and a
normalized integer series. -/
theorem denominator_obstruction_62
    (H : PowerSeries ℚ)
    (k : ℕ)
    (U : PowerSeries ℤ)
    (hU : PowerSeries.constantCoeff U = 1)
    (hUnbounded : ¬ BoundedDenominators26 H) :
    ¬ IntegralFourierSpan62
      (PowerSeries.map (Rat.castHom ℂ)
        ((PowerSeries.X : PowerSeries ℚ)^k *
          (liftRat26 U * H))) := by

  intro hSpan

  have hBound :=
    bounded_of_integral_fourier_span_62 _ hSpan

  exact hUnbounded
    ((bounded_shift_unit_iff_62 k U H hU).mp hBound)

-- The following two predicates identify, rather than
-- conceal, the mathematical inputs still outstanding.

/-- The actual congruence subgroup of level m^4,
embedded into the real general linear group. -/
def Level62 (m : ℕ) :
    Subgroup (GL (Fin 2) ℝ) :=
  (actualGamma0_44_R3 m).map
    (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- The remaining external Fourier-spanning theorem,
restricted to weight 24 and our actual congruence levels.

This proposition is NOT established in this module. -/
def IntegralCuspSpan62 : Prop :=
  ∀ (m : ℕ), 1 < m →
    ∀ F : CuspForm (Level62 m) 24,
      IntegralFourierSpan62
        (qExpansion 1 (F : UpperHalfPlane → ℂ))

/-- The remaining actual discriminant-clearing bridge.

It asserts that Delta squared times the actual root
is a weight-24 cusp form, and gives the exact
Fourier-product identification with an invertible
integral normalized discriminant series.

This proposition is NOT established in this module. -/
def DiscriminantClearing62 : Prop :=
  ∀ (m : ℕ), 1 < m → m.Coprime 6 →
    IsFunctionalModularUnit m
      (manuscriptRoot54C1 (m^4)) →
    ∀ H : PowerSeries ℚ,
      PowerSeries.map (Rat.castHom ℂ) H =
        qExpansion 1 (root61 m) →
      ∃ F : CuspForm (Level62 m) 24,
        (F : UpperHalfPlane → ℂ) =
          (fun z =>
            ModularForm.discriminant z ^ 2 *
              root61 m z) ∧
        ∃ U : PowerSeries ℤ,
          PowerSeries.constantCoeff U = 1 ∧
          PowerSeries.map (Rat.castHom ℂ)
            ((PowerSeries.X : PowerSeries ℚ)^2 *
              (liftRat26 U * H)) =
            qExpansion 1 (F : UpperHalfPlane → ℂ)

/-- The ACTUAL character contradiction.

The only new premises are the explicitly named
discriminant-clearing and integral-spanning inputs.

All eta-root and denominator properties are obtained
from the certified library. -/
theorem character_nontrivial_given_cusp_span_62
    (hClear : DiscriminantClearing62)
    (hSpan : IntegralCuspSpan62)
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6) :
    actualFixedChi55R6 m hm hc ≠ 1 := by

  intro hχ

  have hUnit :=
    fixed_root_functional_unit m hm hc hχ

  obtain ⟨H,hH,hUnbounded⟩ :=
    actual_root_rational_unbounded_61C
      m hm hc hχ

  obtain ⟨F,hF,U,hU,hFourier⟩ :=
    hClear m hm hc hUnit H hH

  have hS :
      IntegralFourierSpan62
        (qExpansion 1 (F : UpperHalfPlane → ℂ)) :=
    hSpan m hm F

  rw [← hFourier] at hS

  exact
    (denominator_obstruction_62
      H 2 U hU hUnbounded) hS

/-- Conditional end-to-end coverage.

No additional arithmetic witness or character
hypothesis is needed once the two named modular-form
obligations are supplied. -/
theorem square_coverage_given_cusp_span_62
    (hClear : DiscriminantClearing62)
    (hSpan : IntegralCuspSpan62)
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6) :
    Lambda59 (m^2) = Gamma24_59 (m^2) := by

  exact character_to_coverage_60 m hm hc
    (character_nontrivial_given_cusp_span_62
      hClear hSpan m hm hc)

end FinalProof.Contradiction62A
