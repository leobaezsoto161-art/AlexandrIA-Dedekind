
import Dedekind.PaperI_Discriminant62B1
import Dedekind.PaperI_EulerCoefficients61C

set_option maxHeartbeats 400000
set_option maxRecDepth 2048

noncomputable section

namespace FinalProof.DiscriminantFourier62B2

open FinalProof
open FinalProof.Fourier61
open FinalProof.Fourier61C
open FinalProof.FourierIdentification61C
open FinalProof.Contradiction62A
open FinalProof.Discriminant62B1
open FinalProof.FunctionalUnitR9
open FinalProof.Lemma52Canonical
open FinalProof.Lemma53CuspR6
open FinalProof.Consolidation59
open FinalProof.Consolidation60

open Filter Function Set
open UpperHalfPlane ModularForm

open scoped Topology Polynomial MatrixGroups

/-!
The discriminant Fourier integrality argument.

Unlike the geometric-series product argument in Test 61,
we do not need coefficient stabilization.

Each polynomial approximant has integral coefficients.
Each coefficient converges by local uniform convergence
of all analytic derivatives. The embedded integers form
a closed subset of the complex numbers.
-/

/-- Finite Euler product over the integers. -/
def eulerPoly62 (K : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range K,
    (1 - Polynomial.X^(k+1))

/-- The same polynomial with complex coefficients. -/
def eulerPolyC62 (K : ℕ) : Polynomial ℂ :=
  (eulerPoly62 K).map (Int.castRingHom ℂ)

/-- Evaluate the actual finite Euler product. -/
theorem euler_poly_eval62
    (K : ℕ) (x : ℂ) :
    (eulerPolyC62 K).eval x =
      ∏ k ∈ Finset.range K,
        (1 - x^(k+1)) := by

  unfold eulerPolyC62 eulerPoly62
  rw [Polynomial.eval_map, Polynomial.eval₂_finsetProd]
  apply Finset.prod_congr rfl
  intro k hk
  simp [Polynomial.eval₂_pow]

/-- Mathlib's Euler-product convergence, expressed
    using our integer polynomial approximants. -/
theorem euler_poly_convergence62 :
    TendstoLocallyUniformlyOn
      (fun K x => (eulerPolyC62 K).eval x)
      analyticEuler34
      atTop
      (Metric.ball (0 : ℂ) 1) := by

  have hp : HasProdLocallyUniformlyOn
      (fun n (x : ℂ) => 1 - x^(n+1))
      analyticEuler34 (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have h := hp.tendstoLocallyUniformlyOn_finsetRange

  simpa only [
    analyticEuler34,
    euler_poly_eval62,
    Finset.prod_fn
  ] using h

/-- The actual Euler product is analytic at zero. -/
theorem euler_analytic62 :
    AnalyticAt ℂ analyticEuler34 0 := by

  have h :
      DifferentiableOn ℂ analyticEuler34
        (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow

  exact h.analyticAt
    (Metric.ball_mem_nhds 0 zero_lt_one)

/-- The constant coefficient of the Euler product. -/
theorem euler_zero62 :
    analyticEuler34 0 = 1 := by

  simp [analyticEuler34]

/-- Every iterated derivative of the finite integer
    polynomials converges to the corresponding
    derivative of the actual Euler product. -/
theorem euler_derivative_convergence62
    (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun K =>
        iteratedDeriv n
          (fun x => (eulerPolyC62 K).eval x))
      (iteratedDeriv n analyticEuler34)
      atTop
      (Metric.ball (0 : ℂ) 1) := by

  induction n with

  | zero =>

      simpa using euler_poly_convergence62

  | succ n ih =>

      have hd :
          ∀ᶠ K : ℕ in atTop,
            DifferentiableOn ℂ
              (iteratedDeriv n
                (fun x =>
                  (eulerPolyC62 K).eval x))
              (Metric.ball (0 : ℂ) 1) := by

        apply Filter.Eventually.of_forall

        intro K

        rw [polynomial_iterated_deriv_61C]

        exact Polynomial.differentiableOn _

      simpa only [
        iteratedDeriv_succ,
        Function.comp_def
      ] using ih.deriv hd Metric.isOpen_ball

/-- CORE NEW BRIDGE.

    An analytic Taylor coefficient of the Euler product
    is an integer because it is a limit of integer
    polynomial coefficients.

    No coefficient-stabilization lemma is needed. -/
theorem euler_taylor_integer62
    (n : ℕ) :
    ∃ a : ℤ,
      (a : ℂ) =
        ((n.factorial : ℕ) : ℂ)⁻¹ *
          iteratedDeriv n analyticEuler34 0 := by

  have hz :
      (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    Metric.mem_ball_self zero_lt_one

  have lim : Tendsto
      (fun K : ℕ => iteratedDeriv n
        (fun x => (eulerPolyC62 K).eval x) 0)
      atTop (𝓝 (iteratedDeriv n analyticEuler34 0)) :=
    TendstoLocallyUniformlyOn.tendsto_at
      (euler_derivative_convergence62 n) hz
  have lim' := lim.const_mul
    (((n.factorial : ℕ) : ℂ)⁻¹)

  have hmem :
      ∀ᶠ K : ℕ in atTop,
        ((n.factorial : ℕ) : ℂ)⁻¹ *
          iteratedDeriv n
            (fun x =>
              (eulerPolyC62 K).eval x) 0
          ∈ Set.range ((↑) : ℤ → ℂ) := by

    apply Filter.Eventually.of_forall

    intro K

    rw [polynomial_taylor_coeff_61C]

    unfold eulerPolyC62

    rw [Polynomial.coeff_map]

    exact ⟨(eulerPoly62 K).coeff n,rfl⟩

  exact IsClosed.mem_of_tendsto
    Complex.isClosed_range_intCast lim' hmem

/-- A function on the unit disc, evaluated at the actual
    Mathlib q-parameter of an upper-half-plane point. -/
def diskLift62 (f : ℂ → ℂ)
    (z : UpperHalfPlane) : ℂ :=
  f (Periodic.qParam 1 (z : ℂ))

/-- Punctured-disc identity for the actual cusp function. -/
theorem lift_cusp_punctured62
    (f : ℂ → ℂ)
    (x : ℂ)
    (hx : ‖x‖ < 1)
    (hx0 : x ≠ 0) :
    cuspFunction 1 (diskLift62 f) x = f x := by

  let z : UpperHalfPlane :=
    ⟨Periodic.invQParam 1 x,
      Periodic.im_invQParam_pos_of_norm_lt_one
        zero_lt_one hx hx0⟩

  have hz :
      Periodic.qParam 1 (z : ℂ) = x :=
    Periodic.qParam_right_inv one_ne_zero hx0

  unfold UpperHalfPlane.cuspFunction

  rw [
    Periodic.cuspFunction_eq_of_ne_zero 1 _ hx0
  ]

  change
    diskLift62 f
      (UpperHalfPlane.ofComplex (z : ℂ)) =
      f x

  rw [
    UpperHalfPlane.ofComplex_apply_of_im_pos
      z.coe_im_pos
  ]

  change f (Periodic.qParam 1 (z : ℂ)) = f x

  rw [hz]

/-- Extend the identity to zero using the actual
    definition of Mathlib's cusp function.

    This does not assume modular-form bounded
    denominators or any Fourier-spanning theorem. -/
theorem lift_cusp_identity62
    (f : ℂ → ℂ)
    (hf : ContinuousAt f 0) :
    cuspFunction 1 (diskLift62 f)
      =ᶠ[𝓝 (0 : ℂ)] f := by

  have hball :
      Metric.ball (0 : ℂ) 1
        ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_le_nhds
      (Metric.ball_mem_nhds 0 zero_lt_one)

  have hp :
      cuspFunction 1 (diskLift62 f)
        =ᶠ[𝓝[≠] (0 : ℂ)] f := by

    filter_upwards [
      hball,
      self_mem_nhdsWithin
    ] with x hx hx0

    have hnorm : ‖x‖ < 1 := by

      simpa [
        Metric.mem_ball,
        dist_zero_right
      ] using hx

    exact lift_cusp_punctured62
      f x hnorm (by simpa using hx0)

  have ht :
      Tendsto
        (cuspFunction 1 (diskLift62 f))
        (𝓝[≠] (0 : ℂ))
        (𝓝 (f 0)) :=

    (hf.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hp.symm

  have h0 :
      cuspFunction 1 (diskLift62 f) 0 =
        f 0 := by

    change
      Periodic.cuspFunction 1
        (diskLift62 f ∘ UpperHalfPlane.ofComplex)
        0 = f 0

    rw [
      Periodic.cuspFunction_zero_eq_limUnder_nhds_ne
    ]

    exact ht.limUnder_eq

  filter_upwards [
    Metric.ball_mem_nhds (0 : ℂ) zero_lt_one
  ] with x hx

  by_cases e : x = 0

  · simpa only [e] using h0

  · apply lift_cusp_punctured62 f x _ e

    simpa [
      Metric.mem_ball,
      dist_zero_right
    ] using hx

/-- Analyticity of the actual cusp function of a lift. -/
theorem lift_analytic62
    (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ
      (cuspFunction 1 (diskLift62 f)) 0 := by

  exact hf.congr
    (lift_cusp_identity62
      f hf.continuousAt).symm

/-- The actual Fourier coefficients of the lifted
    Euler product are integral. Its constant
    coefficient is 1. -/
theorem actual_euler_fourier_integral62 :
    ∃ D : PowerSeries ℤ,
      PowerSeries.constantCoeff D = 1 ∧
      qExpansion 1 (diskLift62 analyticEuler34) =
        PowerSeries.map
          (Int.castRingHom ℂ) D := by

  classical

  choose a ha using euler_taylor_integer62

  let D : PowerSeries ℤ :=
    PowerSeries.mk a

  have ha0 : (a 0 : ℂ) = 1 := by

    simpa [
      iteratedDeriv_zero,
      euler_zero62
    ] using ha 0

  have hD : PowerSeries.constantCoeff D = 1 := by

    rw [← PowerSeries.coeff_zero_eq_constantCoeff]

    simp only [D,PowerSeries.coeff_mk]

    exact_mod_cast ha0

  refine ⟨D,hD,?_⟩

  apply PowerSeries.ext

  intro n

  rw [
    qExpansion_coeff,
    Filter.EventuallyEq.iteratedDeriv_eq n
      (lift_cusp_identity62
        analyticEuler34
        euler_analytic62.continuousAt),
    PowerSeries.coeff_map
  ]

  simp only [D, PowerSeries.coeff_mk]
  change ((n.factorial : ℕ) : ℂ)⁻¹ *
    iteratedDeriv n analyticEuler34 0 = (a n : ℂ)
  exact (ha n).symm

/-- The lifted identity function has Fourier series X. -/
theorem actual_q_fourier62 :
    qExpansion 1
      (diskLift62 (fun x : ℂ => x)) =
        (PowerSeries.X : PowerSeries ℂ) := by

  have hi :
      ContinuousAt (fun x : ℂ => x) 0 :=
    continuousAt_id

  apply PowerSeries.ext

  intro n

  rw [
    qExpansion_coeff,
    Filter.EventuallyEq.iteratedDeriv_eq n
      (lift_cusp_identity62 _ hi)
  ]

  by_cases hn : n = 1
  · subst n
    simp [PowerSeries.coeff_X]
  · simpa [Polynomial.coeff_X, PowerSeries.coeff_X, hn, Ne.symm hn]
      using polynomial_taylor_coeff_61C (Polynomial.X : Polynomial ℂ) n

/-- Fourier multiplication for analytic lifts. -/
theorem lift_fourier_mul62
    (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    qExpansion 1
      (diskLift62 (fun x => f x * g x)) =
      qExpansion 1 (diskLift62 f) *
        qExpansion 1 (diskLift62 g) := by

  have he :
      diskLift62 (fun x => f x * g x) =
        diskLift62 f * diskLift62 g := by

    funext z

    rfl

  rw [he]

  exact UpperHalfPlane.qExpansion_mul
    (lift_analytic62 f hf)
    (lift_analytic62 g hg)

/-- Powers of analytic functions retain analyticity. -/
theorem lift_power_analytic62
    (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0)
    (j : ℕ) :
    AnalyticAt ℂ (fun x => f x^j) 0 := by

  exact hf.fun_pow j

/-- Fourier powers, established with symbolic exponents.

    The large concrete exponent 24 is never expanded
    by a normalization tactic. -/
theorem lift_fourier_pow62
    (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0)
    (j : ℕ) :
    qExpansion 1
      (diskLift62 (fun x => f x^j)) =
      (qExpansion 1 (diskLift62 f))^j := by

  induction j with

  | zero =>

      simp only [pow_zero]

      exact UpperHalfPlane.qExpansion_one 1

  | succ j ih =>

      simp only [pow_succ]

      rw [
        lift_fourier_mul62
          (fun x => f x^j) f
          (lift_power_analytic62 f hf j)
          hf,
        ih
      ]

/-- The actual discriminant is the lift of
    x times the twenty-fourth power of the
    actual analytic Euler product. -/
theorem actual_delta_lift62 :
    (discriminant : UpperHalfPlane → ℂ) =
      diskLift62
        (fun x => x * analyticEuler34 x^24) := by

  funext z

  unfold discriminant diskLift62
  rw [eta_eq_analytic_euler_34, mul_pow, qparam24_pow24_34]

/-- Actual discriminant cusp analyticity. -/
theorem actual_delta_analytic62 :
    AnalyticAt ℂ
      (cuspFunction 1 discriminant) 0 := by

  rw [actual_delta_lift62]

  apply lift_analytic62

  have hi :
      AnalyticAt ℂ (fun x : ℂ => x) 0 :=
    analyticAt_id

  exact hi.mul
    (lift_power_analytic62
      analyticEuler34 euler_analytic62 24)

/-- FIRST MAIN ENDPOINT.

    The actual discriminant Fourier series is X
    times an integer power series with constant
    coefficient 1. -/
theorem actual_discriminant_integral62 :
    ∃ U : PowerSeries ℤ,
      PowerSeries.constantCoeff U = 1 ∧
      qExpansion 1 discriminant =
        PowerSeries.map (Int.castRingHom ℂ)
          ((PowerSeries.X : PowerSeries ℤ) * U) := by

  obtain ⟨D,hD,hEuler⟩ :=
    actual_euler_fourier_integral62

  refine ⟨D^24,?_,?_⟩

  · rw [map_pow,hD,one_pow]

  · have hi :
        AnalyticAt ℂ (fun x : ℂ => x) 0 :=
      analyticAt_id

    rw [
      actual_delta_lift62,
      lift_fourier_mul62
        (fun x : ℂ => x)
        (fun x => analyticEuler34 x^24)
        hi
        (lift_power_analytic62
          analyticEuler34 euler_analytic62 24),
      actual_q_fourier62,
      lift_fourier_pow62
        analyticEuler34 euler_analytic62 24,
      hEuler
    ]

    simp only [map_mul,map_pow,PowerSeries.map_X]

/-- A functional modular unit has trivial actual
    character, because the actual root never vanishes.

    This supplies the precise hypothesis required by
    Test 61's analytic-at-infinity theorem. -/
theorem trivial_character_of_functional_unit62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6)
    (hUnit : IsFunctionalModularUnit m
      (manuscriptRoot54C1 (m^4))) :
    actualFixedChi55R6 m hm hc = 1 := by

  apply MonoidHom.ext

  intro γ

  let z : UpperHalfPlane :=
    ⟨Complex.I, by simp⟩

  have hn :
      manuscriptRoot54C1 (m^4) (z : ℂ) ≠ 0 :=
    hUnit.2.1 _ z.coe_im_pos

  have hi := hUnit.2.2.1 γ z

  have hs :=
    actualFixedChi_spec_55R6 m hm hc γ z

  have he :
      (((actualFixedChi55R6 m hm hc γ :
        ℤˣ) : ℤ) : ℂ) *
        manuscriptRoot54C1 (m^4) (z : ℂ)
      =
      1 * manuscriptRoot54C1
        (m^4) (z : ℂ) := by

    rw [one_mul,← hs,hi]

  have hv :
      (((actualFixedChi55R6 m hm hc γ :
        ℤˣ) : ℤ) : ℂ) = 1 :=
    mul_right_cancel₀ hn he

  apply Units.ext

  change
    ((actualFixedChi55R6 m hm hc γ : ℤˣ) : ℤ)
      = 1

  exact_mod_cast hv

/-- Fourier expansion of the actual product
    Delta squared times the actual eta root. -/
theorem cleared_root_fourier62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    qExpansion 1 (clearedRoot62 m) =
      (qExpansion 1 discriminant)^2 *
        qExpansion 1 (root61 m) := by

  have hd := actual_delta_analytic62

  have hg :=
    actual_root_analytic_at_infty_61 m hm hc hχ

  have hd2 :
      AnalyticAt ℂ
        (cuspFunction 1
          (discriminant * discriminant)) 0 := by

    rw [
      UpperHalfPlane.cuspFunction_mul
        hd.continuousAt hd.continuousAt
    ]

    exact hd.mul hd

  have he :
      clearedRoot62 m =
        (discriminant * discriminant) *
          root61 m := by

    funext z

    simp only [
      clearedRoot62,
      Pi.mul_apply,
      pow_two
    ]

  rw [
    he,
    UpperHalfPlane.qExpansion_mul hd2 hg,
    UpperHalfPlane.qExpansion_mul hd hd,
    pow_two
  ]

/-- Compatibility of the two exact coefficient
    embeddings Z -> Q -> C and Z -> C. -/
theorem integer_rat_complex_map62
    (D : PowerSeries ℤ) :
    PowerSeries.map (Rat.castHom ℂ)
      (liftRat26 D) =
      PowerSeries.map
        (Int.castRingHom ℂ) D := by

  apply PowerSeries.ext

  intro n

  simp [liftRat26,PowerSeries.coeff_map]

/-- SECOND MAIN ENDPOINT.

    Discharge the EXACT predicate introduced in
    the certified Test 62-A-R2.

    The actual cusp form is constructed by
    Test 62-B1-R2.

    Its exact Fourier product is now obtained
    with a normalized integral multiplier. -/
theorem discriminant_clearing_certified62 :
    DiscriminantClearing62 := by

  intro m hm hc hUnit H hH

  have hχ :=
    trivial_character_of_functional_unit62
      m hm hc hUnit

  obtain ⟨F,hF⟩ :=
    actual_cleared_cusp_form62
      m hm hc hUnit

  obtain ⟨D,hD,hDelta⟩ :=
    actual_discriminant_integral62

  refine ⟨F,?_,D^2,?_,?_⟩

  · exact hF

  · rw [map_pow,hD,one_pow]

  · symm

    rw [
      hF,
      cleared_root_fourier62 m hm hc hχ,
      hDelta,
      ← hH
    ]

    simp only [
      map_mul,
      map_pow,
      PowerSeries.map_X,
      integer_rat_complex_map62
    ]

    ring

/-- The actual character contradiction now has
    ONLY ONE explicitly named external premise.

    IntegralCuspSpan62 is not proved here. -/
theorem character_nontrivial_given_integral_span62
    (hSpan : IntegralCuspSpan62)
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6) :
    actualFixedChi55R6 m hm hc ≠ 1 := by

  exact character_nontrivial_given_cusp_span_62
    discriminant_clearing_certified62
    hSpan m hm hc

/-- The square-coverage chain with only the
    integral cusp-form spanning theorem remaining. -/
theorem square_coverage_given_integral_span62
    (hSpan : IntegralCuspSpan62)
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6) :
    Lambda59 (m^2) = Gamma24_59 (m^2) := by

  exact character_to_coverage_60
    m hm hc
    (character_nontrivial_given_integral_span62
      hSpan m hm hc)

end FinalProof.DiscriminantFourier62B2
