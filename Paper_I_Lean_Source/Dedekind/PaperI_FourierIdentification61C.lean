
import Dedekind.PaperI_EulerCoefficients61C

set_option maxHeartbeats 6000000

noncomputable section

namespace FinalProof.FourierIdentification61C

open FinalProof
open FinalProof.Fourier61
open FinalProof.Fourier61C
open FinalProof.Lemma53CuspR6
open UpperHalfPlane Filter Function
open scoped Topology

-- The certified analytic eta quotient agrees with
-- the locally uniform product representation
-- throughout the punctured unit disc.

theorem eta_cusp_punctured_identity_61C
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6)
    (x : ℂ)
    (hx : ‖x‖ < 1)
    (hx0 : x ≠ 0) :
    cuspFunction 1 (eta61 m) x =
      x^((m^4-1)/24) *
        geoProduct61C (m^4) x := by

  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right
      (by decide : 2 ∣ 6)).symm

  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right
      (by decide : 3 ∣ 6)).symm

  have ho : m%2=1 := by omega

  have ht : m%3 ≠ 0 := by omega

  have hN : 1 < m^4 := by

    have H := Nat.pow_le_pow_left
      (show 2 ≤ m by omega) 4

    norm_num at H

    omega

  let z : UpperHalfPlane :=
    ⟨Periodic.invQParam 1 x,
      Periodic.im_invQParam_pos_of_norm_lt_one
        zero_lt_one hx hx0⟩

  have hz :
      Periodic.qParam 1 (z : ℂ) = x :=
    Periodic.qParam_right_inv one_ne_zero hx0

  have hne : analyticEuler34 x ≠ 0 := by

    rw [← hz]

    exact analytic_euler_ne_zero_34
      (z : ℂ) z.coe_im_pos

  have he :=
    actual_eta_quotient_normalized_34
      m (z : ℂ) ho ht

  rw [hz] at he

  have hgeo :=
    actual_euler_ratio_61C (m^4) hN x hx hne

  unfold UpperHalfPlane.cuspFunction

  rw [
    Periodic.cuspFunction_eq_of_ne_zero 1 _ hx0
  ]

  change
    eta61 m (UpperHalfPlane.ofComplex (z : ℂ))
      = _

  rw [
    UpperHalfPlane.ofComplex_apply_of_im_pos
      z.coe_im_pos
  ]

  change actualEtaQuotient33 (m^4) (z : ℂ) = _

  rw [he,hgeo]

-- At zero, extend the identity by continuity.
-- No formal Fourier coefficients are assumed.

theorem eta_cusp_identity_61C
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    cuspFunction 1 (eta61 m) =ᶠ[𝓝 (0 : ℂ)]
      (fun x => x^((m^4-1)/24) *
        geoProduct61C (m^4) x) := by

  have hN : 1 < m^4 := by

    have H := Nat.pow_le_pow_left
      (show 2 ≤ m by omega) 4

    norm_num at H

    omega

  let F : ℂ → ℂ :=
    fun x =>
      x^((m^4-1)/24) *
        geoProduct61C (m^4) x

  have hlim :=
    shifted_polynomial_convergence_61C
      (m^4) ((m^4-1)/24) hN

  have hd :
      ∀ᶠ K : ℕ in atTop,
        DifferentiableOn ℂ
          (fun x =>
            (polyShift61C
              (m^4) K ((m^4-1)/24)).eval x)
          (Metric.ball (0 : ℂ) 1) := by

    exact Filter.Eventually.of_forall
      fun K => Polynomial.differentiableOn _

  have hF :
      ContinuousAt F 0 := by

    have H :=
      hlim.differentiableOn hd Metric.isOpen_ball

    have hd0 : DifferentiableAt ℂ F 0 :=
      H.differentiableAt
        (Metric.ball_mem_nhds 0 zero_lt_one)
    exact hd0.continuousAt

  have ha :=
    actual_root_analytic_at_infty_61
      m hm hc hχ

  have hEta :
      ContinuousAt (cuspFunction 1 (eta61 m)) 0 := by

    rw [
      ← actual_root_square_61 m hm hc,
      UpperHalfPlane.cuspFunction_mul
        ha.continuousAt ha.continuousAt
    ]

    exact ha.continuousAt.mul ha.continuousAt

  have hpun :
      cuspFunction 1 (eta61 m) =ᶠ[𝓝[≠] (0 : ℂ)] F := by

    have H :
        Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds
        (Metric.ball_mem_nhds 0 zero_lt_one)

    filter_upwards [
      H,
      self_mem_nhdsWithin
    ] with x hx hx0

    have hx' : ‖x‖ < 1 := by

      simpa [Metric.mem_ball,dist_zero_right]
        using hx

    exact eta_cusp_punctured_identity_61C
      m hm hc x hx' hx0

  have h0 :
      cuspFunction 1 (eta61 m) 0 = F 0 := by

    have hle : (𝓝[≠] (0 : ℂ)) ≤ 𝓝 (0 : ℂ) :=
      nhdsWithin_le_nhds
    have he0 : Tendsto (cuspFunction 1 (eta61 m))
        (𝓝[≠] (0 : ℂ))
        (𝓝 (cuspFunction 1 (eta61 m) 0)) :=
      hEta.tendsto.mono_left hle
    have hf0 : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) :=
      hF.tendsto.mono_left hle
    exact tendsto_nhds_unique (he0.congr' hpun) hf0

  filter_upwards [
    Metric.ball_mem_nhds (0 : ℂ) zero_lt_one
  ] with x hx

  by_cases e : x=0

  · simpa [e] using h0

  · have hx' : ‖x‖ < 1 := by

      simpa [Metric.mem_ball,dist_zero_right]
        using hx

    exact eta_cusp_punctured_identity_61C
      m hm hc x hx' e

-- Exact identification of the actual eta quotient's
-- Mathlib Fourier expansion with the formal integer series.

theorem actual_eta_fourier_identity_61C
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    qExpansion 1 (eta61 m) =
      PowerSeries.map
        (Int.castRingHom ℂ)
        ((PowerSeries.X : PowerSeries ℤ)^
          ((m^4-1)/24) *
          etaDiagonal28 (m^4)) := by

  have hN : 1 < m^4 := by

    have H := Nat.pow_le_pow_left
      (show 2 ≤ m by omega) 4

    norm_num at H

    omega

  apply PowerSeries.ext

  intro n

  rw [
    qExpansion_coeff,
    Filter.EventuallyEq.iteratedDeriv_eq n
      (eta_cusp_identity_61C m hm hc hχ)
  ]

  exact analytic_formal_coefficients_61C
    (m^4) ((m^4-1)/24) n hN

-- Connect Test 61-B to the existing formal square root.
-- The sign is irrelevant to denominator boundedness.

theorem actual_root_fourier_up_to_sign_61C
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    let B :=
      PowerSeries.map (Rat.castHom ℂ)
        (etaQexp32 (m^4) ((m^4-1)/48))
    qExpansion 1 (root61 m) = B ∨
      qExpansion 1 (root61 m) = -B := by

  dsimp only

  let A := qExpansion 1 (root61 m)

  let B :=
    PowerSeries.map (Rat.castHom ℂ)
      (etaQexp32 (m^4) ((m^4-1)/48))

  have hN : 1 < m^4 := by

    have H := Nat.pow_le_pow_left
      (show 2 ≤ m by omega) 4

    norm_num at H

    omega

  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right
      (by decide : 2 ∣ 6)).symm

  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right
      (by decide : 3 ∣ 6)).symm

  have ho : m%2=1 := by omega

  have ht : m%3 ≠ 0 := by omega

  have h48 := eta_exponent_integer_33 m ho ht

  have hshift :
      (m^4-1)/48+(m^4-1)/48 =
        (m^4-1)/24 := by omega

  have hCast :
      PowerSeries.map (Rat.castHom ℂ)
        (liftRat26 (etaDiagonal28 (m^4))) =
      PowerSeries.map (Int.castRingHom ℂ)
        (etaDiagonal28 (m^4)) := by

    apply PowerSeries.ext

    intro n

    simp [liftRat26,PowerSeries.coeff_map]

  have hB :
      B*B = qExpansion 1 (eta61 m) := by

    unfold B

    rw [
      ← map_mul,
      eta_qexp_square_32
        (m^4) ((m^4-1)/48) hN,
      hshift,
      actual_eta_fourier_identity_61C m hm hc hχ
    ]

    simp [hCast]

  have hA :
      A*A = qExpansion 1 (eta61 m) :=

    actual_fourier_square_61 m hm hc hχ

  have hzero : (A-B)*(A+B)=0 := by

    calc
      (A-B)*(A+B) = A*A-B*B := by ring

      _ = 0 := by rw [hA,hB,sub_self]

  rcases mul_eq_zero.mp hzero with H | H

  · exact Or.inl (sub_eq_zero.mp H)

  · right

    exact eq_neg_of_add_eq_zero_left H

-- Actual rational Fourier expansion:
-- the explicit rational witness has unbounded denominators.

theorem actual_root_rational_unbounded_61C
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    ∃ H : PowerSeries ℚ,
      PowerSeries.map (Rat.castHom ℂ) H =
        qExpansion 1 (root61 m) ∧
      ¬ BoundedDenominators26 H := by

  let F := etaQexp32 (m^4) ((m^4-1)/48)

  have hN : 1 < m^4 := by

    have H := Nat.pow_le_pow_left
      (show 2 ≤ m by omega) 4

    norm_num at H

    omega

  have hU :
      ¬ BoundedDenominators26 F :=
    eta_qexp_unbounded_32
      (m^4) ((m^4-1)/48) hN

  rcases actual_root_fourier_up_to_sign_61C
    m hm hc hχ with H | H

  · exact ⟨F,H.symm,hU⟩

  · refine ⟨-F,?_,?_⟩

    · rw [map_neg]

      exact H.symm

    · intro hb

      obtain ⟨D,hD,P,hP⟩ := hb

      apply hU

      refine ⟨D,hD,-P,?_⟩

      rw [map_neg,hP]

      ring

end FinalProof.FourierIdentification61C
