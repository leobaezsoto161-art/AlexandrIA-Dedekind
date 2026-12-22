
import Dedekind.PaperI_Containment60
import Dedekind.EtaEulerAnalytic34_R1
import Dedekind.PaperI_FunctionalModularUnit55_R9
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.Discriminant

set_option maxHeartbeats 4000000

noncomputable section

namespace FinalProof.Fourier61

open FinalProof
open FinalProof.Lemma52Canonical
open FinalProof.Lemma53CuspR6
open FinalProof.Lemma53CuspR7
open UpperHalfPlane Filter Function
open scoped Topology Manifold MatrixGroups

-- Actual analytic functions, not formal surrogates.

def root61 (m : ℕ) (z : UpperHalfPlane) : ℂ :=
  manuscriptRoot54C1 (m^4) (z : ℂ)

def eta61 (m : ℕ) (z : UpperHalfPlane) : ℂ :=
  actualEtaQuotient33 (m^4) (z : ℂ)

-- Adapt the dominated-convergence argument in
-- Mathlib.NumberTheory.ModularForms.Discriminant.
-- The result concerns the actual analytic Euler product.

theorem euler_at_zero_61 :
    Tendsto analyticEuler34 (𝓝 (0 : ℂ)) (𝓝 1) := by

  unfold analyticEuler34

  have H :=
    tendsto_tprod_one_add_of_dominated_convergence
      (𝓕 := 𝓝 (0 : ℂ))
      (g := 0)
      (f := fun (q : ℂ) (n : ℕ) => -q^(n+1))
      (bound := fun n => (1/2 : ℝ)^(n+1))

  simp only [
    Pi.zero_apply,
    norm_neg,
    norm_pow,
    add_zero,
    tprod_one
  ] at H

  simp_rw [sub_eq_add_neg]

  refine H ?_ ?_ ?_

  · simpa only [pow_succ'] using
      (summable_geometric_of_abs_lt_one
        (by norm_num : |(1/2 : ℝ)| < 1)).mul_left
          (1/2 : ℝ)

  · intro k
    simpa using
      ((continuous_pow (M := ℂ) (k+1)).tendsto 0).neg

  · filter_upwards [
      Metric.ball_mem_nhds
        (0 : ℂ)
        (by norm_num : (0 : ℝ) < 1/2)
    ] with q hq k

    have hdist := Metric.mem_ball.mp hq
    rw [dist_zero_right] at hdist
    exact pow_le_pow_left₀
      (norm_nonneg q) hdist.le _

-- The actual eta quotient tends to zero at infinity.
-- No assumption concerning its Fourier coefficients.

theorem actual_eta_zero_at_infty_61
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6) :
    Tendsto (eta61 m) atImInfty (𝓝 0) := by

  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right
      (by decide : 2 ∣ 6)).symm

  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right
      (by decide : 3 ∣ 6)).symm

  have ho : m%2 = 1 := by omega

  have ht : m%3 ≠ 0 := by omega

  have hn : 0 < m^4 :=
    pow_pos (by omega) 4

  have hm3 : 3 ≤ m := by omega

  have hp : 3^4 ≤ m^4 :=
    Nat.pow_le_pow_left hm3 4

  have he : 0 < (m^4-1)/24 := by
    norm_num at hp
    omega

  let Q : UpperHalfPlane → ℂ :=
    fun z => Periodic.qParam 1 (z : ℂ)

  have hQ : Tendsto Q atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty zero_lt_one

  have hQN :
      Tendsto
        (fun z => Q z ^ (m^4))
        atImInfty (𝓝 0) := by
    have hz : (0 : ℂ) ^ (m^4) = 0 := by
      first
      | exact zero_pow (Nat.ne_of_gt hn)
    have H := hQ.pow (m^4)
    rw [hz] at H
    exact H

  have hLead :
      Tendsto
        (fun z => Q z ^ ((m^4-1)/24))
        atImInfty (𝓝 0) := by
    have hz :
        (0 : ℂ) ^ ((m^4-1)/24) = 0 := by
      first
      | exact zero_pow (Nat.ne_of_gt he)
    have H := hQ.pow ((m^4-1)/24)
    rw [hz] at H
    exact H

  have hNum :=
    euler_at_zero_61.comp hQN

  have hDen :=
    euler_at_zero_61.comp hQ

  have hRatio :=
    hNum.div hDen (one_ne_zero : (1 : ℂ) ≠ 0)

  have hLimit :
      Tendsto
        (fun z =>
          Q z ^ ((m^4-1)/24) *
          (analyticEuler34 (Q z ^ (m^4)) /
            analyticEuler34 (Q z)))
        atImInfty (𝓝 0) := by

    have H := hLead.mul hRatio
    change Tendsto
      (fun z =>
        Q z ^ ((m^4-1)/24) *
          (analyticEuler34 (Q z ^ (m^4)) /
            analyticEuler34 (Q z)))
      atImInfty (𝓝 (0 * (1 / 1) : ℂ)) at H
    simpa only [zero_mul] using H

  apply hLimit.congr

  intro z

  exact
    (actual_eta_quotient_normalized_34
      m (z : ℂ) ho ht).symm

-- Actual square identity, already certified upstream.

theorem actual_root_square_61
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6) :
    root61 m * root61 m = eta61 m := by

  funext z

  change
    manuscriptRoot54C1 (m^4) (z : ℂ) *
      manuscriptRoot54C1 (m^4) (z : ℂ) =
        actualEtaQuotient33 (m^4) (z : ℂ)

  rw [← pow_two]

  exact
    (paper1_lemma_5_2_fixed_root_54C1
      m hm hc).2.2.1 _ z.coe_im_pos

-- Since the actual root squares to the eta quotient,
-- its norm tends to zero at infinity.

theorem actual_root_zero_at_infty_61
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6) :
    Tendsto (root61 m) atImInfty (𝓝 0) := by

  have hF :=
    actual_eta_zero_at_infty_61 m hm hc

  rw [Metric.tendsto_nhds]

  intro e he

  have hE :=
    Metric.tendsto_nhds.mp hF
      (e^2) (by positivity)

  filter_upwards [hE] with z hz

  rw [dist_zero_right] at hz ⊢

  have hsq :
      ‖root61 m z‖^2 = ‖eta61 m z‖ := by

    have h :=
      congrFun (actual_root_square_61 m hm hc) z

    change
      root61 m z * root61 m z = eta61 m z at h

    rw [← norm_pow, pow_two, h]

  by_contra hn

  have hge : e ≤ ‖root61 m z‖ :=
    le_of_not_gt hn

  have hprod :=
    mul_nonneg
      (sub_nonneg.mpr hge)
      (show 0 ≤ ‖root61 m z‖+e by positivity)

  nlinarith only [hsq,hz,hprod]

-- Holomorphy of the actual root at the infinity cusp.
-- The only character hypothesis is the temporary
-- hypothesis of the manuscript's contradiction argument.

theorem actual_root_analytic_at_infty_61
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    AnalyticAt ℂ
      (cuspFunction 1 (root61 m)) 0 := by

  have hT :
      ModularGroup.T ∈ actualGamma0_44_R3 m := by

    apply (actualGamma0_mem_44_R3 m _).2

    simp [
      lowerLeftZero_44_R3,
      ModularGroup.T
    ]

  have hstab :
      (1 : SL2Z44_R3) *
        ModularGroup.T^(1 : ℤ) *
          (1 : SL2Z44_R3)⁻¹
      ∈ actualGamma0_44_R3 m := by
    simpa using hT

  have hper :
      Periodic
        (root61 m ∘ UpperHalfPlane.ofComplex)
        (1 : ℂ) := by

    simpa [root61,scaledRoot] using
      actual_scaled_root_periodic_55R7
        m hm hc hχ 1 1 hstab

  have hhol : MDiff (root61 m) := by

    have hs :
        scaledRoot m (1 : SL2Z44_R3) = root61 m := by
      funext z
      change
        manuscriptRoot54C1 (m^4)
          (((1 : SL2Z44_R3) • z : UpperHalfPlane) : ℂ) =
        manuscriptRoot54C1 (m^4) (z : ℂ)
      rw [one_smul]
    rw [← hs]
    exact actual_scaled_root_mdiff_55R7 m hm hc 1

  have hb : IsBoundedAtImInfty (root61 m) := by

    exact
      (actual_root_zero_at_infty_61
        m hm hc).isBigO_one ℝ

  exact analyticAt_cuspFunction_zero
    zero_lt_one hper hhol hb

-- Main endpoint:
-- the actual analytic square relation is now a
-- relation of actual Mathlib Fourier expansions.

theorem actual_fourier_square_61
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    qExpansion 1 (root61 m) *
      qExpansion 1 (root61 m) =
        qExpansion 1 (eta61 m) := by

  have ha :=
    actual_root_analytic_at_infty_61
      m hm hc hχ

  rw [
    ← UpperHalfPlane.qExpansion_mul ha ha,
    actual_root_square_61 m hm hc
  ]

end FinalProof.Fourier61
