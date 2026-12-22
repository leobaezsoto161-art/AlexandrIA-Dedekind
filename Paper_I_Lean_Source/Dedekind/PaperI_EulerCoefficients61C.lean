
import Dedekind.PaperI_ActualFourier61
import Dedekind.EtaFourierShift32
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Ring.GeomSum

set_option maxHeartbeats 6000000

noncomputable section

namespace FinalProof.Fourier61C

open FinalProof
open Filter Function Set
open scoped Topology Polynomial

-- Actual finite geometric factors.

def geo61C (N k : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, (x^(k+1))^j

def geoTail61C (N k : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (N-1), (x^(k+1))^(j+1)

def geoProduct61C (N : ℕ) (x : ℂ) : ℂ :=
  ∏' k : ℕ, geo61C N k x

theorem geo_one_add_61C
    (N k : ℕ) (hN : 0 < N) (x : ℂ) :
    geo61C N k x = 1 + geoTail61C N k x := by

  unfold geo61C geoTail61C

  conv_lhs =>
    rw [show N = (N-1)+1 by omega]

  rw [Finset.sum_range_succ']

  simp [add_comm]

theorem geo_tail_bound_61C
    (N k : ℕ)
    (x : ℂ) (r : ℝ)
    (hx : ‖x‖ ≤ r)
    (hr : r < 1) :
    ‖geoTail61C N k x‖ ≤
      ((N-1 : ℕ) : ℝ) * r^(k+1) := by

  have hx1 : ‖x‖ ≤ 1 := hx.trans hr.le

  have hp :
      ‖x‖^(k+1) ≤ 1 :=
    pow_le_one₀ (norm_nonneg x) hx1

  unfold geoTail61C

  calc

    ‖∑ j ∈ Finset.range (N-1),
        (x^(k+1))^(j+1)‖
      ≤ ∑ j ∈ Finset.range (N-1),
          ‖(x^(k+1))^(j+1)‖ :=
      norm_sum_le _ _

    _ ≤ ∑ j ∈ Finset.range (N-1),
          r^(k+1) := by

      apply Finset.sum_le_sum

      intro j hj

      simp only [norm_pow]

      calc

        (‖x‖^(k+1))^(j+1) =
            (‖x‖^(k+1))^j *
              ‖x‖^(k+1) := by rw [pow_succ]

        _ ≤ 1 * ‖x‖^(k+1) := by

          exact mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by positivity) hp)
            (by positivity)

        _ ≤ r^(k+1) := by

          rw [one_mul]

          exact pow_le_pow_left₀
            (norm_nonneg x) hx _

    _ = _ := by simp [nsmul_eq_mul]

-- Locally uniform convergence:
-- adapt the existing Mathlib eta convergence argument
-- to the finite geometric factors.

theorem geometric_product_convergence_61C
    (N : ℕ) (hN : 1 < N) :
    HasProdLocallyUniformlyOn
      (geo61C N)
      (geoProduct61C N)
      (Metric.ball (0 : ℂ) 1) := by

  have hn : 0 < N := by omega

  unfold geoProduct61C

  have hgeo :
      geo61C N =
        (fun k x => 1 + geoTail61C N k x) := by
    funext k x
    exact geo_one_add_61C N k hn x

  rw [hgeo]

  apply hasProdLocallyUniformlyOn_of_forall_compact
    Metric.isOpen_ball

  intro K hK hcK

  rcases K.eq_empty_or_nonempty with hE | hNE

  · simpa [
      hasProdUniformlyOn_iff_tendstoUniformlyOn,
      hE
    ] using tendstoUniformlyOn_empty

  · obtain ⟨x₀, hx₀, _, HB⟩ :=
      hcK.exists_sSup_image_eq_and_ge hNE
        (show ContinuousOn
          (fun x : ℂ => ‖x‖) K by fun_prop)

    have hr : ‖x₀‖ < 1 := by

      simpa [Metric.mem_ball,dist_zero_right]
        using hK hx₀

    have hs :
        Summable (fun k : ℕ =>
          ((N-1 : ℕ) : ℝ)*‖x₀‖^(k+1)) :=

      ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one
          (norm_nonneg x₀) hr)).mul_left _

    refine Summable.hasProdUniformlyOn_nat_one_add
      (f := geoTail61C N) hcK hs
      (Filter.Eventually.of_forall fun k x hx => ?_)
      (fun k => ?_)

    · exact geo_tail_bound_61C
        N k x ‖x₀‖ (HB x hx) hr

    · unfold geoTail61C
      fun_prop

-- Identify the limit with the actual analytic Euler ratio.

theorem geo_product_mul_euler_61C
    (N : ℕ)
    (hN : 1 < N)
    (x : ℂ)
    (hx : ‖x‖ < 1) :
    geoProduct61C N x * analyticEuler34 x =
      analyticEuler34 (x^N) := by

  have hb : x ∈ Metric.ball (0 : ℂ) 1 := by

    simpa [Metric.mem_ball,dist_zero_right] using hx

  have hG :=
    (geometric_product_convergence_61C N hN).hasProd hb

  have hE :
      HasProd
        (fun k : ℕ => 1-x^(k+1))
        (analyticEuler34 x) := by

    exact
      (ModularForm.multipliable_one_sub_pow hx).hasProd

  have hxN : ‖x^N‖ < 1 := by

    rw [norm_pow]

    exact pow_lt_one₀
      (norm_nonneg x) hx (by omega)

  have hEN :
      HasProd
        (fun k : ℕ => 1-(x^N)^(k+1))
        (analyticEuler34 (x^N)) := by

    exact
      (ModularForm.multipliable_one_sub_pow hxN).hasProd

  have hFactor (k : ℕ) :
      geo61C N k x * (1-x^(k+1)) =
        1-(x^N)^(k+1) := by

    unfold geo61C

    rw [geom_sum_mul_neg]

    congr 1

    rw [← pow_mul,← pow_mul,Nat.mul_comm]

  have hp :
      HasProd
        (fun k : ℕ =>
          geo61C N k x * (1-x^(k+1)))
        (geoProduct61C N x * analyticEuler34 x) := by

    simpa only [Pi.mul_apply] using hG.mul hE

  simp_rw [hFactor] at hp

  exact tendsto_nhds_unique hp hEN

theorem actual_euler_ratio_61C
    (N : ℕ)
    (hN : 1 < N)
    (x : ℂ)
    (hx : ‖x‖ < 1)
    (hne : analyticEuler34 x ≠ 0) :
    geoProduct61C N x =
      analyticEuler34 (x^N) / analyticEuler34 x := by

  apply (eq_div_iff hne).mpr

  exact geo_product_mul_euler_61C N hN x hx

-- Construct the actual finite complex polynomials.
-- Their coefficients will be compared with Test 28.

def polyFactor61C (N k : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range N,
    (Polynomial.X^(k+1))^j

def polyPartial61C (N K : ℕ) : Polynomial ℂ :=
  ∏ k ∈ Finset.range K, polyFactor61C N k

def polyShift61C (N K L : ℕ) : Polynomial ℂ :=
  Polynomial.X^L * polyPartial61C N K

theorem poly_factor_eval_61C
    (N k : ℕ) (x : ℂ) :
    (polyFactor61C N k).eval x =
      geo61C N k x := by

  unfold polyFactor61C geo61C
  change
    Polynomial.evalRingHom x
      (∑ j ∈ Finset.range N,
        (Polynomial.X^(k+1))^j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp

theorem poly_partial_eval_61C
    (N K : ℕ) (x : ℂ) :
    (polyPartial61C N K).eval x =
      ∏ k ∈ Finset.range K, geo61C N k x := by

  unfold polyPartial61C

  change
    Polynomial.evalRingHom x
      (∏ k ∈ Finset.range K, polyFactor61C N k)
      = _

  rw [map_prod]

  apply Finset.prod_congr rfl

  intro k hk

  exact poly_factor_eval_61C N k x

-- Exact agreement between each polynomial factor
-- and the inherited integer formal factor.

theorem polynomial_factor_formal_61C
    (N k : ℕ) :
    (polyFactor61C N k : PowerSeries ℂ) =
      PowerSeries.map
        (Int.castRingHom ℂ)
        (etaFactor28 N k) := by

  apply PowerSeries.ext

  intro n

  rw [
    Polynomial.coeff_coe,
    PowerSeries.coeff_map
  ]

  unfold polyFactor61C etaFactor28

  rw [Polynomial.finsetSum_coeff,
    PowerSeries.coeff_mk]

  simp_rw [← pow_mul,Polynomial.coeff_X_pow]

  have hk : 0 < k+1 := by omega

  have hquot (j : ℕ) :
      ((k+1)*j)/(k+1) = j := by

    first
    | exact Nat.mul_div_cancel_left j hk
  have hrem (j : ℕ) :
      ((k+1)*j)%(k+1) = 0 := by

    simp [Nat.mul_comm]

  by_cases h :
      n%(k+1)=0 ∧ n/(k+1)<N

  · have he :
        (k+1)*(n/(k+1)) = n := by

      have H := Nat.div_add_mod n (k+1)

      rw [h.1,add_zero] at H

      first
      | exact H
    rw [ite_eq_left h]

    simp only [map_one]

    rw [Finset.sum_eq_single (n/(k+1))]

    · simp [he]

    · intro j hj hne

      have hh : (k+1)*j ≠ n := by

        intro e

        apply hne

        have H := congrArg
          (fun v : ℕ => v/(k+1)) e

        simpa [hquot] using H

      simp [Ne.symm hh]

    · intro hn

      exact
        (hn (Finset.mem_range.mpr h.2)).elim

  · rw [ite_eq_right h]

    simp only [map_zero]

    apply Finset.sum_eq_zero

    intro j hj

    have hh : (k+1)*j ≠ n := by

      intro e

      apply h

      rw [← e,hquot,hrem]

      exact ⟨rfl,Finset.mem_range.mp hj⟩

    simp [Ne.symm hh]

theorem polynomial_partial_formal_61C
    (N K : ℕ) :
    (polyPartial61C N K : PowerSeries ℂ) =
      PowerSeries.map
        (Int.castRingHom ℂ)
        (etaPartial28 N K) := by

  unfold polyPartial61C etaPartial28

  change
    Polynomial.coeToPowerSeries.ringHom
      (∏ k ∈ Finset.range K, polyFactor61C N k) =
      _

  rw [map_prod,map_prod]

  apply Finset.prod_congr rfl

  intro k hk

  exact polynomial_factor_formal_61C N k

theorem polynomial_shift_formal_61C
    (N K L : ℕ) :
    (polyShift61C N K L : PowerSeries ℂ) =
      PowerSeries.map
        (Int.castRingHom ℂ)
        ((PowerSeries.X : PowerSeries ℤ)^L *
          etaPartial28 N K) := by

  simp [
    polyShift61C,
    polynomial_partial_formal_61C
  ]

-- Algebraic derivatives of the polynomials agree
-- with their analytic iterated derivatives.

theorem polynomial_iterated_deriv_61C
    (P : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun x : ℂ => P.eval x) =
      fun x => (Polynomial.derivative^[n] P).eval x := by

  induction n generalizing P with

  | zero =>
      simp

  | succ n ih =>

      rw [iteratedDeriv_succ']

      have hd :
          deriv (fun x : ℂ => P.eval x) =
            fun x => P.derivative.eval x := by

        funext x

        exact P.deriv

      rw [hd,ih]

      simp [Function.iterate_succ_apply]

theorem polynomial_taylor_coeff_61C
    (P : Polynomial ℂ) (n : ℕ) :
    ((n.factorial : ℕ) : ℂ)⁻¹ *
      iteratedDeriv n
        (fun x : ℂ => P.eval x) 0 =
          P.coeff n := by

  rw [polynomial_iterated_deriv_61C]
  change
    ((n.factorial : ℕ) : ℂ)⁻¹ *
      ((Polynomial.derivative^[n] P).eval 0) =
        P.coeff n
  rw [← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative]

  simp only [
    zero_add,
    Nat.descFactorial_self,
    nsmul_eq_mul
  ]

  have hn :
      ((n.factorial : ℕ) : ℂ) ≠ 0 := by

    exact_mod_cast Nat.factorial_ne_zero n

  field_simp

-- Include the integral leading Fourier power
-- in the locally uniform convergence statement.

theorem shifted_polynomial_convergence_61C
    (N L : ℕ) (hN : 1 < N) :
    TendstoLocallyUniformlyOn
      (fun K x => (polyShift61C N K L).eval x)
      (fun x => x^L * geoProduct61C N x)
      atTop
      (Metric.ball (0 : ℂ) 1) := by

  have h :=
    (geometric_product_convergence_61C
      N hN).tendstoLocallyUniformlyOn_finsetRange

  rw [
    tendstoLocallyUniformlyOn_iff_forall_isCompact
      Metric.isOpen_ball
  ] at h ⊢

  intro K hK hKC

  have hU := h K hK hKC

  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢

  intro e he

  filter_upwards [hU e he] with j hj x hx

  have hx1 : ‖x‖ ≤ 1 := by

    have H : ‖x‖ < 1 := by

      simpa [Metric.mem_ball,dist_zero_right]
        using hK hx

    exact H.le

  have hp : ‖x^L‖ ≤ 1 := by

    rw [norm_pow]

    exact pow_le_one₀ (norm_nonneg x) hx1

  have ev :
      (polyShift61C N j L).eval x =
        x^L *
          ∏ k ∈ Finset.range j, geo61C N k x := by

    simp [
      polyShift61C,
      poly_partial_eval_61C
    ]

  rw [dist_comm,ev,dist_eq_norm,← mul_sub,norm_mul]

  have hh := hj x hx

  rw [dist_comm,dist_eq_norm] at hh

  exact
    (mul_le_of_le_one_left
      (norm_nonneg _) hp).trans_lt hh

-- Every derivative of the polynomial sequence converges.
-- This uses the existing complex Weierstrass theorem.

theorem shifted_derivative_convergence_61C
    (N L n : ℕ) (hN : 1 < N) :
    TendstoLocallyUniformlyOn
      (fun K =>
        iteratedDeriv n
          (fun x => (polyShift61C N K L).eval x))
      (iteratedDeriv n
        (fun x => x^L * geoProduct61C N x))
      atTop
      (Metric.ball (0 : ℂ) 1) := by

  induction n with

  | zero =>

      simpa using
        shifted_polynomial_convergence_61C N L hN

  | succ n ih =>

      have hd :
          ∀ᶠ K : ℕ in atTop,
            DifferentiableOn ℂ
              (iteratedDeriv n
                (fun x =>
                  (polyShift61C N K L).eval x))
              (Metric.ball (0 : ℂ) 1) := by

        apply Filter.Eventually.of_forall

        intro K

        rw [polynomial_iterated_deriv_61C]

        exact Polynomial.differentiableOn _

      simpa only [
        iteratedDeriv_succ,
        Function.comp_def
      ] using ih.deriv hd Metric.isOpen_ball

-- Main endpoint of the first module:
-- actual analytic Taylor coefficients equal the
-- stabilized inherited formal Euler coefficients.

theorem analytic_formal_coefficients_61C
    (N L n : ℕ) (hN : 1 < N) :
    ((n.factorial : ℕ) : ℂ)⁻¹ *
      iteratedDeriv n
        (fun x => x^L * geoProduct61C N x) 0 =
      PowerSeries.coeff n
        (PowerSeries.map
          (Int.castRingHom ℂ)
          ((PowerSeries.X : PowerSeries ℤ)^L *
            etaDiagonal28 N)) := by

  let A : ℂ :=
    PowerSeries.coeff n
      (PowerSeries.map
        (Int.castRingHom ℂ)
        ((PowerSeries.X : PowerSeries ℤ)^L *
          etaDiagonal28 N))

  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    Metric.mem_ball_self zero_lt_one

  have lim :=
    (shifted_derivative_convergence_61C
      N L n hN).tendsto_at hz

  have lim' := lim.const_mul
    (((n.factorial : ℕ) : ℂ)⁻¹)

  have ev :
      ∀ᶠ K : ℕ in atTop,
        ((n.factorial : ℕ) : ℂ)⁻¹ *
          iteratedDeriv n
            (fun x =>
              (polyShift61C N K L).eval x) 0 =
            A := by

    apply eventually_atTop.mpr

    refine ⟨n+1,?_⟩

    intro K hK

    rw [polynomial_taylor_coeff_61C]

    have H := congrArg
      (PowerSeries.coeff n)
      (polynomial_shift_formal_61C N K L)

    rw [Polynomial.coeff_coe] at H

    rw [H]

    dsimp [A]

    simp only [
      PowerSeries.coeff_X_pow_mul'
    ]

    split_ifs with hn

    · rw [
        etaPartial28_eq_diagonal_coeff_29
          N (n-L) K hN (by omega)
      ]

    · rfl

  have limConst :
      Tendsto
        (fun K : ℕ =>
          ((n.factorial : ℕ) : ℂ)⁻¹ *
            iteratedDeriv n
              (fun x =>
                (polyShift61C N K L).eval x) 0)
        atTop (𝓝 A) := by

    exact tendsto_const_nhds.congr'
      (ev.mono fun K h => h.symm)

  exact tendsto_nhds_unique lim' limConst

end FinalProof.Fourier61C
