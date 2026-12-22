/-
  Formalization of Paper I (AI-assisted development).
  Module: Concordance91C.EulerFourier19          (Theorem 1.9, necessity (i): analytic half)

  STATUS: Included in the successful R19 clean-source build.
  Target: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

  PURPOSE. The general Euler/Fourier bridge for the generalized eta product
      G_r(z) = exp (∑_{δ ∣ N} r_δ · ell(δ z)),   r_δ ∈ ℚ,
  under condition (ii) only (∑ δ r_δ = 24 k). For a common denominator v with
  v r_δ = e⁺_δ − e⁻_δ (e^± ∈ ℕ) and s, t ∈ ℕ with t = s + k, the regularized root
      R(z) = q^s · G_r(z)
  is 1-periodic, holomorphic, bounded at i∞, has an analytic cusp function, and its
  actual Mathlib q-expansion satisfies the exact formal identity
      (qExpansion R)^v · ∏ D_δ^{e⁻_δ} = X^{v t} · ∏ D_δ^{e⁺_δ},
  where D_δ ∈ ℤ⟦X⟧ is the actual Taylor series of x ↦ E(x^δ), E = analyticEuler34
  (Mathlib's eta Euler product). No fractional power series is ever constructed;
  only the integral v-th power relation is used.

  REUSE.
   * Test 34 (EtaEulerAnalytic34_R1): eta = qParam24 · E(qParam1), qParam scaling.
   * Test 61C: polynomial_iterated_deriv_61C, polynomial_taylor_coeff_61C.
   * Concordance91C.Core: coeff_prod_one_sub_X_pow (low coefficients).
   * Concordance91C.NecessityLinear / GenEtaBridge: genEta_add_one, im_nat_mul_pos,
     genEta_differentiableOn.
   * Section 1 and the Taylor-integrality argument are adapted verbatim from the
     certified Historical 62B2 (PaperI_DiscriminantFourier62B2), which is NOT in the
     current ConsolidatedR3 import root. If 62B2 is installable, Section 1 can be
     replaced by that import (diskLift62 = lift19).
-/
import Concordance91C.GenEtaBridge
import Concordance91C.Core
import Dedekind.PaperI_EulerCoefficients61C

set_option maxHeartbeats 4000000

noncomputable section

open Complex UpperHalfPlane Filter Function
open scoped Real Topology MatrixGroups Manifold

namespace FinalProof.Concordance91C

open FinalProof.ExactLog

/-! ## 1. Disc lifts (adapted from certified Historical 62B2) -/

/-- A function on the unit disc, evaluated at the q-parameter of a point of ℍ. -/
def lift19 (F : ℂ → ℂ) (z : UpperHalfPlane) : ℂ :=
  F (Periodic.qParam 1 (z : ℂ))

theorem lift19_punctured (F : ℂ → ℂ) (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    cuspFunction 1 (lift19 F) x = F x := by
  let z : UpperHalfPlane :=
    ⟨Periodic.invQParam 1 x, Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hx hx0⟩
  have hz : Periodic.qParam 1 (z : ℂ) = x := Periodic.qParam_right_inv one_ne_zero hx0
  unfold UpperHalfPlane.cuspFunction
  rw [Periodic.cuspFunction_eq_of_ne_zero 1 _ hx0]
  change lift19 F (UpperHalfPlane.ofComplex (z : ℂ)) = F x
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos z.coe_im_pos]
  change F (Periodic.qParam 1 (z : ℂ)) = F x
  rw [hz]

theorem lift19_identity (F : ℂ → ℂ) (hF : ContinuousAt F 0) :
    cuspFunction 1 (lift19 F) =ᶠ[𝓝 (0 : ℂ)] F := by
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)
  have hp : cuspFunction 1 (lift19 F) =ᶠ[𝓝[≠] (0 : ℂ)] F := by
    filter_upwards [hball, self_mem_nhdsWithin] with x hx hx0
    have hnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact lift19_punctured F x hnorm (by simpa using hx0)
  have ht : Tendsto (cuspFunction 1 (lift19 F)) (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) :=
    (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' hp.symm
  have h0 : cuspFunction 1 (lift19 F) 0 = F 0 := by
    change Periodic.cuspFunction 1 (lift19 F ∘ UpperHalfPlane.ofComplex) 0 = F 0
    rw [Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    exact ht.limUnder_eq
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with x hx
  by_cases e : x = 0
  · simpa only [e] using h0
  · apply lift19_punctured F x _ e
    simpa [Metric.mem_ball, dist_zero_right] using hx

theorem lift19_analytic (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (cuspFunction 1 (lift19 F)) 0 :=
  hF.congr (lift19_identity F hF.continuousAt).symm

theorem lift19_mul (F G : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    qExpansion 1 (lift19 (fun x => F x * G x)) =
      qExpansion 1 (lift19 F) * qExpansion 1 (lift19 G) := by
  have he : lift19 (fun x => F x * G x) = lift19 F * lift19 G := by
    funext z
    rfl
  rw [he]
  exact UpperHalfPlane.qExpansion_mul (lift19_analytic F hF) (lift19_analytic G hG)

theorem lift19_pow (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (j : ℕ) :
    qExpansion 1 (lift19 (fun x => F x ^ j)) = (qExpansion 1 (lift19 F)) ^ j := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact UpperHalfPlane.qExpansion_one 1
  | succ j ih =>
    simp only [pow_succ]
    rw [lift19_mul (fun x => F x ^ j) F (hF.fun_pow j) hF, ih]

/-- Finite products of analytic disc functions. -/
theorem lift19_prod (s : Finset ℕ) (F : ℕ → ℂ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) :
    AnalyticAt ℂ (fun x => ∏ i ∈ s, F i x) 0 ∧
      qExpansion 1 (lift19 (fun x => ∏ i ∈ s, F i x)) =
        ∏ i ∈ s, qExpansion 1 (lift19 (F i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨analyticAt_const, UpperHalfPlane.qExpansion_one 1⟩
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hFa := hF a (Finset.mem_insert_self a s)
    have e : (fun x => ∏ i ∈ insert a s, F i x) = fun x => F a x * ∏ i ∈ s, F i x := by
      funext x
      rw [Finset.prod_insert ha]
    rw [e, Finset.prod_insert ha]
    exact ⟨hFa.mul h1, by rw [lift19_mul _ _ hFa h1, h2]⟩

/-- The q-expansion of a lifted polynomial is the polynomial. -/
theorem lift_poly_qExpansion19 (P : Polynomial ℂ) :
    qExpansion 1 (lift19 (fun x : ℂ => P.eval x)) = (P : PowerSeries ℂ) := by
  apply PowerSeries.ext
  intro n
  rw [qExpansion_coeff,
    Filter.EventuallyEq.iteratedDeriv_eq n (lift19_identity _ P.continuous.continuousAt),
    Polynomial.coeff_coe]
  exact FinalProof.Fourier61C.polynomial_taylor_coeff_61C P n

theorem lift_pow_qExpansion19 (j : ℕ) :
    qExpansion 1 (lift19 (fun x : ℂ => x ^ j)) = (PowerSeries.X : PowerSeries ℂ) ^ j := by
  have h := lift_poly_qExpansion19 ((Polynomial.X : Polynomial ℂ) ^ j)
  simpa using h

theorem lift_const_qExpansion19 (c : ℂ) :
    qExpansion 1 (lift19 (fun _ : ℂ => c)) = PowerSeries.C (R := ℂ) c := by
  have h := lift_poly_qExpansion19 (Polynomial.C c)
  simpa using h

/-- Cusp powers of an ℍ-function whose cusp function is analytic at 0. -/
theorem cusp_pow19 (F : UpperHalfPlane → ℂ) (hF : AnalyticAt ℂ (cuspFunction 1 F) 0) (w : ℕ) :
    AnalyticAt ℂ (cuspFunction 1 (F ^ (w + 1))) 0 ∧
      qExpansion 1 (F ^ (w + 1)) = (qExpansion 1 F) ^ (w + 1) := by
  induction w with
  | zero =>
    simp only [zero_add, pow_one]
    exact ⟨hF, True.intro⟩
  | succ w ih =>
    obtain ⟨ha, hq⟩ := ih
    rw [pow_succ F (w + 1)]
    refine ⟨?_, ?_⟩
    · rw [UpperHalfPlane.cuspFunction_mul ha.continuousAt hF.continuousAt]
      exact ha.mul hF
    · rw [UpperHalfPlane.qExpansion_mul ha hF, hq, ← pow_succ]

/-! ## 2. Taylor coefficients of locally uniform limits of integer polynomials
    (the closed-set argument of certified 62B2, stated generically) -/

theorem taylor_limit19 (F : ℂ → ℂ) (p : ℕ → Polynomial ℤ)
    (hconv : TendstoLocallyUniformlyOn
      (fun K x => ((p K).map (Int.castRingHom ℂ)).eval x) F atTop (Metric.ball (0 : ℂ) 1))
    (n : ℕ) :
    Tendsto (fun K => (((p K).coeff n : ℤ) : ℂ)) atTop
      (𝓝 (((n.factorial : ℕ) : ℂ)⁻¹ * iteratedDeriv n F 0)) := by
  have hder : ∀ j : ℕ, TendstoLocallyUniformlyOn
      (fun K => iteratedDeriv j (fun x => ((p K).map (Int.castRingHom ℂ)).eval x))
      (iteratedDeriv j F) atTop (Metric.ball (0 : ℂ) 1) := by
    intro j
    induction j with
    | zero => simpa using hconv
    | succ j ih =>
      have hd : ∀ᶠ K : ℕ in atTop, DifferentiableOn ℂ
          (iteratedDeriv j (fun x => ((p K).map (Int.castRingHom ℂ)).eval x))
          (Metric.ball (0 : ℂ) 1) := by
        apply Filter.Eventually.of_forall
        intro K
        rw [FinalProof.Fourier61C.polynomial_iterated_deriv_61C]
        exact Polynomial.differentiableOn _
      simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv hd Metric.isOpen_ball
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have lim := ((hder n).tendsto_at hz).const_mul (((n.factorial : ℕ) : ℂ)⁻¹)
  refine Tendsto.congr (fun K => ?_) lim
  rw [FinalProof.Fourier61C.polynomial_taylor_coeff_61C, Polynomial.coeff_map]
  simp

theorem taylor_int19 (F : ℂ → ℂ) (p : ℕ → Polynomial ℤ)
    (hconv : TendstoLocallyUniformlyOn
      (fun K x => ((p K).map (Int.castRingHom ℂ)).eval x) F atTop (Metric.ball (0 : ℂ) 1))
    (n : ℕ) :
    ∃ a : ℤ, (a : ℂ) = ((n.factorial : ℕ) : ℂ)⁻¹ * iteratedDeriv n F 0 :=
  IsClosed.mem_of_tendsto Complex.isClosed_range_intCast (taylor_limit19 F p hconv n)
    (Filter.Eventually.of_forall fun K => ⟨(p K).coeff n, rfl⟩)

theorem taylor_eq19 (F : ℂ → ℂ) (p : ℕ → Polynomial ℤ)
    (hconv : TendstoLocallyUniformlyOn
      (fun K x => ((p K).map (Int.castRingHom ℂ)).eval x) F atTop (Metric.ball (0 : ℂ) 1))
    (n : ℕ) (a : ℤ) (ha : ∀ᶠ K in atTop, (p K).coeff n = a) :
    ((n.factorial : ℕ) : ℂ)⁻¹ * iteratedDeriv n F 0 = a := by
  have h1 := taylor_limit19 F p hconv n
  have h2 : Tendsto (fun K => (((p K).coeff n : ℤ) : ℂ)) atTop (𝓝 (a : ℂ)) :=
    tendsto_const_nhds.congr' (ha.mono fun K hK =>
      congrArg (fun a : ℤ => (a : ℂ)) hK.symm)
  exact tendsto_nhds_unique h1 h2

/-! ## 3. The Euler factor E(x^δ) and its integral Taylor series D_δ -/

theorem euler_analytic19 : AnalyticAt ℂ analyticEuler34 0 := by
  have h : DifferentiableOn ℂ analyticEuler34 (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow
  exact h.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)

theorem euler_zero19 : analyticEuler34 0 = 1 := by
  simp [analyticEuler34]

theorem euler_base_convergence19 :
    TendstoLocallyUniformlyOn (fun K (x : ℂ) => ∏ k ∈ Finset.range K, (1 - x ^ (k + 1)))
      analyticEuler34 atTop (Metric.ball (0 : ℂ) 1) := by
  have hp : HasProdLocallyUniformlyOn (fun n (x : ℂ) => 1 - x ^ (n + 1))
      analyticEuler34 (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have h := hp.tendstoLocallyUniformlyOn_finsetRange
  simpa only [Finset.prod_fn] using h

/-- Integer polynomial approximants of E(x^δ). -/
def eulerPoly19 (δ K : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range K, (1 - Polynomial.X ^ (δ * (k + 1)))

theorem euler_scaled_convergence19 (δ : ℕ) (hδ : 1 ≤ δ) :
    TendstoLocallyUniformlyOn
      (fun K x => ((eulerPoly19 δ K).map (Int.castRingHom ℂ)).eval x)
      (fun x => analyticEuler34 (x ^ δ)) atTop (Metric.ball (0 : ℂ) 1) := by
  have hmaps : Set.MapsTo (fun x : ℂ => x ^ δ) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by omega)
  have hc : ContinuousOn (fun x : ℂ => x ^ δ) (Metric.ball (0 : ℂ) 1) :=
    (continuous_pow δ).continuousOn
  have h := euler_base_convergence19.comp (fun x : ℂ => x ^ δ) hmaps hc
  have e : (fun K x => ((eulerPoly19 δ K).map (Int.castRingHom ℂ)).eval x) =
      fun K => (fun x : ℂ => ∏ k ∈ Finset.range K, (1 - x ^ (k + 1))) ∘
        (fun x : ℂ => x ^ δ) := by
    funext K x
    simp [eulerPoly19, Polynomial.eval_prod, Polynomial.map_prod, pow_mul]
  rw [e]
  exact h

theorem euler_scaled_analytic19 (δ : ℕ) (hδ : 1 ≤ δ) :
    AnalyticAt ℂ (fun x : ℂ => analyticEuler34 (x ^ δ)) 0 := by
  have h0 : (0 : ℂ) ^ δ = 0 := zero_pow (by omega)
  have hg : AnalyticAt ℂ analyticEuler34 ((0 : ℂ) ^ δ) := by
    rw [h0]
    exact euler_analytic19
  have hp : AnalyticAt ℂ (fun x : ℂ => x ^ δ) (0 : ℂ) :=
    analyticAt_id.pow δ
  exact AnalyticAt.comp (f := fun x : ℂ => x ^ δ) (x := (0 : ℂ)) hg hp

/-- Low coefficients of the approximants: 1 − X^δ + O(X^{2δ}). -/
theorem eulerPoly19_coeffs (δ K : ℕ) (hδ : 1 ≤ δ) (hK : 1 ≤ K) :
    (eulerPoly19 δ K).coeff 0 = 1 ∧
      (∀ m, 1 ≤ m → m < δ → (eulerPoly19 δ K).coeff m = 0) ∧
      (eulerPoly19 δ K).coeff δ = -1 := by
  have hcoe : ((eulerPoly19 δ K : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ k ∈ Finset.range K, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (δ * (k + 1))) := by
    unfold eulerPoly19
    change Polynomial.coeToPowerSeries.ringHom
      (∏ k ∈ Finset.range K, (1 - Polynomial.X ^ (δ * (k + 1)))) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro k _
    simp [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X]
  obtain ⟨hlow, hj⟩ := _root_.Concordance91C.coeff_prod_one_sub_X_pow (R := ℤ)
    (Finset.range K) (fun k => δ * (k + 1)) (fun _ => 1) δ hδ
    (fun k _ => by
      show δ ≤ δ * (k + 1)
      nlinarith)
  have hfilter : (Finset.range K).filter (fun k => δ * (k + 1) = δ) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hk⟩
      by_contra hk0
      have h2 : δ * 2 ≤ δ * (k + 1) := Nat.mul_le_mul_left δ (by omega)
      rw [hk] at h2
      omega
    · rintro rfl
      exact ⟨by omega, by ring⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    unfold eulerPoly19
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_one
    intro k _
    have hk : δ * (k + 1) ≠ 0 := by positivity
    simp [hk]
  · intro m hm1 hmδ
    have h := hlow m hm1 hmδ
    rw [← Polynomial.coeff_coe, hcoe]
    simpa using h
  · rw [hfilter] at hj
    rw [← Polynomial.coeff_coe, hcoe]
    simpa using hj

theorem euler_taylor_int19 (δ : ℕ) (hδ : 1 ≤ δ) (n : ℕ) :
    ∃ a : ℤ, (a : ℂ) = ((n.factorial : ℕ) : ℂ)⁻¹ *
      iteratedDeriv n (fun x : ℂ => analyticEuler34 (x ^ δ)) 0 :=
  taylor_int19 _ (eulerPoly19 δ) (euler_scaled_convergence19 δ hδ) n

/-- D_δ: the actual (integral) Taylor series of x ↦ E(x^δ). -/
def eulerSeries19 (δ : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if h : 1 ≤ δ then Classical.choose (euler_taylor_int19 δ h n) else 0

theorem eulerSeries19_spec (δ : ℕ) (hδ : 1 ≤ δ) (n : ℕ) :
    ((PowerSeries.coeff n (eulerSeries19 δ) : ℤ) : ℂ) =
      ((n.factorial : ℕ) : ℂ)⁻¹ * iteratedDeriv n (fun x : ℂ => analyticEuler34 (x ^ δ)) 0 := by
  simp only [eulerSeries19, PowerSeries.coeff_mk, dite_eq_left hδ]
  exact Classical.choose_spec (euler_taylor_int19 δ hδ n)

/-- D_δ = 1 − X^δ + O(X^{δ+1}). -/
theorem eulerSeries19_low (δ : ℕ) (hδ : 1 ≤ δ) :
    PowerSeries.coeff 0 (eulerSeries19 δ) = 1 ∧
      (∀ m, 1 ≤ m → m < δ → PowerSeries.coeff m (eulerSeries19 δ) = 0) ∧
      PowerSeries.coeff δ (eulerSeries19 δ) = -1 := by
  have key : ∀ (n : ℕ) (a : ℤ), (∀ K, 1 ≤ K → (eulerPoly19 δ K).coeff n = a) →
      PowerSeries.coeff n (eulerSeries19 δ) = a := by
    intro n a ha
    have h1 := eulerSeries19_spec δ hδ n
    have h2 := taylor_eq19 _ (eulerPoly19 δ) (euler_scaled_convergence19 δ hδ) n a
      (Filter.eventually_atTop.2 ⟨1, ha⟩)
    exact_mod_cast h1.trans h2
  refine ⟨key 0 1 (fun K hK => (eulerPoly19_coeffs δ K hδ hK).1),
    fun m hm1 hmδ => key m 0 (fun K hK => (eulerPoly19_coeffs δ K hδ hK).2.1 m hm1 hmδ),
    key δ (-1) (fun K hK => (eulerPoly19_coeffs δ K hδ hK).2.2)⟩

theorem lift_euler_qExpansion19 (δ : ℕ) (hδ : 1 ≤ δ) :
    qExpansion 1 (lift19 (fun x : ℂ => analyticEuler34 (x ^ δ))) =
      PowerSeries.map (Int.castRingHom ℂ) (eulerSeries19 δ) := by
  apply PowerSeries.ext
  intro n
  rw [qExpansion_coeff,
    Filter.EventuallyEq.iteratedDeriv_eq n
      (lift19_identity _ (euler_scaled_analytic19 δ hδ).continuousAt),
    PowerSeries.coeff_map]
  rw [← eulerSeries19_spec δ hδ n]
  simp

/-! ## 4. Finite products of Euler factors -/

def eulerProd19 (S : Finset ℕ) (e : ℕ → ℕ) (x : ℂ) : ℂ :=
  ∏ δ ∈ S, analyticEuler34 (x ^ δ) ^ e δ

theorem eulerProd19_analytic (S : Finset ℕ) (hS : ∀ δ ∈ S, 1 ≤ δ) (e : ℕ → ℕ) :
    AnalyticAt ℂ (eulerProd19 S e) 0 :=
  (lift19_prod S (fun δ x => analyticEuler34 (x ^ δ) ^ e δ)
    (fun δ hδ => (euler_scaled_analytic19 δ (hS δ hδ)).pow (e δ))).1

theorem eulerProd19_zero (S : Finset ℕ) (hS : ∀ δ ∈ S, 1 ≤ δ) (e : ℕ → ℕ) :
    eulerProd19 S e 0 = 1 := by
  unfold eulerProd19
  apply Finset.prod_eq_one
  intro δ hδ
  have hδ0 : δ ≠ 0 := by have := hS δ hδ; omega
  rw [zero_pow hδ0, euler_zero19, one_pow]

theorem eulerProd19_ne_zero (S : Finset ℕ) (hS : ∀ δ ∈ S, 1 ≤ δ) (e : ℕ → ℕ)
    (z : UpperHalfPlane) : eulerProd19 S e (Periodic.qParam 1 (z : ℂ)) ≠ 0 := by
  unfold eulerProd19
  rw [Finset.prod_ne_zero_iff]
  intro δ hδ
  apply pow_ne_zero
  rw [← qparam_nat_scale_34 1 δ (z : ℂ)]
  exact analytic_euler_ne_zero_34 _ (im_nat_mul_pos δ (hS δ hδ) (z : ℂ) z.coe_im_pos)

theorem eulerProd19_qExpansion (S : Finset ℕ) (hS : ∀ δ ∈ S, 1 ≤ δ) (e : ℕ → ℕ) :
    qExpansion 1 (lift19 (eulerProd19 S e)) =
      PowerSeries.map (Int.castRingHom ℂ) (∏ δ ∈ S, eulerSeries19 δ ^ e δ) := by
  have h := (lift19_prod S (fun δ x => analyticEuler34 (x ^ δ) ^ e δ)
    (fun δ hδ => (euler_scaled_analytic19 δ (hS δ hδ)).pow (e δ))).2
  show qExpansion 1 (lift19 (fun x => ∏ δ ∈ S, analyticEuler34 (x ^ δ) ^ e δ)) = _
  rw [h, map_prod]
  apply Finset.prod_congr rfl
  intro δ hδ
  rw [map_pow, ← lift_euler_qExpansion19 δ (hS δ hδ)]
  exact lift19_pow _ (euler_scaled_analytic19 δ (hS δ hδ)) (e δ)

/-! ## 5. The generalized eta product: v-th power relation -/

theorem eta_scaled19 (δ : ℕ) (z : ℂ) :
    ModularForm.eta ((δ : ℂ) * z) =
      Periodic.qParam 24 z ^ δ * analyticEuler34 (Periodic.qParam 1 z ^ δ) := by
  rw [eta_eq_analytic_euler_34, qparam_nat_scale_34 24 δ z, qparam_nat_scale_34 1 δ z]

theorem prod_eta19 (S : Finset ℕ) (e : ℕ → ℕ) (z : ℂ) :
    ∏ δ ∈ S, ModularForm.eta ((δ : ℂ) * z) ^ e δ =
      Periodic.qParam 24 z ^ (∑ δ ∈ S, δ * e δ) *
        ∏ δ ∈ S, analyticEuler34 (Periodic.qParam 1 z ^ δ) ^ e δ := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro δ _
  rw [eta_scaled19, mul_pow, ← pow_mul]

/-- `G_r^v · ∏ η(δz)^{e⁻} = ∏ η(δz)^{e⁺}` from `v r_δ = e⁺_δ − e⁻_δ`. -/
theorem genEta_pow_rel19 (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ)
    (v : ℕ) (ep em : ℕ → ℕ)
    (hvr : ∀ δ ∈ N.divisors, (v : ℚ) * r δ = (ep δ : ℚ) - (em δ : ℚ))
    (z : ℂ) (hz : 0 < z.im) :
    genEta ell N r z ^ v * ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * z) ^ em δ =
      ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * z) ^ ep δ := by
  have hexp : ∀ e : ℕ → ℕ, ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * z) ^ e δ =
      Complex.exp (∑ δ ∈ N.divisors, (e δ : ℂ) * ell ((δ : ℂ) * z)) := by
    intro e
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro δ hδ
    have hδz : 0 < ((δ : ℂ) * z).im := im_nat_mul_pos δ (Nat.pos_of_mem_divisors hδ) z hz
    rw [← hl.exp_eq _ hδz, ← Complex.exp_nat_mul]
  rw [hexp em, hexp ep]
  unfold genEta
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro δ hδ
  have hq : ((v : ℚ) * r δ : ℚ) = (ep δ : ℚ) - (em δ : ℚ) := hvr δ hδ
  have hc : (v : ℂ) * (r δ : ℂ) = (ep δ : ℂ) - (em δ : ℂ) := by
    have h2 := congrArg (fun x : ℚ => (x : ℂ)) hq
    push_cast at h2
    exact h2
  linear_combination (ell ((δ : ℂ) * z)) * hc

/-- The regularized root R = q^s · G_r, in the exact shape used by Theorem 1.10. -/
def regRoot19 (ell : ℂ → ℂ) (N : ℕ) (r : ℕ → ℚ) (s : ℕ) : UpperHalfPlane → ℂ :=
  (fun z : UpperHalfPlane => Periodic.qParam 1 (z : ℂ) ^ s) * genEtaH ell N r

/-- Pointwise: `R(z)^v · ∏ E(q^δ)^{e⁻} = q^{v t} · ∏ E(q^δ)^{e⁺}`. -/
theorem regRoot_pow_rel19 (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ)
    (k : ℤ) (hk : ∑ δ ∈ N.divisors, (δ : ℚ) * r δ = 24 * k)
    (s t : ℕ) (hst : (t : ℤ) = s + k) (v : ℕ) (ep em : ℕ → ℕ)
    (hvr : ∀ δ ∈ N.divisors, (v : ℚ) * r δ = (ep δ : ℚ) - (em δ : ℚ))
    (z : UpperHalfPlane) :
    regRoot19 ell N r s z ^ v * eulerProd19 N.divisors em (Periodic.qParam 1 (z : ℂ)) =
      Periodic.qParam 1 (z : ℂ) ^ (v * t) *
        eulerProd19 N.divisors ep (Periodic.qParam 1 (z : ℂ)) := by
  have key := genEta_pow_rel19 ell hl N r v ep em hvr (z : ℂ) z.coe_im_pos
  rw [prod_eta19, prod_eta19] at key
  have hdiff : ((∑ δ ∈ N.divisors, δ * ep δ : ℕ) : ℤ) - ((∑ δ ∈ N.divisors, δ * em δ : ℕ) : ℤ)
      = (v : ℤ) * 24 * k := by
    have hQ : ((∑ δ ∈ N.divisors, δ * ep δ : ℕ) : ℚ) - ((∑ δ ∈ N.divisors, δ * em δ : ℕ) : ℚ)
        = (v : ℚ) * 24 * k := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ δ ∈ N.divisors, (δ : ℚ) * (ep δ : ℚ) - (δ : ℚ) * (em δ : ℚ) =
          (v : ℚ) * ((δ : ℚ) * r δ) := by
        intro δ hδ
        rw [← mul_sub, ← hvr δ hδ]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hk]
      ring
    exact_mod_cast hQ
  have hexp : 24 * s * v + ∑ δ ∈ N.divisors, δ * ep δ =
      ∑ δ ∈ N.divisors, δ * em δ + 24 * v * t := by
    have h : ((24 * s * v + ∑ δ ∈ N.divisors, δ * ep δ : ℕ) : ℤ) =
        ((∑ δ ∈ N.divisors, δ * em δ + 24 * v * t : ℕ) : ℤ) := by
      push_cast
      push_cast at hdiff
      linear_combination hdiff - 24 * (v : ℤ) * hst
    exact_mod_cast h
  have hq : Periodic.qParam 1 (z : ℂ) = Periodic.qParam 24 (z : ℂ) ^ 24 :=
    (qparam24_pow24_34 (z : ℂ)).symm
  have hQ0 : Periodic.qParam 24 (z : ℂ) ≠ 0 := Periodic.qParam_ne_zero _
  unfold regRoot19 eulerProd19
  simp only [Pi.mul_apply, genEtaH]
  rw [hq] at key ⊢
  generalize Periodic.qParam 24 (z : ℂ) = Q at key hQ0 ⊢
  generalize ∑ δ ∈ N.divisors, δ * em δ = am at key hexp
  generalize ∑ δ ∈ N.divisors, δ * ep δ = ap at key hexp
  generalize genEta ell N r (z : ℂ) = G at key ⊢
  generalize ∏ δ ∈ N.divisors, analyticEuler34 ((Q ^ 24) ^ δ) ^ em δ = Pm at key ⊢
  generalize ∏ δ ∈ N.divisors, analyticEuler34 ((Q ^ 24) ^ δ) ^ ep δ = Pp at key ⊢
  -- key : G ^ v * (Q ^ am * Pm) = Q ^ ap * Pp ;  hexp : 24 s v + ap = am + 24 v t
  apply mul_left_cancel₀ (pow_ne_zero am hQ0)
  calc Q ^ am * (((Q ^ 24) ^ s * G) ^ v * Pm)
      = Q ^ (24 * s * v) * (G ^ v * (Q ^ am * Pm)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring
    _ = Q ^ (24 * s * v) * (Q ^ ap * Pp) := by rw [key]
    _ = Q ^ (24 * s * v + ap) * Pp := by rw [pow_add]; ring
    _ = Q ^ (am + 24 * v * t) * Pp := by rw [hexp]
    _ = Q ^ am * ((Q ^ 24) ^ (v * t) * Pp) := by
        rw [pow_add, ← pow_mul]
        ring

/-! ## 6. Periodicity, holomorphy, boundedness, analytic cusp function -/

theorem qParam_add_one19 (z : ℂ) : Periodic.qParam 1 (z + 1) = Periodic.qParam 1 z := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one, Complex.exp_add,
    Complex.exp_two_pi_mul_I]

theorem genEta_periodic19 (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ)
    (k : ℤ) (hk : ∑ δ ∈ N.divisors, (δ : ℚ) * r δ = 24 * k) (z : ℂ) (hz : 0 < z.im) :
    genEta ell N r (z + 1) = genEta ell N r z := by
  rw [genEta_add_one ell hl N r z hz, hk]
  have h1 : Complex.exp ((π : ℂ) * Complex.I * (((24 * (k : ℚ) : ℚ)) : ℂ) / 12) = 1 := by
    rw [show (π : ℂ) * Complex.I * (((24 * (k : ℚ) : ℚ)) : ℂ) / 12 = (k : ℂ) * (2 * π * Complex.I) by
      push_cast
      ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [h1, one_mul]

theorem regRoot19_periodic (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ)
    (k : ℤ) (hk : ∑ δ ∈ N.divisors, (δ : ℚ) * r δ = 24 * k) (s : ℕ) :
    Periodic (regRoot19 ell N r s ∘ UpperHalfPlane.ofComplex) ((1 : ℝ) : ℂ) := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro z
  have hz := z.coe_im_pos
  simp only [regRoot19, Pi.mul_apply, genEtaH, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  rw [add_comm (1 : ℂ) (z : ℂ), qParam_add_one19, genEta_periodic19 ell hl N r k hk _ hz]

theorem regRoot19_mdiff (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ) (s : ℕ) :
    MDiff (regRoot19 ell N r s) := by
  intro z
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  have hq : DifferentiableAt ℂ (fun w : ℂ => Periodic.qParam 1 w ^ s) (z : ℂ) :=
    ((Periodic.differentiable_qParam (h := 1) : Differentiable ℂ (Periodic.qParam 1))
      (z : ℂ)).pow s
  have hg := (genEta_differentiableOn ell hl N r (z : ℂ) z.coe_im_pos).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos)
  apply (hq.mul hg).congr_of_eventuallyEq
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with x hx
  simp [regRoot19, genEtaH, UpperHalfPlane.ofComplex_apply_of_im_pos hx]

theorem regRoot19_bounded (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ)
    (k : ℤ) (hk : ∑ δ ∈ N.divisors, (δ : ℚ) * r δ = 24 * k)
    (s t : ℕ) (hst : (t : ℤ) = s + k) (v : ℕ) (hv : 0 < v) (ep em : ℕ → ℕ)
    (hvr : ∀ δ ∈ N.divisors, (v : ℚ) * r δ = (ep δ : ℚ) - (em δ : ℚ)) :
    IsBoundedAtImInfty (regRoot19 ell N r s) := by
  have hS : ∀ δ ∈ N.divisors, 1 ≤ δ := fun δ hδ => Nat.pos_of_mem_divisors hδ
  let F : ℂ → ℂ := fun x =>
    x ^ (v * t) * eulerProd19 N.divisors ep x / eulerProd19 N.divisors em x
  have hFc : ContinuousAt F 0 := by
    have h1 := (eulerProd19_analytic N.divisors hS ep).continuousAt
    have h2 := (eulerProd19_analytic N.divisors hS em).continuousAt
    have h0 : eulerProd19 N.divisors em 0 ≠ 0 := by
      rw [eulerProd19_zero N.divisors hS em]
      exact one_ne_zero
    exact ((continuous_pow (v * t)).continuousAt.mul h1).div h2 h0
  have hT : Tendsto (fun z : UpperHalfPlane => F (Periodic.qParam 1 (z : ℂ))) atImInfty
      (𝓝 (F 0)) :=
    hFc.tendsto.comp (qParam_tendsto_atImInfty zero_lt_one)
  have hpow : (regRoot19 ell N r s) ^ v =
      fun z : UpperHalfPlane => F (Periodic.qParam 1 (z : ℂ)) := by
    funext z
    have h := regRoot_pow_rel19 ell hl N r k hk s t hst v ep em hvr z
    have hne := eulerProd19_ne_zero N.divisors hS em z
    show regRoot19 ell N r s z ^ v =
      Periodic.qParam 1 (z : ℂ) ^ (v * t) *
        eulerProd19 N.divisors ep (Periodic.qParam 1 (z : ℂ)) /
          eulerProd19 N.divisors em (Periodic.qParam 1 (z : ℂ))
    rw [eq_div_iff hne]
    exact h
  have hb : BoundedAtFilter atImInfty ((regRoot19 ell N r s) ^ v) := by
    rw [hpow]
    exact hT.isBigO_one ℝ
  change (regRoot19 ell N r s) =O[atImInfty] (1 : UpperHalfPlane → ℝ)
  apply Asymptotics.IsBigO.of_pow (n := v) hv.ne'
  rw [one_pow]
  exact hb

theorem regRoot19_analytic (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ)
    (k : ℤ) (hk : ∑ δ ∈ N.divisors, (δ : ℚ) * r δ = 24 * k)
    (s t : ℕ) (hst : (t : ℤ) = s + k) (v : ℕ) (hv : 0 < v) (ep em : ℕ → ℕ)
    (hvr : ∀ δ ∈ N.divisors, (v : ℚ) * r δ = (ep δ : ℚ) - (em δ : ℚ)) :
    AnalyticAt ℂ (cuspFunction 1 (regRoot19 ell N r s)) 0 :=
  analyticAt_cuspFunction_zero zero_lt_one (regRoot19_periodic ell hl N r k hk s)
    (regRoot19_mdiff ell hl N r s)
    (regRoot19_bounded ell hl N r k hk s t hst v hv ep em hvr)

/-! ## 7. MAIN ENDPOINT: the exact Fourier relation -/

/-- **General Euler/Fourier bridge (Theorem 1.9 (i), analytic half).**
    `(qExpansion R)^v · ∏ D_δ^{e⁻_δ} = X^{v t} · ∏ D_δ^{e⁺_δ}`, with `D_δ` integral. -/
theorem fourier_relation19 (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ)
    (k : ℤ) (hk : ∑ δ ∈ N.divisors, (δ : ℚ) * r δ = 24 * k)
    (s t : ℕ) (hst : (t : ℤ) = s + k) (v : ℕ) (hv : 0 < v) (ep em : ℕ → ℕ)
    (hvr : ∀ δ ∈ N.divisors, (v : ℚ) * r δ = (ep δ : ℚ) - (em δ : ℚ)) :
    (qExpansion 1 (regRoot19 ell N r s)) ^ v *
        PowerSeries.map (Int.castRingHom ℂ) (∏ δ ∈ N.divisors, eulerSeries19 δ ^ em δ) =
      (PowerSeries.X : PowerSeries ℂ) ^ (v * t) *
        PowerSeries.map (Int.castRingHom ℂ) (∏ δ ∈ N.divisors, eulerSeries19 δ ^ ep δ) := by
  have hS : ∀ δ ∈ N.divisors, 1 ≤ δ := fun δ hδ => Nat.pos_of_mem_divisors hδ
  have hR := regRoot19_analytic ell hl N r k hk s t hst v hv ep em hvr
  have hfun : regRoot19 ell N r s ^ v * lift19 (eulerProd19 N.divisors em) =
      lift19 (fun x => x ^ (v * t) * eulerProd19 N.divisors ep x) := by
    funext z
    exact regRoot_pow_rel19 ell hl N r k hk s t hst v ep em hvr z
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  obtain ⟨hRa, hRq⟩ := cusp_pow19 _ hR w
  have hL := congrArg (qExpansion 1) hfun
  have hpowA : AnalyticAt ℂ (fun x : ℂ => x ^ ((w + 1) * t)) 0 := analyticAt_id.pow _
  rw [UpperHalfPlane.qExpansion_mul hRa
      (lift19_analytic _ (eulerProd19_analytic N.divisors hS em)), hRq,
    lift19_mul (fun x : ℂ => x ^ ((w + 1) * t)) (eulerProd19 N.divisors ep) hpowA
      (eulerProd19_analytic N.divisors hS ep),
    lift_pow_qExpansion19, eulerProd19_qExpansion N.divisors hS em,
    eulerProd19_qExpansion N.divisors hS ep] at hL
  exact hL

#print axioms fourier_relation19
#print axioms eulerSeries19_low
#print axioms regRoot19_analytic

end FinalProof.Concordance91C
