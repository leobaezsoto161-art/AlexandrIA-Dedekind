import Dedekind.PaperI_Lemma51Invariance
import Dedekind.ActualGamma0Action44_R3
import Dedekind.EtaCharacterTopology40

/-!
DEDEKINDLAB — TEST 54 — PAPER I, LEMMA 5.2 — GENUINE SQUARE-ROOT CHARACTER

AUTHOR'S STATUS NOTE: written WITHOUT access to a Lean toolchain.  It has not
been compiled, kernel-replayed or audited by the author.

Statement (Paper I, Lemma 5.2).  N = m^4, m > 1, gcd(m,6) = 1.  There is a
holomorphic logarithm `ell` of eta on H, and with
     g_N(z) = exp((ell(N z) - ell(z))/2)
the function g_N is holomorphic, nowhere zero, g_N^2 = eta(Nz)/eta(z), and there
is a group homomorphism chi : Gamma_0(N) -> {±1} = ℤˣ with
     g_N(γ z) = chi(γ) g_N(z)    for all γ in Gamma_0(N), z in H.

Imports only certified predecessors: Test 53 (invariance, imported not
reproved), Test 44 (the actual subgroup and action), Test 40 (simple
connectivity and preconnectedness of H).  Tests 45/46 are NOT used.
No sorry, no new axioms, no hypotheses on logs / simple connectivity /
constancy / character properties.
-/

set_option maxHeartbeats 4000000

open Filter Topology
open scoped Real

namespace FinalProof
namespace Lemma52Character

/-! ## 1. A continuous logarithm of a holomorphic function is holomorphic -/

theorem differentiableOn_of_continuous_log_54
    (U : Set ℂ) (hU : IsOpen U) (f ell : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U) (hell : ContinuousOn ell U)
    (hexp : ∀ z ∈ U, Complex.exp (ell z) = f z) :
    DifferentiableOn ℂ ell U := by
  intro z0 hz0
  apply DifferentiableAt.differentiableWithinAt
  have hnhds : U ∈ 𝓝 z0 := hU.mem_nhds hz0
  have hfz0 : f z0 ≠ 0 := by
    rw [← hexp z0 hz0]; exact Complex.exp_ne_zero _
  have hfd : DifferentiableAt ℂ f z0 := hf.differentiableAt hnhds
  have hellc : ContinuousAt ell z0 := hell.continuousAt hnhds
  have hq : DifferentiableAt ℂ (fun w => f w / f z0) z0 := hfd.div_const (f z0)
  have hq1 : f z0 / f z0 = 1 := div_self hfz0
  have hslit : f z0 / f z0 ∈ Complex.slitPlane := by
    rw [hq1]; exact Complex.one_mem_slitPlane
  have hlogd : DifferentiableAt ℂ (fun w => Complex.log (f w / f z0)) z0 :=
    hq.clog hslit
  have hlogval : Complex.log (f z0 / f z0) = 0 := by rw [hq1]; simp
  have hT1 : Tendsto (fun w => ‖Complex.log (f w / f z0)‖) (𝓝 z0) (𝓝 0) := by
    have h := hlogd.continuousAt.norm.tendsto
    simpa [hlogval] using h
  have hT2 : Tendsto (fun w => ‖ell w - ell z0‖) (𝓝 z0) (𝓝 0) := by
    have h := (hellc.sub (continuousAt_const : ContinuousAt (fun _ : ℂ => ell z0) z0)).norm.tendsto
    simpa using h
  have e1 := hT1.eventually (gt_mem_nhds Real.pi_pos)
  have e2 := hT2.eventually (gt_mem_nhds Real.pi_pos)
  have e3 : ∀ᶠ w in 𝓝 z0, w ∈ U := hnhds
  have e4 : ∀ᶠ w in 𝓝 z0, f w ≠ 0 :=
    e3.mono fun w hw => by rw [← hexp w hw]; exact Complex.exp_ne_zero _
  have hev : ell =ᶠ[𝓝 z0] fun w => ell z0 + Complex.log (f w / f z0) := by
    filter_upwards [e1, e2, e3, e4] with w h1 h2 hwU hfw
    show ell w = ell z0 + Complex.log (f w / f z0)
    have hone : Complex.exp (ell w - ell z0 - Complex.log (f w / f z0)) = 1 := by
      rw [Complex.exp_sub, Complex.exp_sub, hexp w hwU, hexp z0 hz0,
        Complex.exp_log (div_ne_zero hfw hfz0)]
      exact div_self (div_ne_zero hfw hfz0)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hone
    have hnorm : ‖ell w - ell z0 - Complex.log (f w / f z0)‖ < 2 * π := by
      calc ‖ell w - ell z0 - Complex.log (f w / f z0)‖
          ≤ ‖ell w - ell z0‖ + ‖Complex.log (f w / f z0)‖ := norm_sub_le _ _
        _ < π + π := add_lt_add h2 h1
        _ = 2 * π := by ring
    have him : (ell w - ell z0 - Complex.log (f w / f z0)).im = (k : ℝ) * (2 * π) := by
      rw [hk]
      simp [Complex.mul_im]
    have habs : |(k : ℝ) * (2 * π)| < 2 * π := by
      rw [← him]
      refine lt_of_le_of_lt ?_ hnorm
      exact Complex.abs_im_le_norm _
    have hk0 : k = 0 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at habs
      have h1' : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have h2' : |k| < 1 := by exact_mod_cast h1'
      exact Int.abs_lt_one_iff.mp h2'
    subst hk0
    have h' : ell w - ell z0 - Complex.log (f w / f z0) = 0 := by
      rw [hk]; simp
    linear_combination h'
  have hlogd' : DifferentiableAt ℂ (fun w => ell z0 + Complex.log (f w / f z0)) z0 :=
    hlogd.const_add _
  exact hlogd'.congr_of_eventuallyEq hev

/-! ## 2. A holomorphic logarithm of the actual eta function on H -/

theorem eta_differentiableOn_54 : DifferentiableOn ℂ ModularForm.eta H40 := by
  intro z hz
  exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt

theorem eta_log_continuous_54 :
    ∃ ell : ℂ → ℂ, ContinuousOn ell H40 ∧
      Set.EqOn (Complex.exp ∘ ell) ModularForm.eta H40 :=
  Complex.exists_continuousOn_eqOn_exp_comp
    upper_simply_connected_40
    UpperHalfPlane.isOpen_upperHalfPlaneSet
    eta_differentiableOn_54.continuousOn
    (by
      rintro ⟨z, hz, h⟩
      exact ModularForm.eta_ne_zero hz h)

theorem eta_log_holomorphic_54 :
    ∃ ell : ℂ → ℂ, DifferentiableOn ℂ ell H40 ∧
      ∀ z ∈ H40, Complex.exp (ell z) = ModularForm.eta z := by
  obtain ⟨ell, hcont, hexp⟩ := eta_log_continuous_54
  exact ⟨ell,
    differentiableOn_of_continuous_log_54 H40 UpperHalfPlane.isOpen_upperHalfPlaneSet
      ModularForm.eta ell eta_differentiableOn_54 hcont (fun z hz => hexp hz),
    fun z hz => hexp hz⟩

/-! ## 3. The function g_N -/

/-- g_N(z) = exp((ell(N z) - ell(z))/2). -/
noncomputable def g54 (N : ℕ) (ell : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((ell ((N : ℂ) * z) - ell z) / 2)

theorem g54_ne_zero (N : ℕ) (ell : ℂ → ℂ) (z : ℂ) : g54 N ell z ≠ 0 :=
  Complex.exp_ne_zero _

theorem g54_sq (N : ℕ) (hN : 0 < N) (ell : ℂ → ℂ)
    (hexp : ∀ z ∈ H40, Complex.exp (ell z) = ModularForm.eta z) :
    ∀ z ∈ H40, g54 N ell z ^ 2 = actualEtaQuotient33 N z := by
  intro z hz
  have hNz : (N : ℂ) * z ∈ H40 := eta_positive_scale_upper_33 N z hN hz
  unfold g54 actualEtaQuotient33
  rw [← Complex.exp_nat_mul]
  have h2 : ((2 : ℕ) : ℂ) * ((ell ((N : ℂ) * z) - ell z) / 2)
      = ell ((N : ℂ) * z) - ell z := by
    push_cast; ring
  rw [h2, Complex.exp_sub, hexp _ hNz, hexp _ hz]

theorem g54_differentiableOn (N : ℕ) (hN : 0 < N) (ell : ℂ → ℂ)
    (hell : DifferentiableOn ℂ ell H40) :
    DifferentiableOn ℂ (g54 N ell) H40 := by
  have hscale : DifferentiableOn ℂ (fun w : ℂ => (N : ℂ) * w) H40 :=
    differentiableOn_id.const_mul (N : ℂ)
  have h1 : DifferentiableOn ℂ (fun w : ℂ => ell ((N : ℂ) * w)) H40 :=
    hell.comp hscale (fun w hw => eta_positive_scale_upper_33 N w hN hw)
  exact ((h1.sub hell).div_const (2 : ℂ)).cexp

/-! ## 4. The action on H: Möbius formula, continuity, preconnectedness -/

/-- Exactly the Möbius lemma used in Test 53. -/
theorem coe_action_formula_54 (A : SL2Z44_R3) (z : UpperHalfPlane) :
    ((A • z : UpperHalfPlane) : ℂ) =
      ((A.1 0 0 : ℂ) * (z : ℂ) + A.1 0 1) / ((A.1 1 0 : ℂ) * (z : ℂ) + A.1 1 1) := by
  simpa using UpperHalfPlane.coe_specialLinearGroup_apply A z

theorem action_denom_ne_zero_54 (A : SL2Z44_R3) (z : UpperHalfPlane) :
    (A.1 1 0 : ℂ) * (z : ℂ) + A.1 1 1 ≠ 0 := by
  intro he
  have e : ((A • z : UpperHalfPlane) : ℂ) = 0 := by
    rw [coe_action_formula_54, he, div_zero]
  exact (ne_of_gt (A • z).im_pos) (congrArg Complex.im e)

theorem coe_action_continuous_54 (m : ℕ) (A : ↥(actualGamma0_44_R3 m)) :
    Continuous (fun z : UpperHalfPlane =>
      ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ)) := by
  have hc : Continuous (fun z : UpperHalfPlane => (z : ℂ)) :=
    UpperHalfPlane.isEmbedding_coe.continuous
  have hform : (fun z : UpperHalfPlane =>
        ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ))
      = fun z : UpperHalfPlane =>
        ((A.1.1 0 0 : ℂ) * (z : ℂ) + A.1.1 0 1) / ((A.1.1 1 0 : ℂ) * (z : ℂ) + A.1.1 1 1) := by
    funext z
    exact coe_action_formula_54 A.1 z
  rw [hform]
  exact Continuous.div
    ((continuous_const.mul hc).add continuous_const)
    ((continuous_const.mul hc).add continuous_const)
    (fun z => action_denom_ne_zero_54 A.1 z)

theorem upperHalfPlane_univ_preconnected_54 :
    IsPreconnected (Set.univ : Set UpperHalfPlane) := by
  exact isPreconnected_univ

/-! ## 5. The ratio g(γz)/g(z) is a sign, independent of z -/

/-- Test 53 in the form used here. -/
def Invariant54 (m : ℕ) : Prop :=
  ∀ (A : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),
    actualEtaQuotient33 (m ^ 4)
        ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ) =
      actualEtaQuotient33 (m ^ 4) (z : ℂ)

theorem ratio_sq_one_54 (m : ℕ) (g : ℂ → ℂ)
    (hnz : ∀ z ∈ H40, g z ≠ 0)
    (hinv : Invariant54 m)
    (hroot : ∀ z ∈ H40, g z ^ 2 = actualEtaQuotient33 (m ^ 4) z)
    (A : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane) :
    (g ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ) / g (z : ℂ)) ^ 2 = 1 := by
  have h1 : g ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ) ^ 2 = g (z : ℂ) ^ 2 := by
    rw [hroot _ (actualGamma0Action_44_R3 m A z).coe_im_pos, hroot _ z.coe_im_pos]
    exact hinv A z
  rw [div_pow, h1]
  exact div_self (pow_ne_zero 2 (hnz _ z.coe_im_pos))

theorem ratio_constant_54 (m : ℕ) (g : ℂ → ℂ)
    (hg : ContinuousOn g H40)
    (hnz : ∀ z ∈ H40, g z ≠ 0)
    (hinv : Invariant54 m)
    (hroot : ∀ z ∈ H40, g z ^ 2 = actualEtaQuotient33 (m ^ 4) z)
    (A : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane) :
    g ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ) / g (z : ℂ)
      = g ((actualGamma0Action_44_R3 m A UpperHalfPlane.I : UpperHalfPlane) : ℂ)
          / g ((UpperHalfPlane.I : UpperHalfPlane) : ℂ) := by
  have hcoe : Continuous (fun z : UpperHalfPlane => (z : ℂ)) :=
    UpperHalfPlane.isEmbedding_coe.continuous
  have hg' : Continuous (fun z : UpperHalfPlane => g (z : ℂ)) :=
    hg.comp_continuous hcoe (fun z => z.coe_im_pos)
  have hgA : Continuous
      (fun z : UpperHalfPlane => g ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ)) :=
    hg.comp_continuous (coe_action_continuous_54 m A)
      (fun z => (actualGamma0Action_44_R3 m A z).coe_im_pos)
  have hh : Continuous (fun z : UpperHalfPlane =>
      g ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ) / g (z : ℂ)) :=
    hgA.div hg' (fun z => hnz _ z.coe_im_pos)
  have hmaps : Set.MapsTo
      (fun z : UpperHalfPlane =>
        g ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ) / g (z : ℂ))
      Set.univ ({(1 : ℂ), -1} : Set ℂ) := by
    intro z _
    have hsq := ratio_sq_one_54 m g hnz hinv hroot A z
    have hfac : (g ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ) / g (z : ℂ) - 1) *
        (g ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ) / g (z : ℂ) + 1) = 0 := by
      calc _ = (g ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ) / g (z : ℂ)) ^ 2 - 1 := by
            ring
        _ = 0 := by rw [hsq]; ring
    rcases mul_eq_zero.mp hfac with h | h
    · left
      exact sub_eq_zero.mp h
    · right
      simp only [Set.mem_singleton_iff]
      linear_combination h
  have hfin : ({(1 : ℂ), -1} : Set ℂ).Finite :=
    (Set.finite_singleton (-1 : ℂ)).insert 1
  exact upperHalfPlane_univ_preconnected_54.constant_of_mapsTo hfin.isDiscrete
    hh.continuousOn hmaps (Set.mem_univ z) (Set.mem_univ UpperHalfPlane.I)

/-! ## 6. The ratio is a monoid homomorphism with values ±1 -/

/-- The ratio at the base point i, as a homomorphism Γ₀(m⁴) → ℂ. -/
noncomputable def ratioHom_54 (m : ℕ) (g : ℂ → ℂ)
    (hnz : ∀ z ∈ H40, g z ≠ 0)
    (hconst : ∀ (A : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane),
      g ((actualGamma0Action_44_R3 m A z : UpperHalfPlane) : ℂ) / g (z : ℂ)
        = g ((actualGamma0Action_44_R3 m A UpperHalfPlane.I : UpperHalfPlane) : ℂ)
            / g ((UpperHalfPlane.I : UpperHalfPlane) : ℂ)) :
    ↥(actualGamma0_44_R3 m) →* ℂ where
  toFun A := g ((actualGamma0Action_44_R3 m A UpperHalfPlane.I : UpperHalfPlane) : ℂ)
    / g ((UpperHalfPlane.I : UpperHalfPlane) : ℂ)
  map_one' := by
    rw [actualGamma0Action_one_44_R3]
    exact div_self (hnz _ UpperHalfPlane.I.coe_im_pos)
  map_mul' := by
    intro A B
    have h1 := hconst A (actualGamma0Action_44_R3 m B UpperHalfPlane.I)
    rw [← actualGamma0Action_mul_44_R3] at h1
    have hBI : g ((actualGamma0Action_44_R3 m B UpperHalfPlane.I : UpperHalfPlane) : ℂ) ≠ 0 :=
      hnz _ (actualGamma0Action_44_R3 m B UpperHalfPlane.I).coe_im_pos
    have hI : g ((UpperHalfPlane.I : UpperHalfPlane) : ℂ) ≠ 0 :=
      hnz _ UpperHalfPlane.I.coe_im_pos
    show g ((actualGamma0Action_44_R3 m (A * B) UpperHalfPlane.I : UpperHalfPlane) : ℂ)
        / g ((UpperHalfPlane.I : UpperHalfPlane) : ℂ)
      = (g ((actualGamma0Action_44_R3 m A UpperHalfPlane.I : UpperHalfPlane) : ℂ)
          / g ((UpperHalfPlane.I : UpperHalfPlane) : ℂ))
        * (g ((actualGamma0Action_44_R3 m B UpperHalfPlane.I : UpperHalfPlane) : ℂ)
          / g ((UpperHalfPlane.I : UpperHalfPlane) : ℂ))
    rw [← h1]
    field_simp

theorem exists_sign_hom_54 {G : Type*} [Group G] (φ : G →* ℂ)
    (h : ∀ a, φ a = 1 ∨ φ a = -1) :
    ∃ χ : G →* ℤˣ, ∀ a, (((χ a : ℤˣ) : ℤ) : ℂ) = φ a := by
  classical
  let f : G → ℤˣ := fun a => if φ a = 1 then 1 else -1
  have hf : ∀ a, (((f a : ℤˣ) : ℤ) : ℂ) = φ a := by
    intro a
    by_cases ha : φ a = 1
    · simp [f, ha]
    · have hm : φ a = -1 := (h a).resolve_left ha
      simp [f, hm, show (-1 : ℂ) ≠ 1 by norm_num]
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, hf⟩
  · simp [f]
  · intro a b
    change f (a * b) = f a * f b
    apply Units.ext
    apply Int.cast_injective (α := ℂ)
    rw [Units.val_mul, Int.cast_mul, hf, hf, hf, map_mul]

/-! ## 7. Paper I, Lemma 5.2 -/

theorem paper1_lemma_5_2_54
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6) :
    -- BEGIN_STATEMENT_54
    ∃ ell : ℂ → ℂ,
      DifferentiableOn ℂ ell FinalProof.H40 ∧
      (∀ z ∈ FinalProof.H40, Complex.exp (ell z) = ModularForm.eta z) ∧
      DifferentiableOn ℂ (FinalProof.Lemma52Character.g54 (m ^ 4) ell) FinalProof.H40 ∧
      (∀ z ∈ FinalProof.H40, FinalProof.Lemma52Character.g54 (m ^ 4) ell z ≠ 0) ∧
      (∀ z ∈ FinalProof.H40,
        FinalProof.Lemma52Character.g54 (m ^ 4) ell z ^ 2
          = FinalProof.actualEtaQuotient33 (m ^ 4) z) ∧
      ∃ χ : ↥(FinalProof.actualGamma0_44_R3 m) →* ℤˣ,
        ∀ (γ : ↥(FinalProof.actualGamma0_44_R3 m)) (z : UpperHalfPlane),
          FinalProof.Lemma52Character.g54 (m ^ 4) ell
              ((FinalProof.actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ)
            = (((χ γ : ℤˣ) : ℤ) : ℂ)
              * FinalProof.Lemma52Character.g54 (m ^ 4) ell (z : ℂ)
    -- END_STATEMENT_54
    := by
  have hN : 0 < m ^ 4 := pow_pos (by omega) 4
  obtain ⟨ell, hdiff, hexp⟩ := eta_log_holomorphic_54
  have hgdiff : DifferentiableOn ℂ (g54 (m ^ 4) ell) H40 :=
    g54_differentiableOn (m ^ 4) hN ell hdiff
  have hnz : ∀ z ∈ H40, g54 (m ^ 4) ell z ≠ 0 := fun z _ => g54_ne_zero _ _ z
  have hroot : ∀ z ∈ H40, g54 (m ^ 4) ell z ^ 2 = actualEtaQuotient33 (m ^ 4) z :=
    g54_sq (m ^ 4) hN ell hexp
  have hinv : Invariant54 m := fun A z =>
    FinalProof.Lemma51Invariance.actual_eta_quotient_invariant m hm hcop A z
  have hconst := ratio_constant_54 m (g54 (m ^ 4) ell) hgdiff.continuousOn hnz hinv hroot
  have hnzI : ∀ z : UpperHalfPlane, g54 (m ^ 4) ell (z : ℂ) ≠ 0 :=
    fun z => g54_ne_zero _ _ _
  let φ := ratioHom_54 m (g54 (m ^ 4) ell) hnz hconst
  have hsign : ∀ A : ↥(actualGamma0_44_R3 m), φ A = 1 ∨ φ A = -1 := by
    intro A
    have hsq := ratio_sq_one_54 m (g54 (m ^ 4) ell) hnz hinv hroot A UpperHalfPlane.I
    have hfac : (φ A - 1) * (φ A + 1) = 0 := by
      have e : φ A ^ 2 = 1 := hsq
      linear_combination e
    rcases mul_eq_zero.mp hfac with h | h
    · left; exact sub_eq_zero.mp h
    · right; linear_combination h
  obtain ⟨χ, hχ⟩ := exists_sign_hom_54 φ hsign
  refine ⟨ell, hdiff, hexp, hgdiff, hnz, hroot, χ, ?_⟩
  intro γ z
  have h1 := hconst γ z
  have h2 : g54 (m ^ 4) ell ((actualGamma0Action_44_R3 m γ z : UpperHalfPlane) : ℂ)
      = φ γ * g54 (m ^ 4) ell (z : ℂ) := by
    exact (div_eq_iff (hnzI z)).mp h1
  rw [hχ γ]
  exact h2

end Lemma52Character
end FinalProof
