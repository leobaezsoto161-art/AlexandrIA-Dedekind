import Dedekind.EtaTranslation48
import Dedekind.EtaLTransformation49
import Dedekind.EtaCharacterTopology40

/-!
MODULE E — EXACT LOGARITHMIC TRANSFORMATIONS OF ETA (T, S, L).

For ANY holomorphic logarithm `ell` of eta on H (such as Test 54's), with
L56 w := (1/2) Log(w / i)  (principal Log; w/i lies in the right half-plane):

  eta_log_T_56 :  ell (z+1)     = ell z + pi*i/12
  eta_log_S_56 :  ell (-1/z)    = ell z + L56 z
  eta_log_L_56 :  ell (z/(z+1)) = ell z + L56 (z+1) + pi*i/6

These are EXACT: no 2*pi*i*k branch integer.  Differences ell(Az) - ell(z) do
not depend on the additive constant of ell, so the statements hold for every
holomorphic log of eta.

How the integers are pinned down (no series needed):
  * h := ell(-1/z) - ell z - L56 z is holomorphic with exp h = 1, hence
    constant; at z = i it equals 0.                             (S)
  * ell(z+1) - ell z - pi*i/12 is likewise constant; evaluating the relation
    ST rho = rho at the fixed point rho = e^{2 pi i/3} together with (S)
    shows the constant is 0, because L56(rho+1) = -pi*i/12.      (T)
  * L = S T^{-1} S^{-1} and two Log-additivity facts on right half-planes.

STATUS: Included in the successful R19 clean-source build.
Assumes Modules A, B compiled as Dedekind.EtaTranslation48 / EtaLTransformation49.
-/

set_option maxHeartbeats 4000000

open Filter Topology
open scoped Real

namespace FinalProof
namespace ExactLog

/-- A holomorphic logarithm of eta on H. -/
structure IsEtaLog (ell : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ell H40
  exp_eq : ∀ z ∈ H40, Complex.exp (ell z) = ModularForm.eta z

/-- L56 w = (1/2) Log (w / i). -/
noncomputable def L56 (w : ℂ) : ℂ := Complex.log (w / Complex.I) / 2

/-! ## 0. Elementary facts about H and Log -/

theorem add_one_mem_56 (w : ℂ) (hw : w ∈ H40) : w + 1 ∈ H40 := by
  have h : 0 < w.im := hw
  show 0 < (w + 1).im
  simpa using h

theorem neg_inv_im_pos_56 (z : ℂ) (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have h1 : (-1 / z) = -(z⁻¹) := by rw [neg_div, one_div]
  rw [h1, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

theorem neg_inv_mem_56 (z : ℂ) (hz : z ∈ H40) : (-1 / z) ∈ H40 := by
  have h : 0 < z.im := hz
  exact neg_inv_im_pos_56 z h

theorem neg_inv_differentiableOn_56 : DifferentiableOn ℂ (fun w : ℂ => -1 / w) H40 := by
  intro w hw
  have hw' : 0 < w.im := hw
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw'; simp at hw'
  exact ((differentiableAt_const (-1 : ℂ)).div differentiableAt_id hw0).differentiableWithinAt

theorem div_I_re_pos_56 (w : ℂ) (hw : 0 < w.im) : 0 < (w / Complex.I).re := by
  have h : (w / Complex.I).re = w.im := by
    simp
  rw [h]; exact hw

theorem arg_bounds_rhp_56 (x : ℂ) (hx : 0 < x.re) :
    -(π / 2) < Complex.arg x ∧ Complex.arg x < π / 2 := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  exact abs_lt.mp h

theorem log_mul_of_arg_56 (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : -π < Complex.arg x + Complex.arg y) (h2 : Complex.arg x + Complex.arg y ≤ π) :
    Complex.log (x * y) = Complex.log x + Complex.log y := by
  exact (Complex.log_mul_eq_add_log_iff hx hy).mpr ⟨h1, h2⟩

theorem sqrt_ne_zero_56 (w : ℂ) (hw : w ≠ 0) : Complex.sqrt w ≠ 0 := by
  rw [sqrt_eq_exp_48 w hw]; exact Complex.exp_ne_zero _

/-- (sqrt I)^-1 * sqrt z = exp (L56 z) for z in H. -/
theorem sqrtI_inv_mul_sqrt_56 (z : ℂ) (hz : 0 < z.im) :
    (Complex.sqrt Complex.I)⁻¹ * Complex.sqrt z = Complex.exp (L56 z) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hre := div_I_re_pos_56 z hz
  have hx0 : z / Complex.I ≠ 0 := by intro h; rw [h] at hre; simp at hre
  obtain ⟨hb1, hb2⟩ := arg_bounds_rhp_56 (z / Complex.I) hre
  have hlog : Complex.log z = Complex.log (z / Complex.I) + Complex.log Complex.I := by
    have h := log_mul_of_arg_56 (z / Complex.I) Complex.I hx0 Complex.I_ne_zero
      (by rw [Complex.arg_I]; linarith [Real.pi_pos])
      (by rw [Complex.arg_I]; linarith [Real.pi_pos])
    have e : z / Complex.I * Complex.I = z := by field_simp
    rw [e] at h
    exact h
  rw [sqrt_eq_exp_48 _ Complex.I_ne_zero, sqrt_eq_exp_48 _ hz0, ← Complex.exp_neg,
    ← Complex.exp_add]
  unfold L56
  congr 1
  rw [hlog]
  ring

theorem L56_differentiableOn_56 : DifferentiableOn ℂ L56 H40 := by
  intro w hw
  have hw' : 0 < w.im := hw
  have hre : 0 < (w / Complex.I).re := div_I_re_pos_56 w hw'
  have hslit : (w / Complex.I) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have h1 : DifferentiableAt ℂ (fun x : ℂ => x / Complex.I) w :=
    differentiableAt_id.div_const _
  exact ((h1.clog hslit).div_const 2).differentiableWithinAt

/-! ## 1. A holomorphic function with exp = 1 is constant on H -/

theorem const_of_exp_eq_one_56 (h : ℂ → ℂ) (hd : DifferentiableOn ℂ h H40)
    (h1 : ∀ z ∈ H40, Complex.exp (h z) = 1) (z0 z : ℂ) (hz0 : z0 ∈ H40) (hz : z ∈ H40) :
    h z = h z0 := by
  have hopen : IsOpen H40 := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hder : ∀ w ∈ H40, deriv h w = 0 := by
    intro w hw
    have hdw : DifferentiableAt ℂ h w := hd.differentiableAt (hopen.mem_nhds hw)
    have hev : (fun x => Complex.exp (h x)) =ᶠ[𝓝 w] fun _ => (1 : ℂ) := by
      filter_upwards [hopen.mem_nhds hw] with x hx
      exact h1 x hx
    have hd0 : deriv (fun x => Complex.exp (h x)) w = 0 := by
      rw [hev.deriv_eq]; simp
    rw [deriv_cexp hdw] at hd0
    rcases mul_eq_zero.mp hd0 with h0 | h0
    · exact absurd h0 (Complex.exp_ne_zero _)
    · exact h0
  exact hopen.is_const_of_deriv_eq_zero upper_preconnected_40 hd
    (fun w hw => by simpa using hder w hw) hz hz0

/-! ## 2. Exact S-transformation -/

theorem eta_log_S_56 (ell : ℂ → ℂ) (hl : IsEtaLog ell) (z : ℂ) (hz : 0 < z.im) :
    ell (-1 / z) = ell z + L56 z := by
  have hzH : z ∈ H40 := hz
  have hIH : Complex.I ∈ H40 := by
    show 0 < Complex.I.im
    simp
  have hdiff_c : DifferentiableOn ℂ (fun w => ell (-1 / w) - ell w - L56 w) H40 :=
    ((hl.diff.comp neg_inv_differentiableOn_56 (fun w hw => neg_inv_mem_56 w hw)).sub
      hl.diff).sub L56_differentiableOn_56
  have hexp_c : ∀ w ∈ H40, Complex.exp (ell (-1 / w) - ell w - L56 w) = 1 := by
    intro w hw
    have hw' : 0 < w.im := hw
    have hnw : (-1 / w) ∈ H40 := neg_inv_mem_56 w hw
    have hw0 : w ≠ 0 := by intro h; rw [h] at hw'; simp at hw'
    have hη : ModularForm.eta w ≠ 0 := ModularForm.eta_ne_zero hw
    have hsI : Complex.sqrt Complex.I ≠ 0 := sqrt_ne_zero_56 _ Complex.I_ne_zero
    have hsw : Complex.sqrt w ≠ 0 := sqrt_ne_zero_56 _ hw0
    rw [Complex.exp_sub, Complex.exp_sub, hl.exp_eq _ hnw, hl.exp_eq _ hw,
      eta_S_48 w hw', ← sqrtI_inv_mul_sqrt_56 w hw']
    field_simp
  have hconst : ell (-1 / z) - ell z - L56 z
      = ell (-1 / Complex.I) - ell Complex.I - L56 Complex.I :=
    const_of_exp_eq_one_56 _ hdiff_c hexp_c Complex.I z hIH hzH
  have hI1 : (-1 : ℂ) / Complex.I = Complex.I := by
    rw [div_eq_iff Complex.I_ne_zero]
    simp
  have hcI : ell (-1 / Complex.I) - ell Complex.I - L56 Complex.I = 0 := by
    rw [hI1]
    simp [L56]
  linear_combination hconst + hcI

/-! ## 3. Exact T-transformation -/

theorem eta_log_T_56 (ell : ℂ → ℂ) (hl : IsEtaLog ell) (z : ℂ) (hz : 0 < z.im) :
    ell (z + 1) = ell z + (π : ℂ) * Complex.I / 12 := by
  have hzH : z ∈ H40 := hz
  have hd1 : DifferentiableOn ℂ (fun w : ℂ => w + 1) H40 := differentiableOn_id.add_const 1
  have hdiff_c : DifferentiableOn ℂ
      (fun w => ell (w + 1) - ell w - (π : ℂ) * Complex.I / 12) H40 :=
    ((hl.diff.comp hd1 (fun w hw => add_one_mem_56 w hw)).sub hl.diff).sub_const _
  have hexp_c : ∀ w ∈ H40,
      Complex.exp (ell (w + 1) - ell w - (π : ℂ) * Complex.I / 12) = 1 := by
    intro w hw
    have hη : ModularForm.eta w ≠ 0 := ModularForm.eta_ne_zero hw
    have he : Complex.exp (2 * π * Complex.I / 24) = Complex.exp ((π : ℂ) * Complex.I / 12) := by
      congr 1; ring
    have hne : Complex.exp ((π : ℂ) * Complex.I / 12) ≠ 0 := Complex.exp_ne_zero _
    rw [Complex.exp_sub, Complex.exp_sub, hl.exp_eq _ (add_one_mem_56 w hw), hl.exp_eq _ hw,
      eta_add_one_48 w, he]
    field_simp
  -- the constant, evaluated at rho = -1/2 + (sqrt 3 / 2) i
  let ρ : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hρim : 0 < ρ.im := by
    show 0 < Real.sqrt 3 / 2
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hρH : ρ ∈ H40 := hρim
  have hρ1im : 0 < (ρ + 1).im := by simpa using hρim
  have hρ1H : ρ + 1 ∈ H40 := hρ1im
  have hρ1ne : ρ + 1 ≠ 0 := by intro h; rw [h] at hρ1im; simp at hρ1im
  have hρmul : ρ * (ρ + 1) = -1 := by
    apply Complex.ext <;> simp [ρ, Complex.mul_re, Complex.mul_im] <;> nlinarith [h3]
  have hρS : -1 / (ρ + 1) = ρ := by
    rw [div_eq_iff hρ1ne]
    exact hρmul.symm
  have hrot : (ρ + 1) / Complex.I
      = Complex.exp (((-(π / 6) : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_six]
      simp [ρ]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_six]
      simp [ρ]; norm_num
  have hL : L56 (ρ + 1) = -((π : ℂ) * Complex.I / 12) := by
    unfold L56
    rw [hrot, Complex.log_exp]
    · push_cast; ring
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  have hSρ := eta_log_S_56 ell hl (ρ + 1) hρ1im
  rw [hρS, hL] at hSρ
  -- hSρ : ell ρ = ell (ρ + 1) - pi i/12
  have hconst : ell (z + 1) - ell z - (π : ℂ) * Complex.I / 12
      = ell (ρ + 1) - ell ρ - (π : ℂ) * Complex.I / 12 :=
    const_of_exp_eq_one_56 _ hdiff_c hexp_c ρ z hρH hzH
  linear_combination hconst - hSρ

/-! ## 4. Exact L-transformation -/

theorem eta_log_L_56 (ell : ℂ → ℂ) (hl : IsEtaLog ell) (z : ℂ) (hz : 0 < z.im) :
    ell (z / (z + 1)) = ell z + L56 (z + 1) + (π : ℂ) * Complex.I / 6 := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have hz1ne : z + 1 ≠ 0 := by intro h; rw [h] at hz1; simp at hz1
  have hv : 0 < (-1 / z).im := neg_inv_im_pos_56 z hz
  have hwim : 0 < (-1 / z - 1).im := by simpa using hv
  have harg : z / (z + 1) = -1 / (-1 / z - 1) := by
    have h1 : (-1 / z - 1) = -(z + 1) / z := by
      field_simp
      ring
    rw [h1]
    field_simp
  have hS1 := eta_log_S_56 ell hl (-1 / z - 1) hwim
  have hS2 := eta_log_S_56 ell hl z hz
  have hT := eta_log_T_56 ell hl (-1 / z - 1) hwim
  have hu1 : (-1 / z - 1) + 1 = -1 / z := by ring
  rw [hu1] at hT
  -- Log additivity on right half-planes
  have hxre : 0 < (z / Complex.I).re := div_I_re_pos_56 z hz
  have hure : 0 < ((-1 / z - 1) / Complex.I).re := div_I_re_pos_56 _ hwim
  have hx0 : z / Complex.I ≠ 0 := by intro h; rw [h] at hxre; simp at hxre
  have hu0 : (-1 / z - 1) / Complex.I ≠ 0 := by intro h; rw [h] at hure; simp at hure
  obtain ⟨hxb1, hxb2⟩ := arg_bounds_rhp_56 _ hxre
  obtain ⟨hub1, hub2⟩ := arg_bounds_rhp_56 _ hure
  have hmul : (z / Complex.I) * ((-1 / z - 1) / Complex.I) = z + 1 := by
    have hzu : z * (-1 / z - 1) = -(z + 1) := by
      field_simp
      ring
    calc (z / Complex.I) * ((-1 / z - 1) / Complex.I)
        = (z * (-1 / z - 1)) / (Complex.I * Complex.I) := by ring
      _ = (-(z + 1)) / (-1) := by rw [hzu, Complex.I_mul_I]
      _ = z + 1 := by ring
  have hlog1 : Complex.log (z + 1)
      = Complex.log (z / Complex.I) + Complex.log ((-1 / z - 1) / Complex.I) := by
    rw [← hmul]
    exact log_mul_of_arg_56 _ _ hx0 hu0 (by linarith) (by linarith [Real.pi_pos])
  have hy := div_I_re_pos_56 (z + 1) hz1
  have hy0 : (z + 1) / Complex.I ≠ 0 := by intro h; rw [h] at hy; simp at hy
  obtain ⟨hyb1, hyb2⟩ := arg_bounds_rhp_56 _ hy
  have hlog2 : Complex.log (z + 1)
      = Complex.log ((z + 1) / Complex.I) + Complex.log Complex.I := by
    have h := log_mul_of_arg_56 ((z + 1) / Complex.I) Complex.I hy0 Complex.I_ne_zero
      (by rw [Complex.arg_I]; linarith [Real.pi_pos])
      (by rw [Complex.arg_I]; linarith [Real.pi_pos])
    have e : (z + 1) / Complex.I * Complex.I = z + 1 := by field_simp
    rw [e] at h
    exact h
  have hlogI : Complex.log Complex.I = (π : ℂ) / 2 * Complex.I := Complex.log_I
  have hA : Complex.log (z / Complex.I) + Complex.log ((-1 / z - 1) / Complex.I)
      = Complex.log ((z + 1) / Complex.I) + (π : ℂ) / 2 * Complex.I := by
    rw [← hlog1, hlog2, hlogI]
  have hsum : L56 z + L56 (-1 / z - 1) = L56 (z + 1) + (π : ℂ) * Complex.I / 4 := by
    unfold L56
    linear_combination (1 / 2 : ℂ) * hA
  rw [harg, hS1]
  linear_combination hS2 - hT + hsum

end ExactLog
end FinalProof
