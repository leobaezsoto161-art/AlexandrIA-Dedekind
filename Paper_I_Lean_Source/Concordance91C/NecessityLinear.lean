/-
  Formalization of Paper I (AI-assisted development).
  Module: Concordance91C.NecessityLinear

  STATUS: Included in the successful R19 clean-source build.

  CONTENT: necessity of conditions (ii), (iii), (iv) in Theorem 1.9.
    * (ii) from invariance under T = (1 1; 0 1), using log_add_nat57 only.
    * (iv) and (iii) from invariance under L_N = (1 0; N 1), using only the exact
      S-law (eta_log_S_56) and the translation law (log_add_nat57):
          δ·(z/(Nz+1)) = -1/w,   w = -1/(δz) - N/δ,
      which gives the per-divisor identity
          ell(δ·L_N z) = ell(δz) + Log(Nz+1)/2 - πi(N/δ)/12.
      No Dedekind-sum evaluation is needed.
    * Evaluating at z = i: |exp E| = 1 forces Re E = 0; since log|Ni+1| > 0
      this gives ∑ r_δ = 0, and then ∑ (N/δ) r_δ ∈ 24ℤ.

  The conditions hold for EVERY holomorphic eta logarithm `ell`.
-/
import Concordance91C.Statement19

noncomputable section

open Complex
open scoped Real MatrixGroups

namespace FinalProof.Concordance91C

open FinalProof.ExactLog FinalProof.LogRademacher57B

/-! ## 0. Elementary facts -/

theorem im_nat_mul_pos (δ : ℕ) (hδ : 0 < δ) (z : ℂ) (hz : 0 < z.im) :
    0 < ((δ : ℂ) * z).im := by
  have h : ((δ : ℂ) * z).im = (δ : ℝ) * z.im := by simp [Complex.mul_im]
  rw [h]
  exact mul_pos (by exact_mod_cast hδ) hz

theorem pi_mul_I_ne_zero : (π : ℂ) * I ≠ 0 :=
  mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero

/-! ## 1. Translation -/

theorem ell_shift (ell : ℂ → ℂ) (hl : IsEtaLog ell) (δ : ℕ) (hδ : 0 < δ)
    (z : ℂ) (hz : 0 < z.im) :
    ell ((δ : ℂ) * (z + 1)) = ell ((δ : ℂ) * z) + (π : ℂ) * I * (δ : ℂ) / 12 := by
  have h := log_add_nat57 ell hl δ ((δ : ℂ) * z) (im_nat_mul_pos δ hδ z hz)
  rw [show (δ : ℂ) * (z + 1) = (δ : ℂ) * z + (δ : ℂ) by ring]
  exact h

theorem genEta_add_one (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ)
    (z : ℂ) (hz : 0 < z.im) :
    genEta ell N r (z + 1) =
      Complex.exp ((π : ℂ) * I * (((∑ δ ∈ N.divisors, (δ : ℚ) * r δ) : ℚ) : ℂ) / 12) *
        genEta ell N r z := by
  unfold genEta
  rw [← Complex.exp_add]
  congr 1
  have hterm : ∀ δ ∈ N.divisors, (r δ : ℂ) * ell ((δ : ℂ) * (z + 1)) =
      (r δ : ℂ) * ell ((δ : ℂ) * z) + (π : ℂ) * I * ((δ : ℂ) * (r δ : ℂ)) / 12 := by
    intro δ hδ
    rw [ell_shift ell hl δ (Nat.pos_of_mem_divisors hδ) z hz]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_comm]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]

theorem condII_of_translation (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ)
    (hT : ∀ z : ℂ, 0 < z.im → genEta ell N r (z + 1) = genEta ell N r z) :
    CondII N r := by
  have hI : (0 : ℝ) < I.im := by simp
  have h := hT I hI
  rw [genEta_add_one ell hl N r I hI] at h
  have hne : genEta ell N r I ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp ((π : ℂ) * I *
      (((∑ δ ∈ N.divisors, (δ : ℚ) * r δ) : ℚ) : ℂ) / 12) = 1 :=
    mul_right_cancel₀ hne (h.trans (one_mul _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨n, ?_⟩
  have h0 : (π : ℂ) * I *
      ((((∑ δ ∈ N.divisors, (δ : ℚ) * r δ) : ℚ) : ℂ) - ((24 * n : ℚ) : ℂ)) = 0 := by
    push_cast
    push_cast at hn
    linear_combination 12 * hn
  have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left pi_mul_I_ne_zero)
  exact Rat.cast_injective h2

/-! ## 2. The lower shear L_N = (1 0; N 1) -/

/-- Per-divisor identity for the lower shear, from the exact S- and T-laws. -/
theorem ell_lower_shear (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N δ c : ℕ)
    (hδ : 0 < δ) (hcδ : c * δ = N) (z : ℂ) (hz : 0 < z.im) :
    ell ((δ : ℂ) * (z / ((N : ℂ) * z + 1))) =
      ell ((δ : ℂ) * z) + Complex.log ((N : ℂ) * z + 1) / 2 -
        (π : ℂ) * I * (c : ℂ) / 12 := by
  have hxim : 0 < ((δ : ℂ) * z).im := im_nat_mul_pos δ hδ z hz
  have hx0 : (δ : ℂ) * z ≠ 0 := by
    intro h; rw [h] at hxim; simp at hxim
  have huim : 0 < (-1 / ((δ : ℂ) * z)).im := neg_inv_im_pos_56 _ hxim
  have hwim : 0 < (-1 / ((δ : ℂ) * z) - (c : ℂ)).im := by
    have e : (-1 / ((δ : ℂ) * z) - (c : ℂ)).im = (-1 / ((δ : ℂ) * z)).im := by simp
    rw [e]; exact huim
  have hcx : (c : ℂ) * ((δ : ℂ) * z) = (N : ℂ) * z := by
    rw [← mul_assoc]
    congr 1
    exact_mod_cast hcδ
  -- w = -1/x - c = -(Nz+1)/x
  have hw_eq : -1 / ((δ : ℂ) * z) - (c : ℂ) = -((N : ℂ) * z + 1) / ((δ : ℂ) * z) := by
    rw [← hcx, neg_div ((δ : ℂ) * z) ((c : ℂ) * ((δ : ℂ) * z) + 1), add_div, mul_div_assoc,
      div_self hx0, mul_one]
    ring
  -- -1/w = δ (z/(Nz+1))
  have hkey : -1 / (-1 / ((δ : ℂ) * z) - (c : ℂ)) = (δ : ℂ) * (z / ((N : ℂ) * z + 1)) := by
    rw [hw_eq, div_div_eq_mul_div, neg_one_mul, neg_div_neg_eq, mul_div_assoc]
  -- translation: ell(w + c) = ell w + πic/12, with w + c = -1/x
  have hT := log_add_nat57 ell hl c (-1 / ((δ : ℂ) * z) - (c : ℂ)) hwim
  rw [sub_add_cancel] at hT
  -- S-law at x and at w
  have hS1 := eta_log_S_56 ell hl ((δ : ℂ) * z) hxim
  have hS2 := eta_log_S_56 ell hl (-1 / ((δ : ℂ) * z) - (c : ℂ)) hwim
  -- L56 x + L56 w = Log(Nz+1)/2
  have hxw : ((δ : ℂ) * z) * (-1 / ((δ : ℂ) * z) - (c : ℂ)) = -((N : ℂ) * z + 1) := by
    rw [hw_eq, ← mul_div_assoc, mul_comm ((δ : ℂ) * z), mul_div_assoc,
      div_self hx0, mul_one]
  have hprod : ((δ : ℂ) * z / I) * ((-1 / ((δ : ℂ) * z) - (c : ℂ)) / I) =
      (N : ℂ) * z + 1 := by
    calc ((δ : ℂ) * z / I) * ((-1 / ((δ : ℂ) * z) - (c : ℂ)) / I)
        = (((δ : ℂ) * z) * (-1 / ((δ : ℂ) * z) - (c : ℂ))) / (I * I) := by ring
      _ = (-((N : ℂ) * z + 1)) / (-1) := by rw [hxw, Complex.I_mul_I]
      _ = (N : ℂ) * z + 1 := by ring
  have hxre := div_I_re_pos_56 ((δ : ℂ) * z) hxim
  have hwre := div_I_re_pos_56 _ hwim
  have hxn : (δ : ℂ) * z / I ≠ 0 := by intro h; rw [h] at hxre; simp at hxre
  have hwn : (-1 / ((δ : ℂ) * z) - (c : ℂ)) / I ≠ 0 := by
    intro h; rw [h] at hwre; simp at hwre
  obtain ⟨hx1, hx2⟩ := arg_bounds_rhp_56 _ hxre
  obtain ⟨hw1, hw2⟩ := arg_bounds_rhp_56 _ hwre
  have hlog := log_mul_of_arg_56 _ _ hxn hwn (by linarith) (by linarith [Real.pi_pos])
  rw [hprod] at hlog
  have hL : L56 ((δ : ℂ) * z) + L56 (-1 / ((δ : ℂ) * z) - (c : ℂ)) =
      Complex.log ((N : ℂ) * z + 1) / 2 := by
    unfold L56
    rw [hlog]
    ring
  rw [← hkey, hS2]
  linear_combination -hT + hS1 + hL

theorem genEta_lower_shear (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ)
    (z : ℂ) (hz : 0 < z.im) :
    genEta ell N r (z / ((N : ℂ) * z + 1)) =
      Complex.exp ((((∑ δ ∈ N.divisors, r δ) : ℚ) : ℂ) *
            Complex.log ((N : ℂ) * z + 1) / 2 -
          (π : ℂ) * I * (((∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℚ) * r δ) : ℚ) : ℂ) / 12) *
        genEta ell N r z := by
  unfold genEta
  rw [← Complex.exp_add]
  congr 1
  have hterm : ∀ δ ∈ N.divisors,
      (r δ : ℂ) * ell ((δ : ℂ) * (z / ((N : ℂ) * z + 1))) =
        ((r δ : ℂ) * Complex.log ((N : ℂ) * z + 1) / 2 -
          (π : ℂ) * I * (((N / δ : ℕ) : ℂ) * (r δ : ℂ)) / 12) +
        (r δ : ℂ) * ell ((δ : ℂ) * z) := by
    intro δ hδ
    rw [ell_lower_shear ell hl N δ (N / δ) (Nat.pos_of_mem_divisors hδ)
      (Nat.div_mul_cancel (Nat.mem_divisors.1 hδ).1) z hz]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div, Finset.mul_sum,
    Finset.sum_div]

theorem condIV_condIII_of_lower_shear (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ)
    (hN : 1 < N) (r : ℕ → ℚ)
    (hL : ∀ z : ℂ, 0 < z.im →
      genEta ell N r (z / ((N : ℂ) * z + 1)) = genEta ell N r z) :
    CondIV N r ∧ CondIII N r := by
  set S : ℚ := ∑ δ ∈ N.divisors, r δ with hSdef
  set T : ℚ := ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℚ) * r δ with hTdef
  have hI : (0 : ℝ) < I.im := by simp
  have h := hL I hI
  rw [genEta_lower_shear ell hl N r I hI] at h
  have hne : genEta ell N r I ≠ 0 := Complex.exp_ne_zero _
  set w : ℂ := (N : ℂ) * I + 1 with hwdef
  have h1 : Complex.exp ((S : ℂ) * Complex.log w / 2 - (π : ℂ) * I * (T : ℂ) / 12) = 1 :=
    mul_right_cancel₀ hne (h.trans (one_mul _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  -- real part
  have hre := congrArg Complex.re hn
  have hre' : (S : ℝ) * Real.log ‖w‖ / 2 = 0 := by
    have e1 : ((S : ℂ) * Complex.log w / 2 - (π : ℂ) * I * (T : ℂ) / 12).re =
        (S : ℝ) * Real.log ‖w‖ / 2 := by
      simp [Complex.log_re]
    have e2 : ((n : ℂ) * (2 * (π : ℂ) * I)).re = 0 := by simp
    rw [e1, e2] at hre
    exact hre
  have hwim : w.im = (N : ℝ) := by simp [hwdef]
  have hnorm : 1 < ‖w‖ := by
    have hb : |w.im| ≤ ‖w‖ := by
      exact Complex.abs_im_le_norm w
    rw [hwim, abs_of_nonneg (by positivity)] at hb
    have hN' : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlogpos : 0 < Real.log ‖w‖ := Real.log_pos hnorm
  have hS0 : (S : ℝ) = 0 := by
    have := hre'
    have h2 : (S : ℝ) * Real.log ‖w‖ = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right (ne_of_gt hlogpos)
  have hSq : S = 0 := by exact_mod_cast hS0
  refine ⟨hSq, -n, ?_⟩
  -- with S = 0 the exponent is -πiT/12
  have hSC : (S : ℂ) = 0 := by rw [hSq]; simp
  rw [hSC] at hn
  have h0 : (π : ℂ) * I * ((T : ℂ) - ((24 * (-n) : ℚ) : ℂ)) = 0 := by
    push_cast
    linear_combination -12 * hn
  have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left pi_mul_I_ne_zero)
  push_cast
  exact Rat.cast_injective h2

/-! ## 3. From the X₀(N) predicate -/

theorem Tmat_mem (N : ℕ) : Tmat ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem]
  simp [Tmat]

theorem Lmat_mem (N : ℕ) : Lmat N ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem]
  simp [Lmat]

theorem Tmat_smul (z : UpperHalfPlane) : ((Tmat • z : UpperHalfPlane) : ℂ) = (z : ℂ) + 1 := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [Tmat]

theorem Lmat_smul (N : ℕ) (z : UpperHalfPlane) :
    ((Lmat N • z : UpperHalfPlane) : ℂ) = (z : ℂ) / ((N : ℂ) * (z : ℂ) + 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [Lmat]

theorem necessary_ii_iii_iv (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (hN : 1 < N)
    (r : ℕ → ℚ) (hf : IsMeromorphicModularFunctionX0 N (genEtaH ell N r)) :
    CondII N r ∧ CondIII N r ∧ CondIV N r := by
  have hT : ∀ z : ℂ, 0 < z.im → genEta ell N r (z + 1) = genEta ell N r z := by
    intro z hz
    have h := hf.invariant Tmat (Tmat_mem N) (UpperHalfPlane.mk z hz)
    simp only [genEtaH] at h
    rw [Tmat_smul, UpperHalfPlane.coe_mk] at h
    exact h
  have hL : ∀ z : ℂ, 0 < z.im →
      genEta ell N r (z / ((N : ℂ) * z + 1)) = genEta ell N r z := by
    intro z hz
    have h := hf.invariant (Lmat N) (Lmat_mem N) (UpperHalfPlane.mk z hz)
    simp only [genEtaH] at h
    rw [Lmat_smul, UpperHalfPlane.coe_mk] at h
    exact h
  obtain ⟨h4, h3⟩ := condIV_condIII_of_lower_shear ell hl N hN r hL
  exact ⟨condII_of_translation ell hl N r hT, h3, h4⟩

end FinalProof.Concordance91C
