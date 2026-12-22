/-
  Formalization of Paper I (AI-assisted development).
  Module: Concordance91C.Core   (revision 2, aligned with checkpoint-240 API)

  STATUS: Included in the successful R19 clean-source build.
  Target: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
  Imports: Mathlib only. No sorry / admit / axiom.

  API convention follows CurrentSources/GaussLemma.lean and EtaEuler28_R1.lean:
  `PowerSeries.coeff n f` and `PowerSeries.constantCoeff f` with the ring implicit.

  CONTENT (formal core of the necessity of condition (i), Theorem 1.9):
    * `one_add_pow_expand`         (1+K)^v = 1 + v K + K K P
    * `coeff_one_add_pow_of_vanish` degree-i coefficient of (1+K)^v when X^i ∣ K
    * `coeff_of_pow`               first-coefficient lemma for v-th powers (char 0)
    * `one_sub_X_pow_pow_facts`    (1 - X^d)^e - 1 is divisible by X^d with
                                    degree-d coefficient -e
    * `prod_one_add_eq`            ∏(1+K_i) = 1 + ∑K_i + X^j X^j P   if X^j ∣ K_i
    * `coeff_prod_one_sub_X_pow`   low coefficients of ∏ (1 - X^{d_i})^{e_i}, d_i ≥ j
    * `first_exponent_integral`    the packaged extraction used in Blueprint §1D
-/
import Mathlib

namespace Concordance91C

open PowerSeries

section Expand

variable {R : Type*} [CommRing R]

/-- Binomial remainder: `(1 + K)^v = 1 + v*K + K*K*P`. -/
theorem one_add_pow_expand (K : PowerSeries R) (v : ℕ) :
    ∃ P : PowerSeries R, (1 + K) ^ v = 1 + (v : PowerSeries R) * K + K * K * P := by
  induction v with
  | zero => exact ⟨0, by simp⟩
  | succ v ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨(v : PowerSeries R) + P + K * P, ?_⟩
    rw [pow_succ, hP]
    push_cast
    ring

/-- If `X^i ∣ K` (`i ≥ 1`), the degree-`i` coefficient of `(1+K)^v` is `v` times that of `K`. -/
theorem coeff_one_add_pow_of_vanish (K : PowerSeries R) (v i : ℕ) (hi : 1 ≤ i)
    (hK : ∀ m, m < i → PowerSeries.coeff m K = 0) :
    PowerSeries.coeff i ((1 + K) ^ v) = (v : R) * PowerSeries.coeff i K := by
  obtain ⟨P, hP⟩ := one_add_pow_expand K v
  have hdvd : (X : PowerSeries R) ^ i ∣ K := PowerSeries.X_pow_dvd_iff.2 hK
  have hdvd2 : (X : PowerSeries R) ^ (i + i) ∣ K * K * P := by
    rw [pow_add]
    exact Dvd.dvd.mul_right (mul_dvd_mul hdvd hdvd) P
  have hzero : PowerSeries.coeff i (K * K * P) = 0 :=
    (PowerSeries.X_pow_dvd_iff.1 hdvd2) i (by omega)
  have hone : PowerSeries.coeff i (1 : PowerSeries R) = 0 := by
    rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
  rw [hP, map_add, map_add, hone, hzero, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  ring

/-- `(1 - X^d)^e - 1` is divisible by `X^d`, with degree-`d` coefficient `-e`. -/
theorem one_sub_X_pow_pow_facts (d e : ℕ) (hd : 1 ≤ d) :
    (X : PowerSeries R) ^ d ∣ ((1 - X ^ d) ^ e - 1) ∧
      PowerSeries.coeff d (((1 : PowerSeries R) - X ^ d) ^ e - 1) = -(e : R) := by
  have hsub : (1 : PowerSeries R) - X ^ d = 1 + (-(X ^ d)) := sub_eq_add_neg _ _
  obtain ⟨P, hP⟩ := one_add_pow_expand (-(X ^ d) : PowerSeries R) e
  constructor
  · refine ⟨-(e : PowerSeries R) + X ^ d * P, ?_⟩
    rw [hsub, hP]
    ring
  · have hvan : ∀ m, m < d → PowerSeries.coeff m (-(X ^ d) : PowerSeries R) = 0 := by
      intro m hm
      rw [map_neg, PowerSeries.coeff_X_pow, ite_eq_right (by omega), neg_zero]
    have key := coeff_one_add_pow_of_vanish (-(X ^ d) : PowerSeries R) e d hd hvan
    have hXd : PowerSeries.coeff d (-(X ^ d) : PowerSeries R) = -1 := by
      rw [map_neg, PowerSeries.coeff_X_pow, ite_eq_left rfl]
    have hone : PowerSeries.coeff d (1 : PowerSeries R) = 0 := by
      rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
    rw [map_sub, hsub, key, hXd, hone]
    ring

/-- Finite products of `1 + K_i` with `X^j ∣ K_i` agree with `1 + ∑ K_i` modulo `X^(2j)`. -/
theorem prod_one_add_eq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (K : ι → PowerSeries R) (j : ℕ) :
    (∀ i ∈ s, (X : PowerSeries R) ^ j ∣ K i) →
      ∃ P : PowerSeries R,
        ∏ i ∈ s, (1 + K i) = 1 + ∑ i ∈ s, K i + X ^ j * X ^ j * P := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    intro hK
    obtain ⟨P, hP⟩ := ih (fun i hi => hK i (Finset.mem_insert_of_mem hi))
    obtain ⟨u, hu⟩ := hK a (Finset.mem_insert_self a s)
    have hsum : (X : PowerSeries R) ^ j ∣ ∑ i ∈ s, K i :=
      Finset.dvd_sum (fun i hi => hK i (Finset.mem_insert_of_mem hi))
    obtain ⟨t, ht⟩ := hsum
    refine ⟨P + u * t + X ^ j * u * P, ?_⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hP, hu, ht]
    ring

/-- Low coefficients of a finite product `∏ (1 - X^{d_i})^{e_i}` with all `d_i ≥ j ≥ 1`. -/
theorem coeff_prod_one_sub_X_pow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (d e : ι → ℕ) (j : ℕ) (hj : 1 ≤ j) (hd : ∀ i ∈ s, j ≤ d i) :
    (∀ m, 1 ≤ m → m < j →
        PowerSeries.coeff m (∏ i ∈ s, ((1 : PowerSeries R) - X ^ d i) ^ e i) = 0) ∧
      PowerSeries.coeff j (∏ i ∈ s, ((1 : PowerSeries R) - X ^ d i) ^ e i) =
        -∑ i ∈ s.filter (fun i => d i = j), (e i : R) := by
  let K : ι → PowerSeries R := fun i => ((1 : PowerSeries R) - X ^ d i) ^ e i - 1
  have hfac : ∀ i, ((1 : PowerSeries R) - X ^ d i) ^ e i = 1 + K i := by
    intro i; simp only [K]; ring
  have hKd : ∀ i ∈ s, (X : PowerSeries R) ^ d i ∣ K i := fun i hi =>
    (one_sub_X_pow_pow_facts (R := R) (d i) (e i) (le_trans hj (hd i hi))).1
  have hKj : ∀ i ∈ s, (X : PowerSeries R) ^ j ∣ K i := fun i hi =>
    dvd_trans (pow_dvd_pow X (hd i hi)) (hKd i hi)
  have hprod : ∏ i ∈ s, ((1 : PowerSeries R) - X ^ d i) ^ e i = ∏ i ∈ s, (1 + K i) :=
    Finset.prod_congr rfl (fun i _ => hfac i)
  obtain ⟨P, hP⟩ := prod_one_add_eq s K j hKj
  have hP2 : (X : PowerSeries R) ^ (j + j) ∣ X ^ j * X ^ j * P := by
    rw [pow_add]; exact Dvd.intro P rfl
  have hlow : ∀ m, m < j + j → PowerSeries.coeff m (X ^ j * X ^ j * P : PowerSeries R) = 0 :=
    PowerSeries.X_pow_dvd_iff.1 hP2
  have hKcoeff : ∀ i ∈ s, ∀ m, m < j → PowerSeries.coeff m (K i) = 0 := fun i hi =>
    PowerSeries.X_pow_dvd_iff.1 (hKj i hi)
  rw [hprod, hP]
  constructor
  · intro m hm1 hmj
    rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), map_sum,
      Finset.sum_eq_zero (fun i hi => hKcoeff i hi m hmj), hlow m (by omega)]
    ring
  · have hterm : ∀ i ∈ s, PowerSeries.coeff j (K i) =
        if d i = j then -(e i : R) else 0 := by
      intro i hi
      by_cases hdi : d i = j
      · rw [ite_eq_left hdi, ← hdi]
        exact (one_sub_X_pow_pow_facts (R := R) (d i) (e i) (by omega)).2
      · rw [ite_eq_right hdi]
        have hlt : j < d i := lt_of_le_of_ne (hd i hi) (Ne.symm hdi)
        exact PowerSeries.X_pow_dvd_iff.1 (hKd i hi) j hlt
    rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), map_sum,
      Finset.sum_congr rfl hterm, hlow j (by omega), ← Finset.sum_filter,
      Finset.sum_neg_distrib]
    ring

end Expand

section Root

variable {F : Type*} [Field F] [CharZero F]

/-- First-coefficient lemma for `v`-th powers in characteristic zero. -/
theorem coeff_of_pow (H : PowerSeries F) (v j : ℕ) (hv : 0 < v)
    (h0 : PowerSeries.constantCoeff H = 1)
    (hlow : ∀ m, 1 ≤ m → m < j → PowerSeries.coeff m (H ^ v) = 0) :
    (∀ m, 1 ≤ m → m < j → PowerSeries.coeff m H = 0) ∧
      (1 ≤ j → PowerSeries.coeff j (H ^ v) = (v : F) * PowerSeries.coeff j H) := by
  have hH : H = 1 + (H - 1) := by ring
  have hv' : (v : F) ≠ 0 := by exact_mod_cast hv.ne'
  have hKH : ∀ m, 1 ≤ m → PowerSeries.coeff m (H - 1) = PowerSeries.coeff m H := by
    intro m hm
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero]
  have hK0 : PowerSeries.coeff 0 (H - 1) = 0 := by
    rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_one, sub_self]
  have hvan : ∀ m, m < j → PowerSeries.coeff m (H - 1) = 0 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih hmj
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · rw [hm0]; exact hK0
    · have hlowK : ∀ l, l < m → PowerSeries.coeff l (H - 1) = 0 :=
        fun l hl => ih l hl (lt_trans hl hmj)
      have key := coeff_one_add_pow_of_vanish (H - 1) v m hm hlowK
      rw [← hH, hlow m hm hmj] at key
      exact (mul_eq_zero.1 key.symm).resolve_left hv'
  refine ⟨fun m hm hmj => ?_, fun hj => ?_⟩
  · rw [← hKH m hm]; exact hvan m hmj
  · have key := coeff_one_add_pow_of_vanish (H - 1) v j hj hvan
    rw [← hH] at key
    rw [key, hKH j hj]

end Root

/-- Integrality of a first exponent. -/
theorem int_of_first_exponent (H : PowerSeries ℚ) (v j : ℕ) (hv : 0 < v) (hj : 1 ≤ j)
    (h0 : PowerSeries.constantCoeff H = 1)
    (hint : ∀ n, ∃ z : ℤ, PowerSeries.coeff n H = z)
    (hlow : ∀ m, 1 ≤ m → m < j → PowerSeries.coeff m (H ^ v) = 0)
    (f : ℚ) (hjf : PowerSeries.coeff j (H ^ v) = -((v : ℚ) * f)) :
    ∃ z : ℤ, f = z := by
  have h := (coeff_of_pow H v j hv h0 hlow).2 hj
  obtain ⟨z, hz⟩ := hint j
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [hjf, hz] at h
  have hmul : (v : ℚ) * (f + z) = 0 := by rw [mul_add]; linarith
  have hfz : f + (z : ℚ) = 0 := (mul_eq_zero.1 hmul).resolve_left hv'
  exact ⟨-z, by push_cast; linarith⟩

/-- Packaged extraction (Blueprint §1D, step 5).
`H` is integral with constant coefficient `1`; up to degree `j` its `v`-th power
agrees with `∏ (1 - X^{d_i})^{e_i}` where every `d_i ≥ j`; the exponents sitting
exactly at degree `j` add up to `v * f`. Then `f` is an integer. -/
theorem first_exponent_integral {ι : Type*} [DecidableEq ι]
    (H : PowerSeries ℚ) (v j : ℕ) (hv : 0 < v) (hj : 1 ≤ j)
    (h0 : PowerSeries.constantCoeff H = 1)
    (hint : ∀ n, ∃ z : ℤ, PowerSeries.coeff n H = z)
    (s : Finset ι) (d e : ι → ℕ) (hd : ∀ i ∈ s, j ≤ d i)
    (hagree : ∀ m, m ≤ j → PowerSeries.coeff m (H ^ v) =
      PowerSeries.coeff m (∏ i ∈ s, ((1 : PowerSeries ℚ) - X ^ d i) ^ e i))
    (f : ℚ) (hf : ∑ i ∈ s.filter (fun i => d i = j), (e i : ℚ) = (v : ℚ) * f) :
    ∃ z : ℤ, f = z := by
  obtain ⟨hlowP, hjP⟩ := coeff_prod_one_sub_X_pow (R := ℚ) s d e j hj hd
  refine int_of_first_exponent H v j hv hj h0 hint ?_ f ?_
  · intro m hm1 hmj
    rw [hagree m (le_of_lt hmj)]
    exact hlowP m hm1 hmj
  · rw [hagree j le_rfl, hjP, hf]

/-- A rational strictly between `0` and `1` is not an integer. -/
theorem not_int_of_frac (f : ℚ) (hf0 : 0 < f) (hf1 : f < 1) : ¬ ∃ z : ℤ, f = z := by
  rintro ⟨z, rfl⟩
  have h0 : (0 : ℤ) < z := by exact_mod_cast hf0
  have h1 : z < 1 := by exact_mod_cast hf1
  omega

end Concordance91C
