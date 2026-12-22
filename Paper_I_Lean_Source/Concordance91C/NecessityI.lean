/-
  Formalization of Paper I (AI-assisted development).
  Module: Concordance91C.NecessityI          (Theorem 1.9, necessity (i): algebra + assembly)

  STATUS: Included in the successful R19 clean-source build.
  Target: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

  TARGET (certified Statement19, unchanged):
      Theorem19NecessaryI : ∀ N > 1, ∀ r ell, IsEtaLog ell →
        IsMeromorphicModularFunctionX0 N (genEtaH ell N r) → CondI N r.

  ROUTE (frozen Paper I V2, §1 / Theorem 1.9 (i)):
   1. (ii) from certified `necessary_ii_iii_iv`: ∑ δ r_δ = 24 k.
   2. Common denominator v, v r_δ = e⁺_δ − e⁻_δ.
   3. EulerFourier19: (qExpansion R)^v · ∏D^{e⁻} = X^{vt} · ∏D^{e⁺}, D_δ ∈ ℤ⟦X⟧.
   4. Algebra: qExpansion R = X^t · A₀, A₀^v = U integral, c := A₀(0), c^v = 1;
      c⁻¹A₀ = map H₀ with H₀ ∈ ℚ⟦X⟧ (rational v-th root), H₀^v integral.
   5. Theorem 1.10 (certified Batch85G.paperI_theorem_1_10_analytic) applied to the
      congruence modular unit c⁻¹ · G_r (Gamma0 N): bounded denominators of H₀.
   6. Gauss lemma (certified, via GaussPow.integral_of_pow_integral): H₀ ∈ ℤ⟦X⟧.
   7. First non-integral exponent (Core.int_of_first_exponent): contradiction.
  Condition (iv) is not needed. No new axioms; Theorem 5.6's conclusion is not used.
-/
import Concordance91C.EulerFourier19
import Concordance91C.GaussPow
import Citadel85G.Assembly

set_option maxHeartbeats 4000000

noncomputable section

open Complex UpperHalfPlane Filter Function
open scoped Real Topology MatrixGroups Manifold

namespace FinalProof.Concordance91C

open FinalProof.ExactLog FinalProof.GaussLemma

/-! ## A. Power-series algebra -/

/-- If `A^v = X^{vt} U` with `U(0) ≠ 0`, then `A = X^t A₀` and `A₀^v = U`. -/
theorem factor_X_pow19 {K : Type*} [Field K] (A U : PowerSeries K) (v t : ℕ) (hv : 0 < v)
    (hU : PowerSeries.constantCoeff U ≠ 0)
    (h : A ^ v = PowerSeries.X ^ (v * t) * U) :
    ∃ A₀ : PowerSeries K, A = PowerSeries.X ^ t * A₀ ∧ A₀ ^ v = U := by
  classical
  by_cases hzero : PowerSeries.constantCoeff U = 0
  · exact (hU hzero).elim
  · have hlow : ∀ m < t, PowerSeries.coeff m A = 0 := by
      by_contra hne
      push Not at hne
      have hex : ∃ m, PowerSeries.coeff m A ≠ 0 := by
        obtain ⟨m, _, hm⟩ := hne
        exact ⟨m, hm⟩
      have hm₀ : PowerSeries.coeff (Nat.find hex) A ≠ 0 := Nat.find_spec hex
      have hmin : ∀ j < Nat.find hex, PowerSeries.coeff j A = 0 := fun j hj => by
        have h' := Nat.find_min hex hj
        push Not at h'
        exact h'
      have hm₀t : Nat.find hex < t := by
        obtain ⟨m, hmt, hm⟩ := hne
        exact lt_of_le_of_lt (Nat.find_min' hex hm) hmt
      obtain ⟨B, hB⟩ := PowerSeries.X_pow_dvd_iff.2 hmin
      have hB0 : PowerSeries.constantCoeff B = PowerSeries.coeff (Nat.find hex) A := by
        have he := congrArg (fun T : PowerSeries K => PowerSeries.coeff (Nat.find hex) T) hB
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff_apply] at he
        exact he.symm
      have h1 : PowerSeries.coeff (Nat.find hex * v) (A ^ v) = PowerSeries.constantCoeff B ^ v := by
        calc
          PowerSeries.coeff (Nat.find hex * v) (A ^ v) =
              PowerSeries.coeff (Nat.find hex * v) ((PowerSeries.X ^ Nat.find hex * B) ^ v) :=
            congrArg (fun T : PowerSeries K => PowerSeries.coeff (Nat.find hex * v) (T ^ v)) hB
          _ = PowerSeries.constantCoeff B ^ v := by
            rw [mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
              PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
      have hlt : Nat.find hex * v < t * v := by
        exact Nat.mul_lt_mul_of_pos_right hm₀t hv
      have h2 : PowerSeries.coeff (Nat.find hex * v) (PowerSeries.X ^ (v * t) * U) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_right]
        intro hle
        rw [mul_comm v t] at hle
        exact (not_le.2 hlt) hle
      rw [h, h2] at h1
      have hz : PowerSeries.constantCoeff B = 0 := (pow_eq_zero_iff hv.ne').1 h1.symm
      exact hm₀ (by rw [← hB0]; exact hz)
    obtain ⟨A₀, hA₀⟩ := PowerSeries.X_pow_dvd_iff.2 hlow
    refine ⟨A₀, hA₀, ?_⟩
    rw [hA₀, mul_pow, ← pow_mul, mul_comm t v] at h
    exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) h

/-- Binomial remainder with a general leading term. -/
theorem pow_succ_expand19 {R : Type*} [CommRing R] (P K : PowerSeries R) (w : ℕ) :
    ∃ S : PowerSeries R, (P + K) ^ (w + 1) =
      P ^ (w + 1) + ((w + 1 : ℕ) : PowerSeries R) * (P ^ w * K) + K * K * S := by
  induction w with
  | zero => exact ⟨0, by simp⟩
  | succ w ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨P * S + ((w + 1 : ℕ) : PowerSeries R) * P ^ w + K * S, ?_⟩
    rw [pow_succ, hS]
    push_cast
    ring

/-- If `X^n ∣ K`, then `coeff n (Y K) = Y(0) · coeff n K`. -/
theorem coeff_mul_of_low19 {R : Type*} [CommRing R] (Y K : PowerSeries R) (n : ℕ)
    (hK : ∀ m < n, PowerSeries.coeff m K = 0) :
    PowerSeries.coeff n (Y * K) = PowerSeries.constantCoeff Y * PowerSeries.coeff n K := by
  obtain ⟨K', rfl⟩ := PowerSeries.X_pow_dvd_iff.2 hK
  rw [mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul]

/-- A complex series with constant term 1 whose `v`-th power is rational is rational. -/
theorem rational_root19 (A : PowerSeries ℂ) (Q : PowerSeries ℚ) (v : ℕ) (hv : 0 < v)
    (h0 : PowerSeries.coeff 0 A = 1)
    (h : A ^ v = PowerSeries.map (Rat.castHom ℂ) Q) :
    ∃ H : PowerSeries ℚ, PowerSeries.map (Rat.castHom ℂ) H = A := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have key : ∀ n, ∃ a : ℚ, PowerSeries.coeff n A = (a : ℂ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exact ⟨1, by rw [hn, h0]; simp⟩
      · choose a ha using ih
        set P' : PowerSeries ℚ :=
          PowerSeries.mk (fun m => if hm : m < n then a m hm else 0) with hP'
        set P : PowerSeries ℂ := PowerSeries.map (Rat.castHom ℂ) P' with hP
        have hPc : ∀ m, m < n → PowerSeries.coeff m P = PowerSeries.coeff m A := by
          intro m hm
          rw [hP, PowerSeries.coeff_map, hP', PowerSeries.coeff_mk, dite_eq_left hm, ha m hm]
          simp
        have hPn : PowerSeries.coeff n P = 0 := by
          rw [hP, PowerSeries.coeff_map, hP', PowerSeries.coeff_mk, dite_eq_right (lt_irrefl n)]
          simp
        set K := A - P with hK
        have hAK : A = P + K := by rw [hK]; ring
        have hKlow : ∀ m < n, PowerSeries.coeff m K = 0 := by
          intro m hm
          rw [hK, map_sub, hPc m hm, sub_self]
        have hKn : PowerSeries.coeff n K = PowerSeries.coeff n A := by
          rw [hK, map_sub, hPn, sub_zero]
        have hP0 : PowerSeries.constantCoeff P = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hPc 0 hn, h0]
        obtain ⟨S, hS⟩ := pow_succ_expand19 P K w
        have hKK : PowerSeries.coeff n (K * K * S) = 0 := by
          obtain ⟨K', hK'⟩ := PowerSeries.X_pow_dvd_iff.2 hKlow
          have hd : (PowerSeries.X : PowerSeries ℂ) ^ (n + n) ∣ K * K * S := by
            rw [hK', pow_add]
            exact ⟨K' * K' * S, by ring⟩
          exact PowerSeries.X_pow_dvd_iff.1 hd n (by omega)
        have hPpow : PowerSeries.coeff n (P ^ (w + 1)) =
            ((PowerSeries.coeff n (P' ^ (w + 1)) : ℚ) : ℂ) := by
          rw [hP, ← map_pow, PowerSeries.coeff_map]
          simp
        have hPw0 : PowerSeries.constantCoeff (P ^ w) = 1 := by
          rw [map_pow, hP0, one_pow]
        have hmain := congrArg (PowerSeries.coeff n) h
        rw [hAK, hS, map_add, map_add, hKK, add_zero, PowerSeries.coeff_natCast_mul,
          coeff_mul_of_low19 _ K n hKlow, hKn, hPw0, one_mul, hPpow,
          PowerSeries.coeff_map] at hmain
        refine ⟨(PowerSeries.coeff n Q - PowerSeries.coeff n (P' ^ (w + 1))) / ((w : ℚ) + 1), ?_⟩
        have hw : ((w : ℂ) + 1) ≠ 0 := by
          have : ((w + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero w
          simpa using this
        have hmain' : ((PowerSeries.coeff n (P' ^ (w + 1)) : ℚ) : ℂ) +
            ((w : ℂ) + 1) * PowerSeries.coeff n A = ((PowerSeries.coeff n Q : ℚ) : ℂ) := by
          have h3 := hmain
          push_cast at h3
          simpa using h3
        push_cast
        rw [eq_div_iff hw]
        linear_combination hmain'
  choose a ha using key
  refine ⟨PowerSeries.mk a, ?_⟩
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, ha n]
  simp

/-! ## B. Congruences modulo `X^n` over ℚ -/

/-- `P ≡ Q (mod X^n)`. -/
def Cg19 (n : ℕ) (P Q : PowerSeries ℚ) : Prop :=
  (PowerSeries.X : PowerSeries ℚ) ^ n ∣ P - Q

theorem Cg19.refl (n : ℕ) (P : PowerSeries ℚ) : Cg19 n P P := by
  unfold Cg19
  rw [sub_self]
  exact dvd_zero _

theorem Cg19.symm {n : ℕ} {P Q : PowerSeries ℚ} (h : Cg19 n P Q) : Cg19 n Q P := by
  unfold Cg19 at *
  rw [← neg_sub]
  exact (dvd_neg).2 h

theorem Cg19.trans {n : ℕ} {P Q R : PowerSeries ℚ} (h1 : Cg19 n P Q) (h2 : Cg19 n Q R) :
    Cg19 n P R := by
  unfold Cg19 at *
  have e : P - R = (P - Q) + (Q - R) := by ring
  rw [e]
  exact dvd_add h1 h2

theorem Cg19.mul {n : ℕ} {P Q P' Q' : PowerSeries ℚ} (h1 : Cg19 n P Q) (h2 : Cg19 n P' Q') :
    Cg19 n (P * P') (Q * Q') := by
  unfold Cg19 at *
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

theorem Cg19.pow {n : ℕ} {P Q : PowerSeries ℚ} (h : Cg19 n P Q) (k : ℕ) :
    Cg19 n (P ^ k) (Q ^ k) := by
  induction k with
  | zero => simpa using Cg19.refl n 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem Cg19.prod {n : ℕ} (s : Finset ℕ) (f g : ℕ → PowerSeries ℚ)
    (h : ∀ i ∈ s, Cg19 n (f i) (g i)) : Cg19 n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Cg19.refl n 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Cg19.lin_mul (j : ℕ) (hj : 1 ≤ j) (a b : ℚ) :
    Cg19 (j + 1)
      ((1 - PowerSeries.C (R := ℚ) a * PowerSeries.X ^ j) *
        (1 - PowerSeries.C (R := ℚ) b * PowerSeries.X ^ j))
      (1 - PowerSeries.C (R := ℚ) (a + b) * PowerSeries.X ^ j) := by
  unfold Cg19
  have hx : (PowerSeries.X : PowerSeries ℚ) ^ (j + 1) * PowerSeries.X ^ (j - 1) =
      PowerSeries.X ^ j * PowerSeries.X ^ j := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have e : (1 - PowerSeries.C (R := ℚ) a * PowerSeries.X ^ j) *
        (1 - PowerSeries.C (R := ℚ) b * PowerSeries.X ^ j) -
      (1 - PowerSeries.C (R := ℚ) (a + b) * PowerSeries.X ^ j) =
      PowerSeries.X ^ (j + 1) *
        (PowerSeries.C (R := ℚ) a * PowerSeries.C (R := ℚ) b * PowerSeries.X ^ (j - 1)) := by
    rw [map_add]
    linear_combination (-(PowerSeries.C (R := ℚ) a * PowerSeries.C (R := ℚ) b)) * hx
  rw [e]
  exact dvd_mul_right _ _

theorem Cg19.one_sub_pow (j : ℕ) (hj : 1 ≤ j) (e : ℕ) :
    Cg19 (j + 1) ((1 - PowerSeries.X ^ j) ^ e)
      (1 - PowerSeries.C (R := ℚ) (e : ℚ) * PowerSeries.X ^ j) := by
  induction e with
  | zero => simpa using Cg19.refl (j + 1) 1
  | succ e ih =>
    rw [pow_succ]
    have h1 : Cg19 (j + 1) (1 - PowerSeries.X ^ j)
        (1 - PowerSeries.C (R := ℚ) 1 * PowerSeries.X ^ j) := by
      simpa using Cg19.refl (j + 1) (1 - PowerSeries.X ^ j)
    have h2 := (ih.mul h1).trans (Cg19.lin_mul j hj (e : ℚ) 1)
    simpa using h2

/-- `D ≡ 1 − X^j` if `δ = j`, and `D ≡ 1` if `δ > j`, modulo `X^{j+1}`. -/
theorem Cg19.of_low (j δ : ℕ) (hj : 1 ≤ j) (hjδ : j ≤ δ) (D : PowerSeries ℤ)
    (hD : PowerSeries.coeff 0 D = 1 ∧ (∀ m, 1 ≤ m → m < δ → PowerSeries.coeff m D = 0) ∧
      PowerSeries.coeff δ D = -1) :
    Cg19 (j + 1) (PowerSeries.map (Int.castRingHom ℚ) D)
      (if δ = j then 1 - PowerSeries.X ^ j else 1) := by
  obtain ⟨h0, hlow, hδc⟩ := hD
  unfold Cg19
  apply PowerSeries.X_pow_dvd_iff.2
  intro m hm
  rw [map_sub, PowerSeries.coeff_map]
  split_ifs with hδj
  · subst hδj
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have hδ0 : (0 : ℕ) ≠ δ := by omega
      simp [h0, hδ0.symm]
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hm) with h' | h'
      · have hm0 : m ≠ 0 := by omega
        have hmδ : m ≠ δ := by omega
        rw [hlow m h h']
        simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one, hm0, hmδ]
      · subst h'
        have hm0 : m ≠ 0 := by omega
        rw [hδc]
        simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one, hm0]
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp [h0]
    · have hm0 : m ≠ 0 := by omega
      have hlt : j < δ := lt_of_le_of_ne hjδ (Ne.symm hδj)
      rw [hlow m h (by omega)]
      simp [PowerSeries.coeff_one, hm0]

theorem Cg19.prod_ge (S : Finset ℕ) (j : ℕ) (hj : 1 ≤ j) (hjS : j ∈ S)
    (hge : ∀ δ ∈ S, j ≤ δ) (D : ℕ → PowerSeries ℤ)
    (hD : ∀ δ ∈ S, PowerSeries.coeff 0 (D δ) = 1 ∧
      (∀ m, 1 ≤ m → m < δ → PowerSeries.coeff m (D δ) = 0) ∧ PowerSeries.coeff δ (D δ) = -1)
    (e : ℕ → ℕ) :
    Cg19 (j + 1) (∏ δ ∈ S, PowerSeries.map (Int.castRingHom ℚ) (D δ) ^ e δ)
      (1 - PowerSeries.C (R := ℚ) (e j : ℚ) * PowerSeries.X ^ j) := by
  have h1 : Cg19 (j + 1) (∏ δ ∈ S, PowerSeries.map (Int.castRingHom ℚ) (D δ) ^ e δ)
      (∏ δ ∈ S, (if δ = j then (1 : PowerSeries ℚ) - PowerSeries.X ^ j else 1) ^ e δ) :=
    Cg19.prod S _ _ (fun δ hδ => (Cg19.of_low j δ hj (hge δ hδ) (D δ) (hD δ hδ)).pow (e δ))
  have h2 : ∏ δ ∈ S, (if δ = j then (1 : PowerSeries ℚ) - PowerSeries.X ^ j else 1) ^ e δ =
      (1 - PowerSeries.X ^ j) ^ e j := by
    rw [← Finset.mul_prod_erase S _ hjS, ite_eq_left rfl]
    have h3 : ∏ δ ∈ S.erase j,
        (if δ = j then (1 : PowerSeries ℚ) - PowerSeries.X ^ j else 1) ^ e δ = 1 := by
      apply Finset.prod_eq_one
      intro δ hδ
      rw [ite_eq_right (Finset.ne_of_mem_erase hδ), one_pow]
    rw [h3, mul_one]
  rw [h2] at h1
  exact h1.trans (Cg19.one_sub_pow j hj (e j))

/-- Reading `Y (1 − aX^j) ≡ 1 − bX^j (mod X^{j+1})`. -/
theorem Cg19.eval (Y : PowerSeries ℚ) (a b : ℚ) (j : ℕ) (hj : 1 ≤ j)
    (hY0 : PowerSeries.coeff 0 Y = 1)
    (h : Cg19 (j + 1) (Y * (1 - PowerSeries.C (R := ℚ) a * PowerSeries.X ^ j))
      (1 - PowerSeries.C (R := ℚ) b * PowerSeries.X ^ j)) :
    (∀ m, 1 ≤ m → m < j → PowerSeries.coeff m Y = 0) ∧ PowerSeries.coeff j Y = a - b := by
  have hc := PowerSeries.X_pow_dvd_iff.1 h
  have expand : ∀ m, PowerSeries.coeff m
      (Y * (1 - PowerSeries.C (R := ℚ) a * PowerSeries.X ^ j) -
        (1 - PowerSeries.C (R := ℚ) b * PowerSeries.X ^ j)) =
      PowerSeries.coeff m Y - a * (if j ≤ m then PowerSeries.coeff (m - j) Y else 0) -
        (if m = 0 then 1 else 0) + b * (if m = j then 1 else 0) := by
    intro m
    have e : Y * (1 - PowerSeries.C (R := ℚ) a * PowerSeries.X ^ j) -
        (1 - PowerSeries.C (R := ℚ) b * PowerSeries.X ^ j) =
        Y - PowerSeries.C (R := ℚ) a * (Y * PowerSeries.X ^ j) - 1 +
          PowerSeries.C (R := ℚ) b * PowerSeries.X ^ j := by ring
    rw [e, map_add, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  constructor
  · intro m hm1 hmj
    have h1 := hc m (by omega)
    rw [expand, ite_eq_right (show ¬ (j ≤ m) by omega), ite_eq_right (show ¬ (m = 0) by omega),
      ite_eq_right (show ¬ (m = j) by omega)] at h1
    linarith
  · have h1 := hc j (by omega)
    rw [expand, ite_eq_left le_rfl, Nat.sub_self, ite_eq_right (show ¬ (j = 0) by omega), ite_eq_left rfl,
      hY0] at h1
    linarith

/-! ## C. Extraction of the first non-integral exponent -/

theorem extraction19 (S : Finset ℕ) (hS : ∀ δ ∈ S, 1 ≤ δ) (r : ℕ → ℚ) (v : ℕ) (hv : 0 < v)
    (ep em : ℕ → ℕ) (hvr : ∀ δ ∈ S, (v : ℚ) * r δ = (ep δ : ℚ) - (em δ : ℚ))
    (D : ℕ → PowerSeries ℤ)
    (hD : ∀ δ ∈ S, PowerSeries.coeff 0 (D δ) = 1 ∧
      (∀ m, 1 ≤ m → m < δ → PowerSeries.coeff m (D δ) = 0) ∧ PowerSeries.coeff δ (D δ) = -1)
    (H₀ : PowerSeries ℚ) (hH0 : PowerSeries.coeff 0 H₀ = 1) (hint : IntegralSeries H₀)
    (hrel : H₀ ^ v * PowerSeries.map (Int.castRingHom ℚ) (∏ δ ∈ S, D δ ^ em δ) =
      PowerSeries.map (Int.castRingHom ℚ) (∏ δ ∈ S, D δ ^ ep δ)) :
    ∀ δ ∈ S, ∃ k : ℤ, r δ = k := by
  classical
  by_contra hbad
  push Not at hbad
  -- the least divisor with a non-integral exponent
  have hne : (S.filter (fun δ => ∀ k : ℤ, r δ ≠ k)).Nonempty := by
    obtain ⟨δ, hδ, hk⟩ := hbad
    exact ⟨δ, Finset.mem_filter.2 ⟨hδ, hk⟩⟩
  set j := (S.filter (fun δ => ∀ k : ℤ, r δ ≠ k)).min' hne with hjdef
  have hjbad : j ∈ S.filter (fun δ => ∀ k : ℤ, r δ ≠ k) := Finset.min'_mem _ hne
  have hjS : j ∈ S := (Finset.mem_filter.1 hjbad).1
  have hjnot : ∀ k : ℤ, r j ≠ k := (Finset.mem_filter.1 hjbad).2
  have hj1 : 1 ≤ j := hS j hjS
  have hgood : ∀ δ ∈ S, δ < j → r δ = ((⌊r δ⌋ : ℤ) : ℚ) := by
    intro δ hδ hδj
    by_contra hc
    have hδbad : δ ∈ S.filter (fun δ => ∀ k : ℤ, r δ ≠ k) := by
      refine Finset.mem_filter.2 ⟨hδ, fun k hk => hc ?_⟩
      rw [hk, Int.floor_intCast]
    exact absurd (Finset.min'_le _ δ hδbad) (not_le.2 hδj)
  -- notation
  let Dq : ℕ → PowerSeries ℚ := fun δ => PowerSeries.map (Int.castRingHom ℚ) (D δ)
  let Iz : ℕ → PowerSeries ℤ := fun δ => PowerSeries.invOfUnit (D δ) 1
  let Iq : ℕ → PowerSeries ℚ := fun δ => PowerSeries.map (Int.castRingHom ℚ) (Iz δ)
  have hDcc : ∀ δ ∈ S, PowerSeries.constantCoeff (D δ) = ((1 : ℤˣ) : ℤ) := by
    intro δ hδ
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, (hD δ hδ).1, Units.val_one]
  have hDI : ∀ δ ∈ S, Dq δ * Iq δ = 1 := by
    intro δ hδ
    simp only [Dq, Iq, Iz]
    rw [← map_mul, PowerSeries.mul_invOfUnit _ _ (hDcc δ hδ), map_one]
  have hDq0 : ∀ δ ∈ S, PowerSeries.constantCoeff (Dq δ) = 1 := by
    intro δ hδ
    simp only [Dq]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, (hD δ hδ).1,
      map_one]
  have hIq0 : ∀ δ ∈ S, PowerSeries.constantCoeff (Iq δ) = 1 := by
    intro δ hδ
    have h := congrArg PowerSeries.constantCoeff (hDI δ hδ)
    rw [map_mul, hDq0 δ hδ, one_mul, map_one] at h
    exact h
  -- the split of S
  set Sl := S.filter (fun δ => δ < j) with hSl
  set Sg := S.filter (fun δ => ¬ δ < j) with hSg
  have hsplit : ∀ e : ℕ → ℕ, PowerSeries.map (Int.castRingHom ℚ) (∏ δ ∈ S, D δ ^ e δ) =
      (∏ δ ∈ Sl, Dq δ ^ e δ) * ∏ δ ∈ Sg, Dq δ ^ e δ := by
    intro e
    rw [map_prod]
    simp only [map_pow]
    exact (Finset.prod_filter_mul_prod_filter_not S (fun δ => δ < j) _).symm
  -- integer parts below j
  let kp : ℕ → ℕ := fun δ => (⌊r δ⌋).toNat
  let km : ℕ → ℕ := fun δ => (-⌊r δ⌋).toNat
  have hlowrel : ∀ δ ∈ Sl, km δ * v + ep δ = em δ + kp δ * v := by
    intro δ hδ
    obtain ⟨hδS, hδj⟩ := Finset.mem_filter.1 hδ
    have h1 := hvr δ hδS
    rw [hgood δ hδS hδj] at h1
    have h2 : ((⌊r δ⌋ : ℤ) : ℚ) = ((kp δ : ℕ) : ℚ) - ((km δ : ℕ) : ℚ) := by
      have := Int.toNat_sub_toNat_neg ⌊r δ⌋
      simp only [kp, km]
      exact_mod_cast this.symm
    rw [h2] at h1
    have h3 : ((km δ * v + ep δ : ℕ) : ℚ) = ((em δ + kp δ * v : ℕ) : ℚ) := by
      push_cast
      linear_combination -h1
    exact_mod_cast h3
  let G : PowerSeries ℚ := ∏ δ ∈ Sl, Dq δ ^ km δ * Iq δ ^ kp δ
  let Mm : PowerSeries ℚ := ∏ δ ∈ Sl, Dq δ ^ em δ
  let Mp : PowerSeries ℚ := ∏ δ ∈ Sl, Dq δ ^ ep δ
  let Lm : PowerSeries ℚ := ∏ δ ∈ Sg, Dq δ ^ em δ
  let Lp : PowerSeries ℚ := ∏ δ ∈ Sg, Dq δ ^ ep δ
  have hGv : G ^ v * Mp = Mm := by
    simp only [G, Mm, Mp]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro δ hδ
    have hδS := (Finset.mem_filter.1 hδ).1
    have e1 : (Dq δ ^ km δ * Iq δ ^ kp δ) ^ v * Dq δ ^ ep δ =
        Dq δ ^ (km δ * v + ep δ) * Iq δ ^ (kp δ * v) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]
      ring
    rw [e1, hlowrel δ hδ, pow_add, mul_assoc, ← mul_pow, hDI δ hδS, one_pow, mul_one]
  have hcMm : PowerSeries.constantCoeff Mm = 1 := by
    simp only [Mm]
    rw [map_prod]
    apply Finset.prod_eq_one
    intro δ hδ
    rw [map_pow, hDq0 δ (Finset.mem_filter.1 hδ).1, one_pow]
  have hMm0 : Mm ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcMm
    exact zero_ne_one hcMm
  -- the reduced series B = H₀ G
  let B : PowerSeries ℚ := H₀ * G
  have hBL : B ^ v * Lm = Lp := by
    have hrel' : H₀ ^ v * (Mm * Lm) = Mp * Lp := by
      have := hrel
      rw [hsplit em, hsplit ep] at this
      exact this
    apply mul_left_cancel₀ hMm0
    calc Mm * (B ^ v * Lm) = G ^ v * (H₀ ^ v * (Mm * Lm)) := by simp only [B]; ring
      _ = G ^ v * (Mp * Lp) := by rw [hrel']
      _ = (G ^ v * Mp) * Lp := by ring
      _ = Mm * Lp := by rw [hGv]
  have hBint : IntegralSeries B := by
    obtain ⟨h₀, hh₀⟩ := exists_lift_of_integral hint
    refine integral_of_lift (g := h₀ * ∏ δ ∈ Sl, D δ ^ km δ * Iz δ ^ kp δ) ?_
    rw [map_mul, hh₀, map_prod]
    simp only [B, G, Dq, Iq, map_mul, map_pow]
  have hB0 : PowerSeries.coeff 0 B = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [B, G]
    rw [map_mul, map_prod, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hH0, one_mul]
    apply Finset.prod_eq_one
    intro δ hδ
    have hδS := (Finset.mem_filter.1 hδ).1
    rw [map_mul, map_pow, map_pow, hDq0 δ hδS, hIq0 δ hδS, one_pow, one_pow, one_mul]
  -- congruences above j
  have hjSg : j ∈ Sg := Finset.mem_filter.2 ⟨hjS, lt_irrefl j⟩
  have hge : ∀ δ ∈ Sg, j ≤ δ := fun δ hδ => not_lt.1 (Finset.mem_filter.1 hδ).2
  have hDg : ∀ δ ∈ Sg, PowerSeries.coeff 0 (D δ) = 1 ∧
      (∀ m, 1 ≤ m → m < δ → PowerSeries.coeff m (D δ) = 0) ∧
        PowerSeries.coeff δ (D δ) = -1 := fun δ hδ => hD δ (Finset.mem_filter.1 hδ).1
  have hLm := Cg19.prod_ge Sg j hj1 hjSg hge D hDg em
  have hLp := Cg19.prod_ge Sg j hj1 hjSg hge D hDg ep
  have hY : Cg19 (j + 1) (B ^ v * (1 - PowerSeries.C (R := ℚ) (em j : ℚ) * PowerSeries.X ^ j))
      (1 - PowerSeries.C (R := ℚ) (ep j : ℚ) * PowerSeries.X ^ j) := by
    have h1 : Cg19 (j + 1) (B ^ v * (1 - PowerSeries.C (R := ℚ) (em j : ℚ) * PowerSeries.X ^ j))
        (B ^ v * Lm) := (Cg19.refl _ (B ^ v)).mul hLm.symm
    rw [hBL] at h1
    exact h1.trans hLp
  have hBv0 : PowerSeries.coeff 0 (B ^ v) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hB0, one_pow]
  obtain ⟨hlow, hjc⟩ := Cg19.eval (B ^ v) (em j : ℚ) (ep j : ℚ) j hj1 hBv0 hY
  have hjf : PowerSeries.coeff j (B ^ v) = -((v : ℚ) * r j) := by
    rw [hjc, hvr j hjS]
    ring
  obtain ⟨z, hz⟩ := _root_.Concordance91C.int_of_first_exponent B v j hv hj1
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hB0) hBint hlow (r j) hjf
  exact hjnot z hz

/-! ## D. Scaling a congruence modular unit by a nonzero constant -/

theorem unit_const_mul19 (Γ : Subgroup SL(2,ℤ)) (f : UpperHalfPlane → ℂ)
    (hu : Batch86.IsCongruenceModularUnit Γ f) (c : ℂ) (hc : c ≠ 0) :
    Batch86.IsCongruenceModularUnit Γ (fun z => c * f z) := by
  obtain ⟨hL, hf, hne, hinv, hmer⟩ := hu
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · intro z
    apply UpperHalfPlane.mdifferentiableAt_iff.mpr
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hf z)).const_mul c
  · intro z
    exact mul_ne_zero hc (hne z)
  · intro B hB z
    show c * f (B • z) = c * f z
    rw [hinv B hB z]
  · intro B
    obtain ⟨w, hw, hp, hm⟩ := hmer B
    refine ⟨w, hw, (fun x => congrArg (fun y : ℂ => c * y) (hp x)), ?_⟩
    have hc' : MeromorphicAt
        ((fun _ : ℂ => c) * cuspFunction (w : ℝ) (fun z : UpperHalfPlane => f (B • z))) 0 :=
      (MeromorphicAt.const c 0).mul hm
    apply hc'.congr
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Pi.mul_apply]
    unfold UpperHalfPlane.cuspFunction
    rw [Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hx,
      Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hx]
    rfl

/-! ## E. Common denominator -/

theorem common_denominator19 (S : Finset ℕ) (r : ℕ → ℚ) :
    ∃ v : ℕ, 0 < v ∧ ∃ ep em : ℕ → ℕ,
      ∀ δ ∈ S, (v : ℚ) * r δ = (ep δ : ℚ) - (em δ : ℚ) := by
  classical
  refine ⟨∏ δ ∈ S, (r δ).den,
    Finset.prod_pos (fun δ _ => Nat.pos_of_ne_zero (r δ).den_nz), ?_⟩
  let e : ℕ → ℤ := fun δ => (r δ).num * ((∏ δ' ∈ S.erase δ, (r δ').den : ℕ) : ℤ)
  refine ⟨fun δ => (e δ).toNat, fun δ => (-(e δ)).toNat, ?_⟩
  intro δ hδ
  beta_reduce
  have h1 : (((e δ).toNat : ℕ) : ℚ) - (((-(e δ)).toNat : ℕ) : ℚ) = ((e δ : ℤ) : ℚ) := by
    have := Int.toNat_sub_toNat_neg (e δ)
    exact_mod_cast this
  rw [h1]
  simp only [e]
  rw [← Finset.mul_prod_erase S (fun δ => (r δ).den) hδ]
  push_cast
  have hq := Rat.mul_den_eq_num (r δ)
  linear_combination (∏ x ∈ S.erase δ, ((r x).den : ℚ)) * hq

/-! ## F. MAIN THEOREM -/

/-- **Theorem 1.9, necessity of condition (i) (Paper I V2).**
    If the generalized eta product `G_r` defines a meromorphic modular function on
    `X₀(N)_ℂ`, then every exponent `r_δ` is an integer. -/
theorem paperI_theorem_1_9_necessary_i : Theorem19NecessaryI := by
  intro N hN r ell hl hf
  classical
  have hS : ∀ δ ∈ N.divisors, 1 ≤ δ := fun δ hδ => Nat.pos_of_mem_divisors hδ
  obtain ⟨hII, -, -⟩ := necessary_ii_iii_iv ell hl N hN r hf
  obtain ⟨k, hk⟩ := hII
  obtain ⟨v, hv, ep, em, hvr⟩ := common_denominator19 N.divisors r
  have hst : ((k.toNat : ℕ) : ℤ) = (((-k).toNat : ℕ) : ℤ) + k := by
    have := Int.toNat_sub_toNat_neg k
    omega
  set s := (-k).toNat with hs
  set t := k.toNat with ht
  -- analytic input (EulerFourier19)
  have hRan := regRoot19_analytic ell hl N r k hk s t hst v hv ep em hvr
  have hRper := regRoot19_periodic ell hl N r k hk s
  have hrel := fourier_relation19 ell hl N r k hk s t hst v hv ep em hvr
  set R := regRoot19 ell N r s with hR
  set A := qExpansion 1 R with hAdef
  set Pm := ∏ δ ∈ N.divisors, eulerSeries19 δ ^ em δ with hPm
  set Pp := ∏ δ ∈ N.divisors, eulerSeries19 δ ^ ep δ with hPp
  have hcc : ∀ e : ℕ → ℕ,
      PowerSeries.constantCoeff (∏ δ ∈ N.divisors, eulerSeries19 δ ^ e δ) = 1 := by
    intro e
    rw [map_prod]
    apply Finset.prod_eq_one
    intro δ hδ
    rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (eulerSeries19_low δ (hS δ hδ)).1, one_pow]
  have hW : Pm * PowerSeries.invOfUnit Pm 1 = 1 :=
    PowerSeries.mul_invOfUnit Pm 1 (by rw [hPm, hcc em, Units.val_one])
  set W := PowerSeries.invOfUnit Pm 1 with hWdef
  set U : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) (Pp * W) with hU
  have hAU : A ^ v = PowerSeries.X ^ (v * t) * U := by
    calc A ^ v = A ^ v * PowerSeries.map (Int.castRingHom ℂ) (Pm * W) := by
          rw [hW, map_one, mul_one]
      _ = (A ^ v * PowerSeries.map (Int.castRingHom ℂ) Pm) *
            PowerSeries.map (Int.castRingHom ℂ) W := by rw [map_mul, mul_assoc]
      _ = PowerSeries.X ^ (v * t) * U := by
          rw [hrel, hU, map_mul]
          ring
  have hU0 : PowerSeries.constantCoeff U = 1 := by
    rw [hU, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hPp, hcc ep, hWdef,
      PowerSeries.constantCoeff_invOfUnit]
    simp
  obtain ⟨A₀, hA, hA₀⟩ := factor_X_pow19 A U v t hv (by rw [hU0]; exact one_ne_zero) hAU
  set c := PowerSeries.constantCoeff A₀ with hcdef
  have hcv : c ^ v = 1 := by
    have h := congrArg PowerSeries.constantCoeff hA₀
    rw [map_pow, hU0] at h
    exact h
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow hv.ne'] at hcv
    exact zero_ne_one hcv
  set A₁ := PowerSeries.C (R := ℂ) c⁻¹ * A₀ with hA₁
  have hA₁0 : PowerSeries.coeff 0 A₁ = 1 := by
    rw [hA₁, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hcdef,
      inv_mul_cancel₀ hc]
  set Q : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (Pp * W) with hQ
  have hUQ : U = PowerSeries.map (Rat.castHom ℂ) Q := by
    apply PowerSeries.ext
    intro n
    rw [hU, hQ, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    simp
  have hA₁v : A₁ ^ v = PowerSeries.map (Rat.castHom ℂ) Q := by
    rw [hA₁, mul_pow, hA₀, ← map_pow, inv_pow, hcv, inv_one, map_one, one_mul, hUQ]
  obtain ⟨H₀, hH₀⟩ := rational_root19 A₁ Q v hv hA₁0 hA₁v
  have hH₀v : H₀ ^ v = Q := by
    apply PowerSeries.ext
    intro n
    have h1 : PowerSeries.map (Rat.castHom ℂ) (H₀ ^ v) = PowerSeries.map (Rat.castHom ℂ) Q := by
      rw [map_pow, hH₀, hA₁v]
    have h2 := congrArg (PowerSeries.coeff n) h1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h2
    exact (Rat.castHom ℂ).injective h2
  have hH₀0 : PowerSeries.coeff 0 H₀ = 1 := by
    have h1 := congrArg (PowerSeries.coeff 0) hH₀
    rw [PowerSeries.coeff_map, hA₁0] at h1
    exact (Rat.castHom ℂ).injective (h1.trans (map_one _).symm)
  -- Theorem 1.10 for the congruence modular unit c⁻¹ · G_r on Γ₀(N)
  have hu := unit_const_mul19 _ _ (genEta_unit_of_X0 ell hl N (by omega) r hf) c⁻¹
    (inv_ne_zero hc)
  obtain ⟨⟨L, hL, hΓ⟩, hfd, _, hinv, hmer⟩ := hu
  have : NeZero L := ⟨hL.ne'⟩
  have hlc : AnalyticAt ℂ (cuspFunction 1 (lift19 (fun _ : ℂ => c⁻¹))) 0 :=
    lift19_analytic _ analyticAt_const
  have e : ((fun z : UpperHalfPlane => Periodic.qParam ((1 : ℕ) : ℝ) (z : ℂ) ^ s) *
      fun z : UpperHalfPlane =>
        (fun z : UpperHalfPlane => c⁻¹ * genEtaH ell N r z) ((1 : SL(2,ℤ)) • z)) =
      lift19 (fun _ : ℂ => c⁻¹) * R := by
    funext z
    simp only [Pi.mul_apply, one_smul, Nat.cast_one, lift19, hR, regRoot19]
    ring
  have hper' : Periodic (((fun z : UpperHalfPlane => Periodic.qParam ((1 : ℕ) : ℝ) (z : ℂ) ^ s) *
      fun z : UpperHalfPlane =>
        (fun z : UpperHalfPlane => c⁻¹ * genEtaH ell N r z) ((1 : SL(2,ℤ)) • z)) ∘
        UpperHalfPlane.ofComplex) (((1 : ℕ) : ℝ) : ℂ) := by
    rw [e]
    intro x
    have h1 := hRper x
    simp only [Function.comp_apply, Pi.mul_apply, lift19, Nat.cast_one] at h1 ⊢
    rw [h1]
  have ha' : AnalyticAt ℂ (cuspFunction ((1 : ℕ) : ℝ)
      ((fun z : UpperHalfPlane => Periodic.qParam ((1 : ℕ) : ℝ) (z : ℂ) ^ s) *
        fun z : UpperHalfPlane =>
          (fun z : UpperHalfPlane => c⁻¹ * genEtaH ell N r z) ((1 : SL(2,ℤ)) • z))) 0 := by
    rw [e, Nat.cast_one, UpperHalfPlane.cuspFunction_mul hlc.continuousAt hRan.continuousAt]
    exact hlc.mul hRan
  have hq' : qExpansion ((1 : ℕ) : ℝ)
      ((fun z : UpperHalfPlane => Periodic.qParam ((1 : ℕ) : ℝ) (z : ℂ) ^ s) *
        fun z : UpperHalfPlane =>
          (fun z : UpperHalfPlane => c⁻¹ * genEtaH ell N r z) ((1 : SL(2,ℤ)) • z)) =
      PowerSeries.map (Rat.castHom ℂ) (PowerSeries.X ^ t * H₀) := by
    rw [e, Nat.cast_one, UpperHalfPlane.qExpansion_mul hlc hRan, lift_const_qExpansion19,
      ← hAdef, hA, map_mul, map_pow, PowerSeries.map_X, hH₀, hA₁]
    ring
  obtain ⟨D, hD, hInt⟩ := Batch85G.paperI_theorem_1_10_analytic
    (CongruenceSubgroup.Gamma0 N) L 1 hΓ
    (fun z : UpperHalfPlane => c⁻¹ * genEtaH ell N r z) hfd hinv hmer 1 s
    (PowerSeries.X ^ t * H₀) hper' ha' hq'
  have hbdX : BoundedDenominators (PowerSeries.X ^ t * H₀) := bd_of_R3 _ ⟨D, hD, hInt⟩
  have hbd : BoundedDenominators H₀ := by
    obtain ⟨d, hd, hdn⟩ := hbdX
    refine ⟨d, hd, fun n => ?_⟩
    obtain ⟨z, hz⟩ := hdn (n + t)
    refine ⟨z, ?_⟩
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (show t ≤ n + t by omega),
      Nat.add_sub_cancel] at hz
    exact hz
  -- Gauss lemma: H₀ is integral
  have hintv : IntegralSeries (H₀ ^ v) := by
    rw [hH₀v, hQ]
    exact integral_of_lift (g := Pp * W) rfl
  have hintH : IntegralSeries H₀ := integral_of_pow_integral H₀ v hv hH₀0 hbd hintv
  have hrelQ : H₀ ^ v * PowerSeries.map (Int.castRingHom ℚ) Pm =
      PowerSeries.map (Int.castRingHom ℚ) Pp := by
    rw [hH₀v, hQ, ← map_mul, mul_assoc, mul_comm W Pm, hW, mul_one]
  -- extraction of the first non-integral exponent
  exact extraction19 N.divisors hS r v hv ep em hvr eulerSeries19
    (fun δ hδ => eulerSeries19_low δ (hS δ hδ)) H₀ hH₀0 hintH hrelQ

#print axioms extraction19
#print axioms paperI_theorem_1_9_necessary_i

end FinalProof.Concordance91C
