
import Dedekind.PaperI_ExactLogEta56
import Dedekind.EtaPositiveMultiplier50
import Dedekind.PaperI_Lemma52CanonicalLog54C1_R1
import Dedekind.SignedResidues

set_option maxHeartbeats 6000000

noncomputable section

open Complex
open scoped Real MatrixGroups

namespace FinalProof.LogRademacher57B

open FinalProof.ExactLog

/-- Exact logarithmic counterpart of Test 50's EtaPhase50. -/
def LogPhase57 (ell : ℂ → ℂ)
    (a b c d : ℕ) (θ : ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im →
    ell (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) =
      ell z + Complex.log ((c : ℂ) * z + d) / 2 + θ

theorem log_add_nat57 (ell : ℂ → ℂ)
    (hl : IsEtaLog ell) (n : ℕ)
    (z : ℂ) (hz : 0 < z.im) :
    ell (z + (n : ℂ)) =
      ell z + (π : ℂ) * I * (n : ℂ) / 12 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw : 0 < (z + (n : ℂ)).im := by
      simpa using hz
    have e :
        z + ((n + 1 : ℕ) : ℂ) =
          (z + (n : ℂ)) + 1 := by
      push_cast
      ring
    rw [e, eta_log_T_56 ell hl _ hw, ih]
    push_cast
    ring

/-- Rotation into the right half-plane fixes the logarithm branch. -/
theorem log_upper57 (u : ℂ) (hu : 0 < u.im) :
    Complex.log u =
      Complex.log (u / I) + (π : ℂ) / 2 * I := by
  have hre := div_I_re_pos_56 u hu
  have hn : u / I ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  obtain ⟨h1, h2⟩ := arg_bounds_rhp_56 (u / I) hre
  have h := log_mul_of_arg_56 (u / I) I hn Complex.I_ne_zero
    (by rw [Complex.arg_I]; linarith [Real.pi_pos])
    (by rw [Complex.arg_I]; linarith [Real.pi_pos])
  have e : u / I * I = u := by field_simp
  rw [e, Complex.log_I] at h
  exact h

/-- Imaginary-part bounds for the principal half-logarithm. -/
theorem half_log_bounds57 (u : ℂ) (hu : 0 < u.im) :
    0 ≤ (Complex.log u / 2).im ∧
      (Complex.log u / 2).im < π / 2 := by
  have h1 : 0 ≤ Complex.arg u :=
    Complex.arg_nonneg_iff.mpr hu.le
  have h2 : Complex.arg u < π := by
    rw [Complex.arg_lt_pi_iff]
    right
    exact hu.ne'
  have e :
      (Complex.log u / 2).im = Complex.arg u / 2 := by
    simp [Complex.log_im]
  rw [e]
  constructor <;> linarith

/-- Exact log-additivity in the sector already certified by
    sqrt_mul_50. No undetermined logarithmic branch integer. -/
theorem log_mul_half57 (u v : ℂ)
    (hu : 0 < u.im) (hv : 0 < v.im)
    (huv : 0 < (u * v).im) :
    Complex.log u / 2 + Complex.log v / 2 =
      Complex.log (u * v) / 2 := by
  have ne_of_im (x : ℂ) (hx : 0 < x.im) : x ≠ 0 := by
    intro h
    rw [h] at hx
    simp at hx
  have hs := sqrt_mul_50 u v hu hv huv
  rw [sqrt_eq_exp_48 u (ne_of_im u hu),
      sqrt_eq_exp_48 v (ne_of_im v hv),
      sqrt_eq_exp_48 (u * v) (ne_of_im _ huv),
      ← Complex.exp_add] at hs
  obtain ⟨hu1, hu2⟩ := half_log_bounds57 u hu
  obtain ⟨hv1, hv2⟩ := half_log_bounds57 v hv
  obtain ⟨hw1, hw2⟩ := half_log_bounds57 (u * v) huv
  have hA :
      Complex.log (Complex.exp
        (Complex.log u / 2 + Complex.log v / 2)) =
          Complex.log u / 2 + Complex.log v / 2 := by
    rw [Complex.log_exp]
    · simp only [Complex.add_im]
      linarith [Real.pi_pos]
    · simp only [Complex.add_im]
      linarith [Real.pi_pos]
  have hB :
      Complex.log (Complex.exp (Complex.log (u * v) / 2)) =
        Complex.log (u * v) / 2 := by
    rw [Complex.log_exp] <;> linarith [Real.pi_pos]
  exact hA.symm.trans ((congrArg Complex.log hs).trans hB)

/-- The lower elementary shear preserves the upper half-plane. -/
theorem lower_im57 (z : ℂ) (hz : 0 < z.im) :
    0 < (z / (z + 1)).im := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have hn : z + 1 ≠ 0 := by
    intro h
    rw [h] at hz1
    simp at hz1
  have e : z / (z + 1) = 1 - (z + 1)⁻¹ := by
    field_simp; ring
  rw [e, Complex.sub_im, Complex.one_im,
      Complex.inv_im, zero_sub, neg_div, neg_neg]
  exact div_pos hz1 (Complex.normSq_pos.mpr hn)

/-- Test 57-A's exact L law in the unrotated convention of Test 50. -/
theorem log_L57 (ell : ℂ → ℂ) (hl : IsEtaLog ell)
    (z : ℂ) (hz : 0 < z.im) :
    ell (z / (z + 1)) =
      ell z + Complex.log (z + 1) / 2 -
        (π : ℂ) * I / 12 := by
  have h := eta_log_L_56 ell hl z hz
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have hlog := log_upper57 (z + 1) hz1
  unfold L56 at h
  linear_combination h - hlog / 2

theorem log_L_phase57 (ell : ℂ → ℂ) (hl : IsEtaLog ell) :
    LogPhase57 ell 1 0 1 1 (thetaPhi50 1 0 1 1) := by
  intro z hz
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, add_zero]
  unfold thetaPhi50
  rw [phiPositive_L_48]
  norm_num
  have h := log_L57 ell hl z hz
  linear_combination h

theorem closure_rightT57
    (ell : ℂ → ℂ) (hl : IsEtaLog ell)
    (a b c d : ℕ) (θ : ℂ)
    (hM : LogPhase57 ell a b c d θ)
    (b2 d2 : ℕ)
    (hb2 : b2 = b + a)
    (hd2 : d2 = d + c) :
    LogPhase57 ell a b2 c d2
      (θ + 2 * π * I / 24) := by
  subst hb2 hd2
  intro z hz
  have hz' : 0 < (z + 1).im := by
    simpa using hz
  have h := hM (z + 1) hz'
  have e1 :
      ((a : ℂ) * z + ((b + a : ℕ) : ℂ)) /
        ((c : ℂ) * z + ((d + c : ℕ) : ℂ)) =
      ((a : ℂ) * (z + 1) + b) /
        ((c : ℂ) * (z + 1) + d) := by
    push_cast
    congr 1 <;> ring
  have e2 :
      (c : ℂ) * z + ((d + c : ℕ) : ℂ) =
        (c : ℂ) * (z + 1) + d := by
    push_cast
    ring
  rw [e1, h, ← e2, eta_log_T_56 ell hl z hz]
  ring

theorem closure_leftT57
    (ell : ℂ → ℂ) (hl : IsEtaLog ell)
    (a b c d : ℕ) (θ : ℂ)
    (hc : 0 < c)
    (hM : LogPhase57 ell a b c d θ)
    (hpos : ∀ z : ℂ, 0 < z.im →
      0 < (((a : ℂ) * z + b) /
        ((c : ℂ) * z + d)).im)
    (n a2 b2 : ℕ)
    (ha2 : a2 = a + n * c)
    (hb2 : b2 = b + n * d) :
    LogPhase57 ell a2 b2 c d
      (θ + 2 * π * I * n / 24) := by
  subst ha2 hb2
  intro z hz
  have hden := den_ne_50 c d hc z hz
  have h := hM z hz
  have e1 :
      (((a + n * c : ℕ) : ℂ) * z +
          ((b + n * d : ℕ) : ℂ)) /
          ((c : ℂ) * z + d) =
      ((a : ℂ) * z + b) /
          ((c : ℂ) * z + d) + (n : ℂ) := by
    push_cast
    field_simp; ring
  rw [e1, log_add_nat57 ell hl n _ (hpos z hz), h]
  ring

theorem closure_rightL57
    (ell : ℂ → ℂ) (hl : IsEtaLog ell)
    (a b c d : ℕ) (θ : ℂ)
    (hc : 0 < c)
    (hM : LogPhase57 ell a b c d θ)
    (a2 c2 : ℕ)
    (ha2 : a2 = a + b)
    (hc2 : c2 = c + d) :
    LogPhase57 ell a2 b c2 d
      (θ + (-(π : ℂ) * I / 12)) := by
  subst ha2 hc2
  intro z hz
  have hz1 : 0 < (z + 1).im := by
    simpa using hz
  have hz1ne : z + 1 ≠ 0 := by
    intro h
    rw [h] at hz1
    simp at hz1
  have hw : 0 < (z / (z + 1)).im := by
    have h1 :
        z / (z + 1) = 1 - (z + 1)⁻¹ := by
      field_simp; ring
    rw [
      h1, Complex.sub_im, Complex.one_im,
      Complex.inv_im, zero_sub, neg_div, neg_neg
    ]
    exact div_pos hz1
      (Complex.normSq_pos.mpr hz1ne)
  have h := hM (z / (z + 1)) hw
  have hL := log_L57 ell hl z hz
  have hcw :
      0 < ((c : ℂ) * (z / (z + 1)) + d).im :=
    den_im_50 c d hc _ hw
  have hcwne :
      (c : ℂ) * (z / (z + 1)) + d ≠ 0 := by
    intro h0
    rw [h0] at hcw
    simp at hcw
  have hD :
      0 < (((c + d : ℕ) : ℂ) * z + d).im :=
    den_im_50 (c + d) d (by omega) z hz
  have hwm :
      z / (z + 1) * (z + 1) = z := by
    field_simp
  have hn :
      ((a : ℂ) * (z / (z + 1)) + b) *
        (z + 1) =
      ((a + b : ℕ) : ℂ) * z + b := by
    calc
      ((a : ℂ) * (z / (z + 1)) + b) *
          (z + 1) =
          (a : ℂ) *
            (z / (z + 1) * (z + 1)) +
            b * (z + 1) := by ring
      _ = (a : ℂ) * z + b * (z + 1) := by
        rw [hwm]
      _ = ((a + b : ℕ) : ℂ) * z + b := by
        push_cast
        ring
  have hdn :
      ((c : ℂ) * (z / (z + 1)) + d) *
        (z + 1) =
      ((c + d : ℕ) : ℂ) * z + d := by
    calc
      ((c : ℂ) * (z / (z + 1)) + d) *
          (z + 1) =
          (c : ℂ) *
            (z / (z + 1) * (z + 1)) +
            d * (z + 1) := by ring
      _ = (c : ℂ) * z + d * (z + 1) := by
        rw [hwm]
      _ = ((c + d : ℕ) : ℂ) * z + d := by
        push_cast
        ring
  have harg :
      (((a + b : ℕ) : ℂ) * z + b) /
        (((c + d : ℕ) : ℂ) * z + d) =
      ((a : ℂ) * (z / (z + 1)) + b) /
        ((c : ℂ) * (z / (z + 1)) + d) := by
    rw [← hn, ← hdn,
      mul_div_mul_right _ _ hz1ne]

  have hs := log_mul_half57
    ((c : ℂ) * (z / (z + 1)) + d)
    (z + 1) hcw hz1
    (by rw [hdn]; exact hD)
  rw [hdn] at hs
  rw [harg, h, hL]
  linear_combination hs

theorem eta_L_pow57
    (ell : ℂ → ℂ) (hl : IsEtaLog ell) (k : ℕ) :
    LogPhase57 ell 1 0 (k + 1) 1
      (thetaPhi50 1 0 (k + 1) 1) := by
  induction k with
  | zero =>
    show LogPhase57 ell 1 0 1 1
      (thetaPhi50 1 0 1 1)
    exact log_L_phase57 ell hl
  | succ k ih =>
    have h1 :=
      phi_L_pow_50 (k + 1) (by omega)
    have h2 :=
      phi_L_pow_50 (k + 1 + 1) (by omega)
    have hθ :
        thetaPhi50 1 0 (k + 1 + 1) 1 =
          thetaPhi50 1 0 (k + 1) 1 +
            (-(π : ℂ) * I / 12) := by
      unfold thetaPhi50
      rw [h1, h2]
      push_cast
      ring
    rw [hθ]
    exact closure_rightL57 ell hl
      1 0 (k + 1) 1 _
      (by omega) ih
      1 (k + 1 + 1) (by omega) rfl

theorem eta_positive_theta57
    (ell : ℂ → ℂ) (hl : IsEtaLog ell) :
    ∀ n : ℕ, ∀ a b c d : ℕ,
      a + b + c + d = n →
      0 < c →
      a * d = b * c + 1 →
      LogPhase57 ell a b c d
        (thetaPhi50 a b c d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c d hn hc hdet
    have ha : 0 < a :=
      Nat.pos_of_ne_zero
        (by rintro rfl; omega)
    have hd : 0 < d :=
      Nat.pos_of_ne_zero
        (by rintro rfl; omega)
    rcases Nat.eq_zero_or_pos b with hb0 | hb
    · subst hb0
      have had : a * d = 1 := by
        simpa using hdet
      have ha1 : a = 1 :=
        Nat.dvd_one.mp (Dvd.intro d had)
      have hd1 : d = 1 :=
        Nat.dvd_one.mp (Dvd.intro_left a had)
      subst ha1
      subst hd1
      obtain ⟨k, rfl⟩ :
          ∃ k, c = k + 1 :=
        ⟨c - 1, by omega⟩
      exact eta_L_pow57 ell hl k
    · by_cases h1 : a ≤ b ∧ c ≤ d
      · obtain ⟨hab, hcd⟩ := h1
        obtain ⟨b', hb'⟩ :
            ∃ b', b = b' + a :=
          ⟨b - a, by omega⟩
        obtain ⟨d', hd'⟩ :
            ∃ d', d = d' + c :=
          ⟨d - c, by omega⟩
        have hdet' :
            a * d' = b' * c + 1 := by
          have h2 := hdet
          rw [hb', hd'] at h2
          nlinarith [h2]
        have hlt :
            a + b' + c + d' < n := by
          omega
        have ih' := ih
          (a + b' + c + d') hlt
          a b' c d' rfl hc hdet'
        have hs :=
          phi_right_shear_18
            a b' c d' 1 hc
        have e1 :
            b' + a * 1 = b := by
          omega
        have e2 :
            d' + c * 1 = d := by
          omega
        rw [e1, e2] at hs
        have hθ :
            thetaPhi50 a b c d =
              thetaPhi50 a b' c d' +
                2 * π * I / 24 := by
          unfold thetaPhi50
          rw [hs]
          push_cast
          ring
        rw [hθ]
        exact closure_rightT57 ell hl
          a b' c d' _ ih'
          b d hb' hd'
      · push Not at h1
        by_cases hab : a ≤ b
        · exfalso
          have hdc := h1 hab
          have m1 :
              a * d ≤ b * d :=
            Nat.mul_le_mul_right d hab
          have m2 :
              b * d < b * c :=
            mul_lt_mul_of_pos_left hdc hb
          linarith
        · have hba : b < a := by omega
          have hdc : d ≤ c := by
            by_contra hcon
            push Not at hcon
            have m := Nat.mul_le_mul
              (show b + 1 ≤ a by omega)
              (show c + 1 ≤ d by omega)
            nlinarith
          rcases hdc.eq_or_lt with hdc' | hdc'
          · obtain ⟨k, hk⟩ :
                ∃ k, a = b + k :=
              ⟨a - b, by omega⟩
            have hkc : k * c = 1 := by
              have h2 := hdet
              rw [hdc', hk] at h2
              nlinarith [h2]
            have hc1 : c = 1 :=
              Nat.dvd_one.mp
                (Dvd.intro_left k hkc)
            have hd1 : d = 1 := by
              omega
            have ha1 : a = b + 1 := by
              rw [hc1] at hkc
              omega
            subst hc1
            subst hd1
            have hL :
                LogPhase57 ell 1 0 1 1
                  (thetaPhi50 1 0 1 1) :=
              log_L_phase57 ell hl
            have hs :=
              phi_left_shear_18
                1 0 1 1 b (by norm_num)
            have e1 :
                1 + b * 1 = a := by
              omega
            have e2 :
                0 + b * 1 = b := by
              omega
            rw [e1, e2] at hs
            have hθ :
                thetaPhi50 a b 1 1 =
                  thetaPhi50 1 0 1 1 +
                    2 * π * I * b / 24 := by
              unfold thetaPhi50
              rw [hs]
              push_cast
              ring
            rw [hθ]
            exact closure_leftT57 ell hl
              1 0 1 1 _
              (by norm_num) hL
              (by intro z hz; simpa using lower_im57 z hz)
              b a b (by omega) (by omega)
          · obtain ⟨a', ha'⟩ :
                ∃ a', a = a' + b :=
              ⟨a - b, by omega⟩
            obtain ⟨c', hc'⟩ :
                ∃ c', c = c' + d :=
              ⟨c - d, by omega⟩
            have hc'pos : 0 < c' := by
              omega
            have hdet' :
                a' * d = b * c' + 1 := by
              have h2 := hdet
              rw [ha', hc'] at h2
              nlinarith [h2]
            have hlt :
                a' + b + c' + d < n := by
              omega
            have ih' := ih
              (a' + b + c' + d) hlt
              a' b c' d rfl hc'pos hdet'
            have hs :=
              phi_right_lower_shear_19
                a' b c' d 1 hb hc'pos hd hdet'
            have e1 :
                a' + b * 1 = a := by
              omega
            have e2 :
                c' + d * 1 = c := by
              omega
            rw [e1, e2] at hs
            have hθ :
                thetaPhi50 a b c d =
                  thetaPhi50 a' b c' d +
                    (-(π : ℂ) * I / 12) := by
              unfold thetaPhi50
              rw [hs]
              push_cast
              ring
            rw [hθ]
            exact closure_rightL57 ell hl
              a' b c' d _ hc'pos ih'
              a c ha' hc'



/-- The manuscript's signed Rademacher formula for c > 0. -/
def phiSigned57 (a _b c d : ℤ) : ℚ :=
  ((a : ℚ) + (d : ℚ)) / (c : ℚ) -
    12 * dedekindZ d c.toNat

theorem phi_signed_nat57 (a b c d : ℕ) :
    phiSigned57 (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) =
      phiPositive a b c d := by
  simp [phiSigned57, phiPositive, dedekindZ_nat_agrees]

/-- Transport the natural-entry induction to nonnegative
    integral matrices, with the manuscript's logarithm convention. -/
theorem positive_integer57
    (ell : ℂ → ℂ) (hl : IsEtaLog ell)
    (a b c d : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 ≤ d)
    (hdet : a * d - b * c = 1)
    (z w : ℂ) (hz : 0 < z.im)
    (hact : w * ((c : ℂ) * z + d) = (a : ℂ) * z + b) :
    ell w = ell z + L56 ((c : ℂ) * z + d) +
      (π : ℂ) * I * (phiSigned57 a b c d : ℂ) / 12 := by
  lift a to ℕ using ha
  lift b to ℕ using hb
  lift c to ℕ using hc.le
  lift d to ℕ using hd
  have hcN : 0 < c := by exact_mod_cast hc
  have detZ : (a : ℤ) * d = (b : ℤ) * c + 1 := by omega
  have detN : a * d = b * c + 1 := by exact_mod_cast detZ
  have h :=
    eta_positive_theta57 ell hl (a + b + c + d)
      a b c d rfl hcN detN z hz
  have hfrac :
      w = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) :=
    (eq_div_iff (den_ne_50 c d hcN z hz)).2
      (by simpa using hact)
  have hlog := log_upper57
    ((c : ℂ) * z + d) (den_im_50 c d hcN z hz)
  rw [← hfrac, hlog] at h
  rw [phi_signed_nat57]
  unfold thetaPhi50 at h
  unfold L56
  push_cast at h ⊢
  linear_combination h

/-- Same elementary positive-raising argument used by Test 53. -/
theorem raised_pos57 (x C : ℤ) (hC : 0 < C) :
    0 < x + C * (x ^ 2 + 5) := by
  have h1 : 1 ≤ C := by omega
  nlinarith [
    sq_nonneg (2 * x + 1),
    mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg x)
  ]

/-- Arbitrary signed entries, subject only to determinant one
    and positive lower-left entry. -/
theorem signed_exact57
    (ell : ℂ → ℂ) (hl : IsEtaLog ell)
    (a b C d : ℤ) (hC : 0 < C)
    (det : a * d - b * C = 1)
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (act : w * ((C : ℂ) * z + d) = (a : ℂ) * z + b) :
    ell w = ell z + L56 ((C : ℂ) * z + d) +
      (π : ℂ) * I * (phiSigned57 a b C d : ℂ) / 12 := by
  let k : ℤ := d ^ 2 + 5
  let r : ℤ := a ^ 2 + 5
  let D := d + C * k
  let A := a + C * r
  let B := b + a * k + r * D
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hD : 0 < D := raised_pos57 d C hC
  have hA : 0 < A := raised_pos57 a C hC
  have det' : A * D - B * C = 1 := by
    dsimp only [A, B, D]
    linear_combination det
  have hB : 0 ≤ B := by
    by_contra! hn
    have hBC := mul_neg_of_neg_of_pos hn hC
    have hAD := mul_pos hA hD
    omega

  -- T^r * M * T^k has nonnegative entries.
  let z' := z - (k : ℂ)
  let w' := w + (r : ℂ)

  have hz' : 0 < z'.im := by simpa [z'] using hz

  have act' :
      w' * ((C : ℂ) * z' + (D : ℂ)) =
        (A : ℂ) * z' + (B : ℂ) := by
    dsimp only [w', z', A, B, D]
    push_cast
    linear_combination act

  have h := positive_integer57 ell hl
    A B C D hA.le hB hC hD.le det' z' w' hz' act'

  -- Signed Dedekind periodicity, not a new reciprocity assumption.
  have hs :
      dedekindZ (d + C * k) C.toNat =
        dedekindZ d C.toNat := by
    rw [dedekindZ_external, dedekindZ_external]
    apply DedekindSum.ded_congr
    apply (Int.modEq_iff_add_fac).2
    refine ⟨-k, ?_⟩
    rw [Int.toNat_of_nonneg hC.le]
    ring

  have hCq : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'

  have hphase :
      phiSigned57 A B C D =
        phiSigned57 a b C d + (k : ℚ) + (r : ℚ) := by
    unfold phiSigned57
    dsimp only [A, D]
    rw [hs]
    push_cast
    field_simp [hCq]; ring

  have hden :
      (C : ℂ) * z' + (D : ℂ) = (C : ℂ) * z + d := by
    dsimp only [z', D]
    push_cast
    ring

  have hkcast : (k.toNat : ℂ) = (k : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg hk
  have hrcast : (r.toNat : ℂ) = (r : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg hr

  have hT1 := log_add_nat57 ell hl k.toNat z' hz'
  rw [hkcast] at hT1
  have ez : z' + (k : ℂ) = z := by
    dsimp only [z']
    ring
  rw [ez] at hT1

  have hT2 := log_add_nat57 ell hl r.toNat w hw
  rw [hrcast] at hT2
  change ell w' = ell w + (π : ℂ) * I * (r : ℂ) / 12 at hT2

  -- Exact cancellation of both logarithmic translation shifts.
  rw [hden, hphase] at h
  push_cast at h
  linear_combination h - hT2 - hT1

/-- Universal matrix statement corresponding to equation (1.12).
    This is stronger than selecting a single eta logarithm:
    the identity holds for every holomorphic eta logarithm. -/
theorem paper1_theorem_1_12
    (ell : ℂ → ℂ) (hl : IsEtaLog ell)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : 0 < M.1 1 0)
    (z : UpperHalfPlane) :
    ell ((M • z : UpperHalfPlane) : ℂ) - ell (z : ℂ) =
      Complex.log
        (((M.1 1 0 : ℂ) * (z : ℂ) + (M.1 1 1 : ℂ)) / I) / 2 +
      (π : ℂ) * I *
        (phiSigned57 (M.1 0 0) (M.1 0 1)
          (M.1 1 0) (M.1 1 1) : ℂ) / 12 := by
  let w : UpperHalfPlane := M • z
  have frac :
      (w : ℂ) =
        ((M.1 0 0 : ℂ) * (z : ℂ) + M.1 0 1) /
          ((M.1 1 0 : ℂ) * (z : ℂ) + M.1 1 1) := by
    simpa [w] using UpperHalfPlane.coe_specialLinearGroup_apply M z

  have hden :
      (M.1 1 0 : ℂ) * (z : ℂ) + M.1 1 1 ≠ 0 := by
    intro he
    have e : (w : ℂ) = 0 := by rw [frac, he, div_zero]
    exact (ne_of_gt w.im_pos) (congrArg Complex.im e)

  have det :
      M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using M.property

  have h := signed_exact57 ell hl
    (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1)
    hc det z w z.im_pos w.im_pos
    ((eq_div_iff hden).mp frac)

  unfold L56 at h
  change ell (w : ℂ) - ell (z : ℂ) = _
  linear_combination h

/-- Specialization to our actual fixed Test 54 logarithm. -/
theorem fixed_log_theorem_1_12
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : 0 < M.1 1 0) (z : UpperHalfPlane) :
    let ell := Lemma52Canonical.chosenEtaLog54C1
    ell ((M • z : UpperHalfPlane) : ℂ) - ell (z : ℂ) =
      Complex.log
        (((M.1 1 0 : ℂ) * (z : ℂ) + (M.1 1 1 : ℂ)) / I) / 2 +
      (π : ℂ) * I *
        (phiSigned57 (M.1 0 0) (M.1 0 1)
          (M.1 1 0) (M.1 1 1) : ℂ) / 12 :=
  paper1_theorem_1_12
    Lemma52Canonical.chosenEtaLog54C1
    ⟨Lemma52Canonical.chosenEtaLog54C1_spec.1,
      Lemma52Canonical.chosenEtaLog54C1_spec.2⟩ M hc z

end FinalProof.LogRademacher57B
