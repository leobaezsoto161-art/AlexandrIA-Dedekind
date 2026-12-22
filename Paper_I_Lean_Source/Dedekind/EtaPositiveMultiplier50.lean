
import Dedekind.EtaLTransformation49
import Dedekind.RademacherIntegrality35

/-!
MODULE C — REVISION 1

Positive-matrix eta multiplier theorem.

Correction:
The final rewrite in closure_rightL_50 can already
discharge the goal. Use <;> ring rather than a
subsequent standalone ring tactic.

No sorry, new axioms, or assumed eta invariance.
-/

open Complex
open scoped Real

namespace FinalProof

def EtaPhase50 (a b c d : ℕ) (θ : ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im →
    ModularForm.eta
      (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) =
      cexp θ *
        Complex.sqrt ((c : ℂ) * z + d) *
        ModularForm.eta z

noncomputable def thetaPhi50 (a b c d : ℕ) : ℂ :=
  (π : ℂ) * I *
    ((phiPositive a b c d - 3 : ℚ) : ℂ) / 12

theorem den_im_50 (c d : ℕ) (hc : 0 < c)
    (z : ℂ) (hz : 0 < z.im) :
    0 < ((c : ℂ) * z + d).im := by
  have h :
      ((c : ℂ) * z + d).im = (c : ℝ) * z.im := by
    simp [Complex.mul_im]
  rw [h]
  exact mul_pos (by exact_mod_cast hc) hz

theorem den_ne_50 (c d : ℕ) (hc : 0 < c)
    (z : ℂ) (hz : 0 < z.im) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h
  have := den_im_50 c d hc z hz
  rw [h] at this
  simp at this

theorem sqrt_mul_50 (u v : ℂ)
    (hu : 0 < u.im) (hv : 0 < v.im)
    (huv : 0 < (u * v).im) :
    Complex.sqrt u * Complex.sqrt v =
      Complex.sqrt (u * v) := by
  obtain ⟨hu2, hur, hui⟩ := sqrt_facts_48 u hu
  obtain ⟨hv2, hvr, hvi⟩ := sqrt_facts_48 v hv
  obtain ⟨hw2, hwr, hwi⟩ :=
    sqrt_facts_48 (u * v) huv
  have ha :
      (Complex.sqrt u * Complex.sqrt v) ^ 2 =
        u * v := by
    rw [mul_pow, hu2, hv2]
  have haim :
      0 < (Complex.sqrt u * Complex.sqrt v).im := by
    rw [Complex.mul_im]
    nlinarith [
      mul_pos hur hvi,
      mul_pos hui hvr
    ]
  have hsum_im :
      0 < (Complex.sqrt u * Complex.sqrt v +
        Complex.sqrt (u * v)).im := by
    rw [Complex.add_im]
    linarith
  have hsum :
      Complex.sqrt u * Complex.sqrt v +
        Complex.sqrt (u * v) ≠ 0 := by
    intro h
    rw [h] at hsum_im
    simp at hsum_im
  have hprod :
      (Complex.sqrt u * Complex.sqrt v -
        Complex.sqrt (u * v)) *
      (Complex.sqrt u * Complex.sqrt v +
        Complex.sqrt (u * v)) = 0 := by
    have e : ∀ a b : ℂ,
        (a - b) * (a + b) = a ^ 2 - b ^ 2 := by
      intro a b
      ring
    rw [e, ha, hw2]
    ring
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hsum

theorem closure_rightT_50
    (a b c d : ℕ) (θ : ℂ)
    (hM : EtaPhase50 a b c d θ)
    (b2 d2 : ℕ)
    (hb2 : b2 = b + a)
    (hd2 : d2 = d + c) :
    EtaPhase50 a b2 c d2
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
  rw [e1, h, ← e2, eta_add_one_48, Complex.exp_add]
  ring

theorem closure_leftT_50
    (a b c d : ℕ) (θ : ℂ)
    (hc : 0 < c)
    (hM : EtaPhase50 a b c d θ)
    (n a2 b2 : ℕ)
    (ha2 : a2 = a + n * c)
    (hb2 : b2 = b + n * d) :
    EtaPhase50 a2 b2 c d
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
    field_simp
    ring
  rw [e1, eta_add_nat_48, h, Complex.exp_add]
  ring

theorem closure_rightL_50
    (a b c d : ℕ) (θ : ℂ)
    (hc : 0 < c)
    (hM : EtaPhase50 a b c d θ)
    (a2 c2 : ℕ)
    (ha2 : a2 = a + b)
    (hc2 : c2 = c + d) :
    EtaPhase50 a2 b c2 d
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
      field_simp
      ring
    rw [
      h1, Complex.sub_im, Complex.one_im,
      Complex.inv_im, zero_sub, neg_div, neg_neg
    ]
    exact div_pos hz1
      (Complex.normSq_pos.mpr hz1ne)
  have h := hM (z / (z + 1)) hw
  have hL := eta_L_48 z hz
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
  have hs := sqrt_mul_50
    ((c : ℂ) * (z / (z + 1)) + d)
    (z + 1) hcw hz1
    (by rw [hdn]; exact hD)
  rw [hdn] at hs
  rw [harg, h, hL]
  have e :
      cexp θ *
        Complex.sqrt
          ((c : ℂ) * (z / (z + 1)) + d) *
          (cexp (-(π : ℂ) * I / 12) *
            Complex.sqrt (z + 1) *
            ModularForm.eta z) =
      cexp θ * cexp (-(π : ℂ) * I / 12) *
        (Complex.sqrt
          ((c : ℂ) * (z / (z + 1)) + d) *
          Complex.sqrt (z + 1)) *
          ModularForm.eta z := by
    ring
  -- Corrected: no standalone ring after the rewrite.
  rw [e, hs, Complex.exp_add]

theorem phi_L_pow_50
    (n : ℕ) (hn : 0 < n) :
    phiPositive 1 0 n 1 = 3 - (n : ℚ) := by
  have hs :=
    phi_right_shear_18 1 0 n 1 1 hn
  have e1 : (0 + 1 * 1 : ℕ) = 1 := by
    norm_num
  have e2 : (1 + n * 1 : ℕ) = n + 1 := by
    ring
  rw [e1, e2] at hs
  have hb := phi_boundary_35 n hn
  push_cast at hs
  linarith

theorem eta_L_pow_50 (k : ℕ) :
    EtaPhase50 1 0 (k + 1) 1
      (thetaPhi50 1 0 (k + 1) 1) := by
  induction k with
  | zero =>
    show EtaPhase50 1 0 1 1
      (thetaPhi50 1 0 1 1)
    exact fun z hz => eta_L_phase_48 z hz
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
    exact closure_rightL_50
      1 0 (k + 1) 1 _
      (by omega) ih
      1 (k + 1 + 1) (by omega) rfl

theorem eta_positive_theta_50 :
    ∀ n : ℕ, ∀ a b c d : ℕ,
      a + b + c + d = n →
      0 < c →
      a * d = b * c + 1 →
      EtaPhase50 a b c d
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
      exact eta_L_pow_50 k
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
        exact closure_rightT_50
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
                EtaPhase50 1 0 1 1
                  (thetaPhi50 1 0 1 1) :=
              fun z hz => eta_L_phase_48 z hz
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
            exact closure_leftT_50
              1 0 1 1 _
              (by norm_num) hL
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
            exact closure_rightL_50
              a' b c' d _ hc'pos ih'
              a c ha' hc'

theorem eta_positive_matrix_50
    (a b c d : ℕ)
    (hc : 0 < c)
    (hdet : a * d = b * c + 1)
    (z : ℂ) (hz : 0 < z.im) :
    EtaPhase48 a b c d z :=
  eta_positive_theta_50
    (a + b + c + d)
    a b c d rfl hc hdet z hz

#print axioms eta_positive_matrix_50

end FinalProof
