import Dedekind.PaperI_Lemma51Arithmetic

namespace FinalProof.Lemma51Invariance

open Complex
open scoped Real

/-- Test 33 supplies the integer period required by Test 48. -/
private theorem level_mod24 (m : ℕ) (hm : m.Coprime 6) : m ^ 4 % 24 = 1 := by
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp
    (hm.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (hm.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have h := eta_fourth_power_mod48_33 m (by omega) (by omega)
  omega

private theorem int_period (N : ℕ) (hN : N % 24 = 1) (z : ℂ)
    (hz : 0 < z.im) (k : ℤ) :
    actualEtaQuotient33 N (z + (k : ℂ)) = actualEtaQuotient33 N z := by
  have per : Function.Periodic (fun n : ℤ => actualEtaQuotient33 N (z + n)) 1 := by
    intro n
    simpa [add_assoc] using
      actualEtaQuotient33_add_one_48 N hN (z + n) (by simpa using hz)
  simpa using per.int_mul k 0

/-- At a normalized matrix, the analytic factors from Test 51 coincide. -/
private theorem positive_sector (m a b c d : ℕ) (hm : 1 < m) (hm6 : m.Coprime 6)
    (hc : 0 < c) (hd6 : d.Coprime 6) (hdet : a * d = m ^ 4 * b * c + 1)
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (hact : w * (((m ^ 4 * c : ℕ) : ℂ) * z + d) = (a : ℂ) * z + b) :
    actualEtaQuotient33 (m ^ 4) w = actualEtaQuotient33 (m ^ 4) z := by
  let N := m ^ 4
  have hN : 0 < N := pow_pos (by omega : 0 < m) 4
  obtain ⟨hg, hk⟩ := eta_conjugate_pair_51 N a b c d hN hc hdet z hz
  obtain ⟨j, hj⟩ := Lemma51Arithmetic.phase_mod24 m a b c d hm hm6 hc hd6 hdet
  change phiPositive a (N * b) c d - phiPositive a b (N * c) d = 24 * (j : ℚ) at hj
  -- The exponents differ by an integer multiple of 2πi.
  have equal_phase :
      cexp (π * I * ((phiPositive a (N * b) c d - 3 : ℚ) : ℂ) / 12) =
      cexp (π * I * ((phiPositive a b (N * c) d - 3 : ℚ) : ℂ) / 12) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨j, ?_⟩
    have e := congrArg (fun q : ℚ => (q : ℂ)) hj
    push_cast at e ⊢
    linear_combination ((π : ℂ) * I / 12) * e
  -- The common automorphy denominator has strictly positive imaginary part.
  have nonzero : ((N * c : ℕ) : ℂ) * z + d ≠ 0 := by
    intro h
    have hpos := mul_pos (show 0 < ((N * c : ℕ) : ℝ) by exact_mod_cast Nat.mul_pos hN hc) hz
    have t : 0 < (((N * c : ℕ) : ℂ) * z + d).im := by simpa [Complex.mul_im] using hpos
    rw [h] at t
    exact (lt_irrefl (0 : ℝ)) t
  have w_eq : w = ((a : ℂ) * z + b) / (((N * c : ℕ) : ℂ) * z + d) :=
    (eq_div_iff nonzero).2 hact
  unfold EtaPhase48 at hg hk
  change ModularForm.eta ((N : ℂ) * w) / ModularForm.eta w =
    ModularForm.eta ((N : ℂ) * z) / ModularForm.eta z
  apply (div_eq_div_iff (ModularForm.eta_ne_zero hw) (ModularForm.eta_ne_zero hz)).2
  rw [w_eq, eta_scaled_action_51, hk, hg, equal_phase, ← eta_sqrt_match_51]
  ring

/-- Integer entries of a normalized matrix, converted to Test 51's natural entries. -/
private theorem nonnegative_sector (m : ℕ) (hm : 1 < m) (hm6 : m.Coprime 6)
    (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d)
    (hd6 : d.toNat.Coprime 6) (hdet : a * d - b * ((m ^ 4 : ℕ) : ℤ) * c = 1)
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (hact : w * (((m : ℂ) ^ 4 * c) * z + d) = (a : ℂ) * z + b) :
    actualEtaQuotient33 (m ^ 4) w = actualEtaQuotient33 (m ^ 4) z := by
  lift a to ℕ using ha
  lift b to ℕ using hb
  lift c to ℕ using hc.le
  lift d to ℕ using hd
  have detZ : (a : ℤ) * d = ((m ^ 4 * b * c : ℕ) : ℤ) + 1 := by
    push_cast at hdet ⊢
    linear_combination hdet
  apply positive_sector m a b c d hm hm6 (by exact_mod_cast hc) (by simpa using hd6)
    (by exact_mod_cast detZ) z w hz hw
  simpa using hact

private theorem raised_pos (x C : ℤ) (hC : 0 < C) : 0 < x + C * (x ^ 2 + 5) := by
  have h1 : 1 ≤ C := by omega
  nlinarith [sq_nonneg (2 * x + 1), mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg x)]

/-- For determinant one, the explicit right shift d^2+5 makes the last entry a unit mod 6. -/
private theorem raised_coprime (a b C d : ℤ) (det : a * d - b * C = 1)
    (hD : 0 ≤ d + C * (d ^ 2 + 5)) : (d + C * (d ^ 2 + 5)).toNat.Coprime 6 := by
  -- This exhaustive identity in ZMod 6 applies to the reductions of arbitrary integer entries.
  have units : ∀ A B X Y : ZMod 6, A * Y - B * X = 1 → (Y + X * (Y ^ 2 + 5)) ^ 2 = 1 := by decide
  have modDet := congrArg (fun n : ℤ => (n : ZMod 6)) det
  push_cast at modDet
  have sq := units _ _ _ _ modDet
  apply (ZMod.isUnit_iff_coprime _ 6).mp
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hD]
  push_cast
  exact isUnit_iff_exists_inv.mpr ⟨_, by simpa [pow_two] using sq⟩

/-- Normalize by T^ell * gamma * T^k and transfer its invariance back to the original point. -/
private theorem positive_lower (m : ℕ) (hm : 1 < m) (hm6 : m.Coprime 6)
    (a b C d : ℤ) (hC : 0 < C) (hlevel : ((m ^ 4 : ℕ) : ℤ) ∣ C)
    (det : a * d - b * C = 1) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (act : w * ((C : ℂ) * z + d) = (a : ℂ) * z + b) :
    actualEtaQuotient33 (m ^ 4) w = actualEtaQuotient33 (m ^ 4) z := by
  let k := d ^ 2 + 5
  let ell := a ^ 2 + 5
  let D := d + C * k
  let A := a + C * ell
  let B := b + a * k + ell * D
  have hD : 0 < D := raised_pos d C hC
  have hA : 0 < A := raised_pos a C hC
  have hD6 : D.toNat.Coprime 6 := raised_coprime a b C d det hD.le
  have det' : A * D - B * C = 1 := by
    dsimp only [A, B, D]
    linear_combination det
  have hB : 0 ≤ B := by
    by_contra! hn
    have hBC := mul_neg_of_neg_of_pos hn hC
    have hAD := mul_pos hA hD
    omega
  obtain ⟨c, hc⟩ := hlevel
  have hn : 0 < ((m ^ 4 : ℕ) : ℤ) := by exact_mod_cast pow_pos (by omega : 0 < m) 4
  have hcpos : 0 < c := pos_of_mul_pos_right (hc ▸ hC) hn.le
  have det'' : A * D - B * ((m ^ 4 : ℕ) : ℤ) * c = 1 := by
    rw [mul_assoc, ← hc]
    exact det'
  let z' := z - (k : ℂ)
  let w' := w + (ell : ℂ)
  have hz' : 0 < z'.im := by simpa [z'] using hz
  have hw' : 0 < w'.im := by simpa [w'] using hw
  have act' : w' * ((C : ℂ) * z' + (D : ℂ)) = (A : ℂ) * z' + (B : ℂ) := by
    dsimp only [w', z', A, B, D]
    push_cast
    linear_combination act
  have levelC := congrArg (fun x : ℤ => (x : ℂ)) hc
  push_cast at levelC
  rw [levelC] at act'
  have h := nonnegative_sector m hm hm6 A B c D hA.le hB hcpos hD.le hD6 det''
    z' w' hz' hw' act'
  have hN := level_mod24 m hm6
  have right := int_period (m ^ 4) hN z hz (-k)
  have left := int_period (m ^ 4) hN w hw ell
  change actualEtaQuotient33 (m ^ 4) w' = actualEtaQuotient33 (m ^ 4) w at left
  exact left.symm.trans (h.trans (by simpa [z', sub_eq_add_neg] using right))

/-- A simultaneous sign change preserves the action. A triangular matrix acts by translation. -/
private theorem signed_sector (m : ℕ) (hm : 1 < m) (hm6 : m.Coprime 6)
    (a b C d : ℤ) (hlevel : ((m ^ 4 : ℕ) : ℤ) ∣ C)
    (det : a * d - b * C = 1) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (act : w * ((C : ℂ) * z + d) = (a : ℂ) * z + b) :
    actualEtaQuotient33 (m ^ 4) w = actualEtaQuotient33 (m ^ 4) z := by
  rcases lt_trichotomy C 0 with hC | hC | hC
  · apply positive_lower m hm hm6 (-a) (-b) (-C) (-d) (by omega)
      (dvd_neg.mpr hlevel) (by simpa using det) z w hz hw
    push_cast
    linear_combination - act
  · subst C
    obtain h | h := Int.mul_eq_one_iff_eq_one_or_neg_one.mp (show a * d = 1 by simpa using det)
    · obtain ⟨rfl, rfl⟩ := h
      have e : w = z + (b : ℂ) := by simpa using act
      rw [e]
      exact int_period _ (level_mod24 m hm6) z hz b
    · obtain ⟨rfl, rfl⟩ := h
      have e : w = z + ((-b : ℤ) : ℂ) := by
        push_cast at act ⊢
        linear_combination - act
      rw [e]
      exact int_period _ (level_mod24 m hm6) z hz (-b)
  · exact positive_lower m hm hm6 a b C d hC hlevel det z w hz hw act

/-- The invariance assertion of Paper I, Lemma 5.1 for the analytic eta quotient on all of Γ₀(m⁴). -/
theorem actual_eta_quotient_invariant (m : ℕ) (hm : 1 < m) (hm6 : m.Coprime 6)
    (γ : ↥(actualGamma0_44_R3 m)) (z : UpperHalfPlane) :
    actualEtaQuotient33 (m ^ 4) (actualGamma0Action_44_R3 m γ z : ℂ) =
      actualEtaQuotient33 (m ^ 4) (z : ℂ) := by
  obtain ⟨g, hg⟩ := γ
  let w : UpperHalfPlane := g • z
  have frac : (w : ℂ) =
      ((g.1 0 0 : ℂ) * (z : ℂ) + g.1 0 1) / ((g.1 1 0 : ℂ) * (z : ℂ) + g.1 1 1) := by
    simpa [w] using UpperHalfPlane.coe_specialLinearGroup_apply g z
  have hden : (g.1 1 0 : ℂ) * (z : ℂ) + g.1 1 1 ≠ 0 := by
    intro he
    have e : (w : ℂ) = 0 := by rw [frac, he, div_zero]
    exact (ne_of_gt w.im_pos) (congrArg Complex.im e)
  have hlevel := (actualGamma0_mem_44_R3 m g).mp hg
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (g.1 1 0) (m ^ 4)).mp hlevel
  have det : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  exact signed_sector m hm hm6 _ _ _ _ hdvd det z w z.im_pos w.im_pos
    ((eq_div_iff hden).mp frac)

end FinalProof.Lemma51Invariance

#print axioms FinalProof.Lemma51Invariance.actual_eta_quotient_invariant
