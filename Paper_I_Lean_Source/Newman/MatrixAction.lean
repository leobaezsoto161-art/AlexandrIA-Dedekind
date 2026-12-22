import Newman.CharacterDescent
import Mathlib.Tactic

open Complex
open scoped BigOperators Real
open FinalProof.Newman76H FinalProof.Newman76I FinalProof.Newman76J
namespace FinalProof.Newman76K
set_option maxHeartbeats 4000000

/-- Euclidean representative of a signed denominator. -/
def residue (N : ℕ) (d : ℤ) : ℕ := (d % (N : ℤ)).toNat

noncomputable def signedCharacter (N : ℕ) (r : ℕ → ℤ) (k d : ℤ) : ℤ :=
  levelCharacter N r k (residue N d)

theorem residue_cast (N : ℕ) (d : ℤ) (hN : 0 < N) :
    (residue N d : ℤ) = d % (N : ℤ) := by
  unfold residue
  exact Int.toNat_of_nonneg (Int.emod_nonneg d (by exact_mod_cast (Nat.ne_of_gt hN)))

theorem residue_coprime (N : ℕ) (d : ℤ) (hN : 0 < N)
    (hc : d.gcd (N : ℤ) = 1) : N.Coprime (residue N d) := by
  change N.gcd (residue N d) = 1
  rw [Nat.gcd_comm, ← Int.gcd_natCast_natCast, residue_cast N d hN, Int.gcd_emod, hc]

/-- A determinant-one relation proves the required unit condition, even for signed entries. -/
theorem bezout_gcd (d n a b : ℤ) (h : a*d-b*n=1) : d.gcd n = 1 := by
  have hd := Int.gcd_dvd_left d n
  have hn := Int.gcd_dvd_right d n
  have hh : (↑(d.gcd n) : ℤ) ∣ a*d-b*n := dvd_sub (dvd_mul_of_dvd_right hd a) (dvd_mul_of_dvd_right hn b)
  rw [h] at hh
  have hh' : d.gcd n ∣ (1 : ℕ) := by exact_mod_cast hh
  exact Nat.dvd_one.mp hh'

theorem signed_character_nat (N d : ℕ) (r : ℕ → ℤ) (k : ℤ)
    (hN : 0 < N) (hc : N.Coprime d)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k) :
    signedCharacter N r k (d : ℤ) = levelCharacter N r k d := by
  have hg : (d : ℤ).gcd (N : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast, Nat.gcd_comm]; exact hc
  have hr := residue_coprime N (d : ℤ) hN hg
  have hm : residue N (d : ℤ) = d % N := by
    apply Int.ofNat_injective
    change (residue N (d : ℤ) : ℤ) = (↑(d % N) : ℤ)
    rw [residue_cast N (d : ℤ) hN, Int.natCast_emod]
  unfold signedCharacter
  apply level_character_periodic N _ _ r k hN hr hc _ hA hB hR
  rw [hm, Nat.mod_mod]

theorem signed_character_one (N : ℕ) (r : ℕ → ℤ) (k : ℤ) (hN : 0 < N)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k) :
    signedCharacter N r k 1 = 1 := by
  have h := signed_character_nat N 1 r k hN (by simp) hA hB hR
  simpa only [Nat.cast_one, level_character_one] using h

theorem signed_character_periodic (N : ℕ) (r : ℕ → ℤ) (k d t : ℤ) :
    signedCharacter N r k (d+(N : ℤ)*t) = signedCharacter N r k d := by
  unfold signedCharacter residue
  rw [Int.add_mul_emod_self_left]

theorem signed_character_mul (N : ℕ) (r : ℕ → ℤ) (k d e : ℤ)
    (hN : 0 < N) (hd : d.gcd (N : ℤ) = 1) (he : e.gcd (N : ℤ) = 1)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k) :
    signedCharacter N r k (d*e) = signedCharacter N r k d * signedCharacter N r k e := by
  have hd' := residue_coprime N d hN hd
  have he' := residue_coprime N e hN he
  have hc : N.Coprime (residue N d * residue N e) :=
    (Nat.coprime_mul_iff_left.mpr ⟨hd'.symm,he'.symm⟩).symm
  have hm : residue N (d*e) = (residue N d * residue N e) % N := by
    apply Int.ofNat_injective
    change (residue N (d*e) : ℤ) = (↑((residue N d * residue N e) % N) : ℤ)
    rw [residue_cast N (d*e) hN, Int.natCast_emod, Int.natCast_mul,
      residue_cast N d hN, residue_cast N e hN, Int.mul_emod]
  have hcast : signedCharacter N r k (d*e) =
      signedCharacter N r k ((residue N d * residue N e : ℕ) : ℤ) := by
    unfold signedCharacter
    congr 1
  rw [hcast, signed_character_nat N _ r k hN hc hA hB hR,
    level_character_mul N _ _ r k hN hd' he' hA hB hR]; rfl

/-- A positive odd representative can be obtained by a right translation at level c. -/
theorem positive_odd_shift (c : ℕ) (d : ℤ) (hc : 0 < c) (hg : d.gcd (c : ℤ) = 1) :
    ∃ (e : ℕ) (t : ℤ), 0 < e ∧ Odd e ∧ (e : ℤ) = d+(c : ℤ)*t := by
  let u := residue c d
  have hu : c.Coprime u := residue_coprime c d hc hg
  have hbase : (u : ℤ)+(c : ℤ)*(d/(c : ℤ))=d := by
    dsimp [u]
    rw [residue_cast c d hc]
    exact Int.emod_add_mul_ediv d (c : ℤ)
  obtain ⟨ho, _, _⟩ := odd_lift_spec c u hu
  have hp : 0 < oddLift c u := by obtain ⟨q,hq⟩ := ho; omega
  by_cases h : u % 2 = 1
  · refine ⟨oddLift c u, -(d/(c : ℤ)), hp, ho, ?_⟩
    unfold oddLift
    rw [ite_eq_left h]
    linear_combination hbase
  · refine ⟨oddLift c u, 1-(d/(c : ℤ)), hp, ho, ?_⟩
    unfold oddLift
    rw [ite_eq_right h, Nat.cast_add]
    linear_combination hbase

/-- The positive-c theorem now allows all signed values of d. -/
theorem positive_c_transform (N v : ℕ) (a b d k : ℤ) (r : ℕ → ℤ)
    (hN : 0 < N) (hv : 0 < v)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k)
    (hdet : a*d-b*(↑(N*v) : ℤ)=1) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (hact : w*((↑(N*v) : ℂ)*z+(d : ℂ))=(a : ℂ)*z+(b : ℂ)) :
    etaQuotient N r w = (signedCharacter N r k d : ℂ)*((↑(N*v) : ℂ)*z+(d : ℂ))^k*etaQuotient N r z := by
  obtain ⟨e,t,he,ho,hs⟩ := positive_odd_shift (N*v) d (Nat.mul_pos hN hv) (bezout_gcd d _ a b hdet)
  let b' : ℤ := b+a*t
  have hdet' : a*(e : ℤ)-b'*(↑(N*v) : ℤ)=1 := by
    rw [hs]; dsimp [b']
    push_cast at hdet ⊢
    linear_combination hdet
  have hg : (N*v).Coprime e := FinalProof.Newman76F.determinant_coprime a b' (N*v) e hdet'
  have hNc : N.Coprime e := (Nat.coprime_mul_iff_left.mp hg).1
  have hsC : (e : ℂ)=(d : ℂ)+(↑(N*v) : ℂ)*(t : ℂ) := by exact_mod_cast hs
  have hden : (↑(N*v) : ℂ)*(z-(t : ℂ))+(e : ℂ)=(↑(N*v) : ℂ)*z+(d : ℂ) := by rw [hsC]; ring
  have hact' : w*((↑(N*v) : ℂ)*(z-(t : ℂ))+(e : ℂ))=(a : ℂ)*(z-(t : ℂ))+(b' : ℂ) := by
    rw [hden,hact]; dsimp [b']; push_cast; ring
  have hz' : 0 < (z-(t : ℂ)).im := by simpa using hz
  have hf := finite_eta_quotient_character N v e a b' k r hN hv he ho hA hB hR hdet' _ w hz' hw hact'
  have hper : etaQuotient N r (z-(t : ℂ))=etaQuotient N r z := by
    simpa [sub_eq_add_neg] using quotient_add_int N r hA (-t) z
  have hshift : (e : ℤ)=d+(N : ℤ)*((v : ℤ)*t) := by
    rw [hs]; push_cast; ring
  have hchi : signedCharacter N r k d = jacobiSym (characterNumerator N r k) e := by
    calc
      _ = signedCharacter N r k (e : ℤ) := by rw [hshift, signed_character_periodic]
      _ = levelCharacter N r k e := signed_character_nat N e r k hN hNc hA hB hR
      _ = _ := level_character_odd N e r k hNc ho
  rw [hden,hper,← hchi] at hf
  exact hf

/-- The central sign follows from the lower shear and minus its inverse. -/
theorem signed_character_minus_one (N : ℕ) (r : ℕ → ℤ) (k : ℤ)
    (hN : 0 < N) (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k) :
    (signedCharacter N r k (-1) : ℂ) = (-1 : ℂ)^k := by
  let U : ℂ := (N : ℂ)*I+1
  have hu : U ≠ 0 := by
    dsimp [U]; exact FinalProof.den_ne_50 N 1 hN I (by simp)
  let w : ℂ := I/U
  have hw : 0 < w.im := by
    dsimp [w,U]
    rw [Complex.div_im]
    have hre : ((N : ℂ)*I+1).re = 1 := by simp [Complex.mul_re]
    rw [hre]; simp only [Complex.I_im, Complex.I_re, one_mul, zero_mul, zero_div, sub_zero]
    exact div_pos zero_lt_one (Complex.normSq_pos.mpr (by simpa [U] using hu))
  have hact : w*U=I := div_mul_cancel₀ _ hu
  have h1 := positive_c_transform N 1 1 0 1 k r hN (by decide) hA hB hR
    (by simp) I w (by simp) hw (by simpa [U] using hact)
  have hact' : I*((N : ℂ)*w-1) = -w := by
    have hh : w*((N : ℂ)*I+1)=I := hact
    linear_combination hh
  have h2 := positive_c_transform N 1 (-1) 0 (-1) k r hN (by decide) hA hB hR
    (by simp) w I hw (by simp) (by simpa [sub_eq_add_neg] using hact')
  simp only [Nat.mul_one, Int.cast_one, Int.cast_neg] at h1 h2
  have hsign := signed_character_one N r k hN hA hB hR
  rw [hsign, Int.cast_one, one_mul] at h1
  have hden : ((N : ℂ)*w + -1)*U = -1 := by
    dsimp [w,U]; field_simp [show (N : ℂ)*I+1 ≠ 0 from hu] ; ring
  have hprod : ((N : ℂ)*w + -1)^k*U^k = (-1 : ℂ)^k := by rw [← mul_zpow,hden]
  change etaQuotient N r w = U^k*etaQuotient N r I at h1
  rw [h1] at h2
  have hmul : etaQuotient N r I =
      ((signedCharacter N r k (-1) : ℂ)*(-1 : ℂ)^k)*etaQuotient N r I := by
    calc
      _ = _ := h2
      _ = _ := by rw [← hprod]; ring
  have hunit : (1 : ℂ) = (signedCharacter N r k (-1) : ℂ)*(-1 : ℂ)^k :=
    mul_right_cancel₀ (quotient_ne_zero N r I (by simp)) (by simpa only [one_mul] using hmul)
  have hs : (-1 : ℂ)^k*(-1 : ℂ)^k=1 := by rw [← mul_zpow]; norm_num
  calc
    (signedCharacter N r k (-1) : ℂ) = ((signedCharacter N r k (-1) : ℂ)*(-1 : ℂ)^k)*(-1 : ℂ)^k := by rw [mul_assoc, hs, mul_one]
    _ = (-1 : ℂ)^k := by rw [← hunit, one_mul]

theorem signed_character_neg (N : ℕ) (r : ℕ → ℤ) (k d : ℤ)
    (hN : 0 < N) (hd : d.gcd (N : ℤ) = 1)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k) :
    (signedCharacter N r k (-d) : ℂ) = (-1 : ℂ)^k*(signedCharacter N r k d : ℂ) := by
  have h := signed_character_mul N r k (-1) d hN (by simp) hd hA hB hR
  rw [neg_one_mul] at h
  rw [h, Int.cast_mul, signed_character_minus_one N r k hN hA hB hR]

/-- Unrestricted matrix action: all signed entries, including c=0. -/
theorem unrestricted_matrix_transform (N : ℕ) (a b c d k : ℤ) (r : ℕ → ℤ)
    (hN : 0 < N) (hc : (N : ℤ) ∣ c)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k)
    (hdet : a*d-b*c=1) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (hact : w*((c : ℂ)*z+(d : ℂ))=(a : ℂ)*z+(b : ℂ)) :
    etaQuotient N r w = (signedCharacter N r k d : ℂ)*((c : ℂ)*z+(d : ℂ))^k*etaQuotient N r z := by
  obtain ⟨v,hv⟩ := hc
  have hNc : (0 : ℤ) < N := by exact_mod_cast hN
  have hdg : d.gcd (N : ℤ)=1 := by
    apply bezout_gcd d (N : ℤ) a (b*v)
    rw [hv] at hdet
    linear_combination hdet
  have hs : (-1 : ℂ)^k*(-1 : ℂ)^k=1 := by rw [← mul_zpow]; norm_num
  rcases lt_trichotomy 0 v with hp | h0 | hn
  · let q := v.toNat
    have hq : (q : ℤ)=v := Int.toNat_of_nonneg hp.le
    have hqp : 0 < q := by omega
    have hcast : (↑(N*q) : ℤ)=c := by rw [Nat.cast_mul,hq, hv]
    have hcastC : (↑(N*q) : ℂ)=(c : ℂ) := by exact_mod_cast hcast
    have hf := positive_c_transform N q a b d k r hN hqp hA hB hR
      (by rw [hcast]; exact hdet) z w hz hw (by rw [hcastC]; exact hact)
    rwa [hcastC] at hf
  · have hc0 : c=0 := by rw [hv, ← h0]; ring
    rw [hc0, mul_zero, sub_zero] at hdet
    have hdvd : d ∣ (1 : ℤ) := ⟨a, by linear_combination -hdet⟩
    have hds : d=1 ∨ d= -1 := by
      by_cases h : 0 ≤ d
      · exact Or.inl (Int.eq_one_of_dvd_one h hdvd)
      · have hh : -d=1 := Int.eq_one_of_dvd_one (by omega) (by simpa using hdvd)
        exact Or.inr (by omega)
    rcases hds with hd | hd
    · have ha : a=1 := by rw [hd,mul_one] at hdet; exact hdet
      have he : w=z+(b : ℂ) := by simpa [hc0,hd,ha] using hact
      rw [he, quotient_add_int N r hA b, hd, hc0]
      simp [signed_character_one N r k hN hA hB hR]
    · have ha : a= -1 := by rw [hd,mul_neg_one] at hdet; omega
      have he : w=z-(b : ℂ) := by
        simp [hc0,hd,ha] at hact
        linear_combination -hact
      rw [he, show z-(b : ℂ)=z+((-b : ℤ) : ℂ) by simp [sub_eq_add_neg], quotient_add_int N r hA (-b), hd, hc0]
      simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_neg, Int.cast_one,
        signed_character_minus_one N r k hN hA hB hR, hs, one_mul]
  · let q := (-v).toNat
    have hq : (q : ℤ)= -v := Int.toNat_of_nonneg (by omega)
    have hqp : 0 < q := by omega
    have hcast : (↑(N*q) : ℤ)= -c := by rw [Nat.cast_mul,hq,hv]; ring
    have hcastC : (↑(N*q) : ℂ)= -(c : ℂ) := by exact_mod_cast hcast
    have hdet' : (-a)*(-d)-(-b)*(↑(N*q) : ℤ)=1 := by rw [hcast]; linear_combination hdet
    have hact' : w*((↑(N*q) : ℂ)*z+((-d : ℤ) : ℂ))=((-a : ℤ) : ℂ)*z+((-b : ℤ) : ℂ) := by
      rw [hcastC]; push_cast; linear_combination -hact
    have hf := positive_c_transform N q (-a) (-b) (-d) k r hN hqp hA hB hR hdet' z w hz hw hact'
    rw [hcastC, signed_character_neg N r k d hN hdg hA hB hR] at hf
    have hden : -(c : ℂ)*z+((-d : ℤ) : ℂ) = (-1 : ℂ)*((c : ℂ)*z+(d : ℂ)) := by push_cast; ring
    rw [hden,mul_zpow] at hf
    calc
      _ = _ := hf
      _ = _ := by calc
        _ = ((-1 : ℂ)^k*(-1 : ℂ)^k)*((signedCharacter N r k d : ℂ)*((c : ℂ)*z+(d : ℂ))^k*etaQuotient N r z) := by ring
        _ = _ := by rw [hs,one_mul]

/-- The explicit fractional-linear action, with upper-half-plane preservation proved. -/
theorem fractional_linear_transform (N : ℕ) (a b c d k : ℤ) (r : ℕ → ℤ)
    (hN : 0 < N) (hc : (N : ℤ) ∣ c)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k)
    (hdet : a*d-b*c=1) (z : ℂ) (hz : 0 < z.im) :
    0 < (((a : ℂ)*z+(b : ℂ))/((c : ℂ)*z+(d : ℂ))).im ∧
    etaQuotient N r (((a : ℂ)*z+(b : ℂ))/((c : ℂ)*z+(d : ℂ))) =
      (signedCharacter N r k d : ℂ)*((c : ℂ)*z+(d : ℂ))^k*etaQuotient N r z := by
  let U : ℂ := (c : ℂ)*z+(d : ℂ)
  let V : ℂ := (a : ℂ)*z+(b : ℂ)
  have huim : U.im = (c : ℝ)*z.im := by simp [U,Complex.mul_im]
  have hu : U ≠ 0 := by
    intro h
    have hci : (c : ℝ)*z.im=0 := by rw [← huim,h]; simp
    have hcR : (c : ℝ)=0 := (mul_eq_zero.mp hci).resolve_right (ne_of_gt hz)
    have hcZ : c=0 := by exact_mod_cast hcR
    have hdZ : d=0 := by
      have hdC : (d : ℂ)=0 := by simpa [U,hcZ] using h
      exact_mod_cast hdC
    simp [hcZ,hdZ] at hdet
  have hw : 0 < (V/U).im := by
    have hdetR : (a : ℝ)*(d : ℝ)-(b : ℝ)*(c : ℝ)=1 := by exact_mod_cast hdet
    have hvim : V.im = (a : ℝ)*z.im := by simp [V,Complex.mul_im]
    have hvre : V.re = (a : ℝ)*z.re+(b : ℝ) := by simp [V,Complex.mul_re]
    have hure : U.re = (c : ℝ)*z.re+(d : ℝ) := by simp [U,Complex.mul_re]
    rw [Complex.div_im,hvim,hvre,huim,hure,← sub_div]
    have hnum : (a : ℝ)*z.im*((c : ℝ)*z.re+(d : ℝ))-((a : ℝ)*z.re+(b : ℝ))*((c : ℝ)*z.im) = z.im := by
      calc
        _ = ((a : ℝ)*(d : ℝ)-(b : ℝ)*(c : ℝ))*z.im := by ring
        _ = _ := by rw [hdetR,one_mul]
    rw [hnum]
    exact div_pos hz (Complex.normSq_pos.mpr hu)
  exact ⟨hw, unrestricted_matrix_transform N a b c d k r hN hc hA hB hR hdet z (V/U) hz hw (div_mul_cancel₀ _ hu)⟩

end FinalProof.Newman76K
