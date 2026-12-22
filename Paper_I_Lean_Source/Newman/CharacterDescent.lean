import Newman.Character
import Dedekind.EtaTranslation48
import Mathlib.Tactic

open Complex
open scoped BigOperators Real
open FinalProof.Newman76H FinalProof.Newman76I
namespace FinalProof.Newman76J
set_option maxHeartbeats 4000000

/-- The actual finite quotient has no zeros on the upper half-plane. -/
theorem quotient_ne_zero (N : ℕ) (r : ℕ → ℤ) (z : ℂ) (hz : 0 < z.im) :
    etaQuotient N r z ≠ 0 := by
  classical
  unfold etaQuotient
  apply Finset.prod_ne_zero_iff.mpr
  intro δ hδ
  have hδpos : 0 < δ := by
    have hh := divisor_factorization N δ hδ
    have hN := (Nat.mem_divisors.mp hδ).2
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hh
    exact hN hh.symm
  have hz' : 0 < ((δ : ℂ) * z).im := by simp [Complex.mul_im]; positivity
  exact zpow_ne_zero _ (ModularForm.eta_ne_zero hz')

/-- Use the certified eta translation law, with signed exponents intact. -/
theorem quotient_add_one (N : ℕ) (r : ℕ → ℤ) (hA : 24 ∣ firstSum N r) (z : ℂ) :
    etaQuotient N r (z+1) = etaQuotient N r z := by
  classical
  let E : ℕ → ℂ := fun δ => 2 * (π : ℂ) * I * (δ : ℂ) / 24
  have hf : ∀ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ)*(z+1)) ^ r δ =
      Complex.exp ((r δ : ℂ)*E δ) * ModularForm.eta ((δ : ℂ)*z)^r δ := by
    intro δ hδ
    have hs : (δ : ℂ)*(z+1) = (δ : ℂ)*z + (δ : ℂ) := by ring
    rw [hs, FinalProof.eta_add_nat_48]
    change (Complex.exp (E δ) * ModularForm.eta ((δ : ℂ)*z)) ^ r δ = _
    simp only [mul_zpow, Complex.exp_int_mul]
  have hsum : (∑ δ ∈ N.divisors, (r δ : ℂ)*E δ) =
      2 * (π : ℂ)*I*(firstSum N r : ℂ)/24 := by
    unfold firstSum
    push_cast
    unfold E
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro δ hδ
    ring
  obtain ⟨t, ht⟩ := hA
  have htC : (firstSum N r : ℂ) = 24*(t : ℂ) := by exact_mod_cast ht
  have hphase : Complex.exp (2 * (π : ℂ)*I*(firstSum N r : ℂ)/24) = 1 := by
    rw [htC]
    have h : 2*(π : ℂ)*I*(24*(t : ℂ))/24 = (t : ℂ)*(2*(π : ℂ)*I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  unfold etaQuotient
  calc
    (∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ)*(z+1))^r δ) =
      ∏ δ ∈ N.divisors, Complex.exp ((r δ : ℂ)*E δ)*ModularForm.eta ((δ : ℂ)*z)^r δ := Finset.prod_congr rfl hf
    _ = _ := by rw [Finset.prod_mul_distrib, ← Complex.exp_sum, hsum, hphase, one_mul]

theorem quotient_add_nat (N : ℕ) (r : ℕ → ℤ) (hA : 24 ∣ firstSum N r) (m : ℕ) (z : ℂ) :
    etaQuotient N r (z+(m : ℂ)) = etaQuotient N r z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : z+((m+1 : ℕ) : ℂ) = (z+(m : ℂ))+1 := by push_cast; ring
    rw [he, quotient_add_one N r hA, ih]

theorem quotient_add_int (N : ℕ) (r : ℕ → ℤ) (hA : 24 ∣ firstSum N r) (m : ℤ) (z : ℂ) :
    etaQuotient N r (z+(m : ℂ)) = etaQuotient N r z := by
  cases m with
  | ofNat n => simpa using quotient_add_nat N r hA n z
  | negSucc n =>
    have h := quotient_add_nat N r hA (n+1) (z+(Int.negSucc n : ℂ))
    have he : z+(Int.negSucc n : ℂ)+((n+1 : ℕ) : ℂ) = z := by
      simp [Int.cast_negSucc]; ring
    rw [he] at h
    exact h.symm

/-- Horizontal bridge: translation forces the Jacobi multiplier to descend.
    No reciprocity parity or conductor assertion is assumed. -/
theorem character_residue_invariance (N d e : ℕ) (r : ℕ → ℤ) (k : ℤ)
    (hN : 0 < N) (hd : Odd d) (he : Odd e) (hc : N.Coprime d)
    (hmod : d % N = e % N)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k) :
    jacobiSym (characterNumerator N r k) d = jacobiSym (characterNumerator N r k) e := by
  let t : ℤ := ((e/N : ℕ) : ℤ) - ((d/N : ℕ) : ℤ)
  have hshift : (e : ℤ) = (d : ℤ) + (N : ℤ)*t := by
    have hdv : ((d%N : ℕ) : ℤ)+(N : ℤ)*((d/N : ℕ) : ℤ) = (d : ℤ) := by exact_mod_cast Nat.mod_add_div d N
    have hev : ((e%N : ℕ) : ℤ)+(N : ℤ)*((e/N : ℕ) : ℤ) = (e : ℤ) := by exact_mod_cast Nat.mod_add_div e N
    rw [hmod] at hdv
    have hstep (x n p q y z : ℤ) (hy : x+n*p=y) (hz : x+n*q=z) :
        z = y+n*(q-p) := by linear_combination hy - hz
    exact hstep _ _ _ _ _ _ hdv hev
  let a : ℤ := Nat.gcdB N d
  let b : ℤ := -Nat.gcdA N d
  let b' : ℤ := b+a*t
  have hdet : a*(d : ℤ)-b*(N : ℤ)=1 := by
    have hh := Nat.gcd_eq_gcd_ab N d
    change N.gcd d = 1 at hc
    rw [hc] at hh
    norm_num at hh
    dsimp [a,b]
    linear_combination -hh
  have hdet' : a*(e : ℤ)-b'*(N : ℤ)=1 := by
    rw [hshift]
    dsimp [b']
    linear_combination hdet
  have hdpos : 0 < d := by obtain ⟨q,hq⟩ := hd; omega
  have hepos : 0 < e := by obtain ⟨q,hq⟩ := he; omega
  have hi : 0 < I.im := by simp
  have hit : 0 < (I+(t : ℂ)).im := by simp
  have hnz : (N : ℂ)*I+(e : ℂ) ≠ 0 := FinalProof.den_ne_50 N e hN I hi
  let w : ℂ := ((a : ℂ)*I+(b' : ℂ))/((N : ℂ)*I+(e : ℂ))
  have hw : 0 < w.im := by
    have hdetR : (a : ℝ)*(e : ℝ)-(b' : ℝ)*(N : ℝ)=1 := by exact_mod_cast hdet'
    unfold w
    rw [Complex.div_im]
    have hn1 : ((a : ℂ)*I+(b' : ℂ)).im = (a : ℝ) := by simp [Complex.mul_im]
    have hn2 : ((a : ℂ)*I+(b' : ℂ)).re = (b' : ℝ) := by simp [Complex.mul_re]
    have hd1 : ((N : ℂ)*I+(e : ℂ)).re = (e : ℝ) := by simp [Complex.mul_re]
    have hd2 : ((N : ℂ)*I+(e : ℂ)).im = (N : ℝ) := by simp [Complex.mul_im]
    rw [hn1, hn2, hd1, hd2, ← sub_div, hdetR]
    exact div_pos zero_lt_one (Complex.normSq_pos.mpr hnz)
  have hact' : w*((N : ℂ)*I+(e : ℂ)) = (a : ℂ)*I+(b' : ℂ) := by
    dsimp [w]
    exact div_mul_cancel₀ _ hnz
  have hsC : (e : ℂ) = (d : ℂ)+(N : ℂ)*(t : ℂ) := by exact_mod_cast hshift
  have hden : (N : ℂ)*(I+(t : ℂ))+(d : ℂ) = (N : ℂ)*I+(e : ℂ) := by rw [hsC]; ring
  have hact : w*((N : ℂ)*(I+(t : ℂ))+(d : ℂ)) = (a : ℂ)*(I+(t : ℂ))+(b : ℂ) := by
    rw [hden, hact']
    unfold b'
    push_cast
    ring
  have h1 := finite_eta_quotient_character N 1 d a b k r hN (by decide) hdpos hd hA hB hR
    (by simpa only [Nat.mul_one] using hdet) (I+(t : ℂ)) w hit hw (by simpa only [Nat.mul_one] using hact)
  have h2 := finite_eta_quotient_character N 1 e a b' k r hN (by decide) hepos he hA hB hR
    (by simpa only [Nat.mul_one] using hdet') I w hi hw (by simpa only [Nat.mul_one] using hact')
  simp only [Nat.mul_one] at h1 h2
  rw [hden, quotient_add_int N r hA] at h1
  have hJ : (jacobiSym (characterNumerator N r k) d : ℂ) = (jacobiSym (characterNumerator N r k) e : ℂ) :=
    mul_right_cancel₀ (zpow_ne_zero k hnz) (mul_right_cancel₀ (quotient_ne_zero N r I hi) (h1.symm.trans h2))
  exact_mod_cast hJ

/-- Explicit odd representative of every unit, including even residues at odd levels. -/
def oddLift (N d : ℕ) : ℕ := if d % 2 = 1 then d else d+N

theorem odd_lift_spec (N d : ℕ) (hc : N.Coprime d) :
    Odd (oddLift N d) ∧ N.Coprime (oddLift N d) ∧ oddLift N d % N = d % N := by
  unfold oddLift
  split_ifs with h
  · exact ⟨⟨d/2, by omega⟩, hc, rfl⟩
  · have hNodd : N % 2 = 1 := by
      by_contra hn
      have h2 : 2 ∣ N.gcd d := Nat.dvd_gcd (by omega) (by omega)
      change N.gcd d = 1 at hc
      rw [hc] at h2
      omega
    exact ⟨⟨(d+N)/2, by omega⟩, Nat.coprime_add_self_right.mpr hc, by simp⟩

/-- A concrete representative-level character, zero off the units. -/
noncomputable def levelCharacter (N : ℕ) (r : ℕ → ℤ) (k : ℤ) (d : ℕ) : ℤ :=
  if N.Coprime d then jacobiSym (characterNumerator N r k) (oddLift N d) else 0

theorem level_character_odd (N d : ℕ) (r : ℕ → ℤ) (k : ℤ) (hc : N.Coprime d) (hd : Odd d) :
    levelCharacter N r k d = jacobiSym (characterNumerator N r k) d := by
  have h : d % 2 = 1 := by obtain ⟨q,hq⟩ := hd; omega
  simp [levelCharacter, hc, oddLift, h]

theorem level_character_periodic (N d e : ℕ) (r : ℕ → ℤ) (k : ℤ)
    (hN : 0 < N) (hc : N.Coprime d) (hec : N.Coprime e) (hmod : d%N=e%N)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k) :
    levelCharacter N r k d = levelCharacter N r k e := by
  obtain ⟨hd, hdc, hdm⟩ := odd_lift_spec N d hc
  obtain ⟨he, _, hem⟩ := odd_lift_spec N e hec
  unfold levelCharacter
  rw [ite_eq_left hc, ite_eq_left hec]
  exact character_residue_invariance N _ _ r k hN hd he hdc (hdm.trans (hmod.trans hem.symm)) hA hB hR

theorem level_character_mul (N d e : ℕ) (r : ℕ → ℤ) (k : ℤ)
    (hN : 0 < N) (hc : N.Coprime d) (hec : N.Coprime e)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k) :
    levelCharacter N r k (d*e) = levelCharacter N r k d * levelCharacter N r k e := by
  obtain ⟨hd, hdc, hdm⟩ := odd_lift_spec N d hc
  obtain ⟨he, hec', hem⟩ := odd_lift_spec N e hec
  have hde : N.Coprime (d*e) := (Nat.coprime_mul_iff_left.mpr ⟨hc.symm,hec.symm⟩).symm
  have hde' : N.Coprime (oddLift N d * oddLift N e) := (Nat.coprime_mul_iff_left.mpr ⟨hdc.symm,hec'.symm⟩).symm
  have hmod : (d*e)%N = (oddLift N d * oddLift N e)%N := by
    rw [Nat.mul_mod d e N, Nat.mul_mod (oddLift N d) (oddLift N e) N, hdm, hem]
  rw [level_character_periodic N _ _ r k hN hde hde' hmod hA hB hR,
      level_character_odd N _ r k hde' (hd.mul he)]
  have hdp : oddLift N d ≠ 0 := by obtain ⟨q,hq⟩ := hd; omega
  have hep : oddLift N e ≠ 0 := by obtain ⟨q,hq⟩ := he; omega
  rw [jacobiSym.mul_right' _ hdp hep]
  unfold levelCharacter
  rw [ite_eq_left hc, ite_eq_left hec]

theorem level_character_one (N : ℕ) (r : ℕ → ℤ) (k : ℤ) : levelCharacter N r k 1 = 1 := by
  simp [levelCharacter, oddLift]

theorem level_character_sign (N d : ℕ) (r : ℕ → ℤ) (k : ℤ) (hc : N.Coprime d) :
    levelCharacter N r k d = 1 ∨ levelCharacter N r k d = -1 := by
  classical
  obtain ⟨_, hc', _⟩ := odd_lift_spec N d hc
  let e := oddLift N d
  have hne : jacobiSym (characterNumerator N r k) e ≠ 0 := by
    rw [characterNumerator, jacobiSym.mul_left, jacobiSym.pow_left, jacobi_finset_product]
    apply mul_ne_zero
    · exact pow_ne_zero _ (jacobiSym.ne_zero (a := -1) (b := e) (by simp))
    · apply Finset.prod_ne_zero_iff.mpr
      intro δ hδ
      have hcop : ((N/δ)*δ).Coprime e := by rw [divisor_factorization N δ hδ]; exact hc'
      have hδc := (Nat.coprime_mul_iff_left.mp hcop).2
      have hδZ : (δ : ℤ).gcd (e : ℤ) = 1 := by simpa using hδc
      rw [jacobiSym.pow_left]
      exact pow_ne_zero _ (jacobiSym.ne_zero hδZ)
  have h := jacobiSym.trichotomy (characterNumerator N r k) e
  unfold levelCharacter
  rw [ite_eq_left hc]
  exact h.resolve_left hne

end FinalProof.Newman76J
