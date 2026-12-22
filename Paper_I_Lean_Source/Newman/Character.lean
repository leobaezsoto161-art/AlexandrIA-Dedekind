import Newman.FiniteEtaQuotient
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

open Complex
open scoped BigOperators Real
open FinalProof.Newman76H
namespace FinalProof.Newman76I
set_option maxHeartbeats 4000000

-- Integer representative of the signed rational square class.
def characterNumerator (N : ℕ) (r : ℕ → ℤ) (k : ℤ) : ℤ :=
  (-1 : ℤ) ^ k.natAbs * ∏ δ ∈ N.divisors, (δ : ℤ) ^ (r δ).natAbs

-- Negative exponents are harmless for signs of order dividing two.
theorem sign_zpow_abs {K : Type*} [Field K] (x : K) (e : ℤ)
    (hs : x ^ (2 : ℕ) = 1) : x ^ e = x ^ e.natAbs := by
  have hx : x ≠ 0 := by intro h; simp [h] at hs
  have hi : x⁻¹ = x := by
    apply inv_eq_of_mul_eq_one_left
    simpa [pow_two] using hs
  cases e with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, hi] ; rfl

-- Exact rational square-class identity, not a parity surrogate.
theorem character_square_class (N : ℕ) (r : ℕ → ℤ) (k : ℤ) :
    (characterNumerator N r k : ℚ) =
      ((-1 : ℚ) ^ k * ∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ) *
      (∏ δ ∈ N.divisors, (δ : ℚ) ^ (-r δ).toNat)^2 := by
  classical
  have hf : ∀ δ ∈ N.divisors,
      (δ : ℚ) ^ (r δ).natAbs = (δ : ℚ) ^ r δ * ((δ : ℚ) ^ (-r δ).toNat)^2 := by
    intro δ hδ
    have hpos : 0 < δ := by
      have hh := divisor_factorization N δ hδ
      have hN := (Nat.mem_divisors.mp hδ).2
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, mul_zero] at hh
      exact hN hh.symm
    have hn : (δ : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    have he : ((r δ).natAbs : ℤ) = r δ + 2 * ((-r δ).toNat : ℤ) := by
      generalize r δ = e
      cases e <;> simp ; omega
    calc
      (δ : ℚ) ^ (r δ).natAbs = (δ : ℚ) ^ (((r δ).natAbs : ℕ) : ℤ) := by rw [zpow_natCast]
      _ = (δ : ℚ) ^ (r δ + 2 * ((-r δ).toNat : ℤ)) := by rw [he]
      _ = _ := by rw [zpow_add₀ hn, mul_comm (2 : ℤ), zpow_mul, zpow_natCast]; norm_num
  unfold characterNumerator
  push_cast
  rw [← sign_zpow_abs (-1 : ℚ) k (by norm_num)]
  have hp : (∏ δ ∈ N.divisors, (δ : ℚ) ^ (r δ).natAbs) =
      ∏ δ ∈ N.divisors, (δ : ℚ) ^ r δ * ((δ : ℚ) ^ (-r δ).toNat)^2 :=
    Finset.prod_congr rfl hf
  have hpow : (∏ δ ∈ N.divisors, (δ : ℚ) ^ (-r δ).toNat)^2 =
      ∏ δ ∈ N.divisors, ((δ : ℚ) ^ (-r δ).toNat)^2 := by
    simp only [pow_two, Finset.prod_mul_distrib]
  rw [hp, Finset.prod_mul_distrib, ← hpow]
  ring

-- Remove the bottom-left entry using the determinant and even total exponent.
theorem jacobi_product_cancel (N v d : ℕ) (a b k : ℤ) (r : ℕ → ℤ)
    (hR : exponentSum N r = 2*k)
    (hdet : a * (d : ℤ) - b * ((N*v : ℕ) : ℤ) = 1) :
    (∏ δ ∈ N.divisors, (jacobiSym (scaledC N v δ : ℤ) d : ℂ) ^ r δ) =
      ∏ δ ∈ N.divisors, (jacobiSym (δ : ℤ) d : ℂ) ^ r δ := by
  classical
  have hc := FinalProof.Newman76F.determinant_coprime a b (N*v) d hdet
  have hcZ : ((N*v : ℕ) : ℤ).gcd (d : ℤ) = 1 := by
    change Nat.gcd (N*v) d = 1
    exact hc
  let x : ℂ := (jacobiSym ((N*v : ℕ) : ℤ) d : ℂ)
  have hx2 : x^2 = 1 := by
    dsimp [x]; exact_mod_cast jacobiSym.sq_one hcZ
  have hx : x ≠ 0 := by intro h; simp [h] at hx2
  have hf : ∀ δ ∈ N.divisors,
      (jacobiSym (scaledC N v δ : ℤ) d : ℂ) = x * (jacobiSym (δ : ℤ) d : ℂ) := by
    intro δ hδ
    have hscale : scaledC N v δ * δ = N*v := by
      unfold scaledC
      calc
        (N/δ)*v*δ = ((N/δ)*δ)*v := by ring
        _ = N*v := by rw [divisor_factorization N δ hδ]
    have hc' : (scaledC N v δ * δ).Coprime d := by rw [hscale]; exact hc
    have hδc : δ.Coprime d := (Nat.coprime_mul_iff_left.mp hc').2
    have hδZ : (δ : ℤ).gcd (d : ℤ) = 1 := by simpa using hδc
    have hy2 : (jacobiSym (δ : ℤ) d : ℂ)^2 = 1 := by exact_mod_cast jacobiSym.sq_one hδZ
    have hscaleZ : (scaledC N v δ : ℤ) * (δ : ℤ) = ((N*v : ℕ) : ℤ) := by exact_mod_cast hscale
    have hm := jacobiSym.mul_left (scaledC N v δ : ℤ) (δ : ℤ) d
    rw [hscaleZ] at hm
    have hmC : x = (jacobiSym (scaledC N v δ : ℤ) d : ℂ) * (jacobiSym (δ : ℤ) d : ℂ) := by dsimp [x]; exact_mod_cast hm
    rw [hmC]
    linear_combination -(jacobiSym (scaledC N v δ : ℤ) d : ℂ) * hy2
  have hp : (∏ δ ∈ N.divisors, x ^ r δ) = x ^ exponentSum N r := by
    unfold exponentSum
    induction N.divisors using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hx]
  calc
    (∏ δ ∈ N.divisors, (jacobiSym (scaledC N v δ : ℤ) d : ℂ) ^ r δ) =
        ∏ δ ∈ N.divisors, (x * (jacobiSym (δ : ℤ) d : ℂ)) ^ r δ := by
          apply Finset.prod_congr rfl; intro δ hδ; rw [hf δ hδ]
    _ = (∏ δ ∈ N.divisors, x ^ r δ) * ∏ δ ∈ N.divisors, (jacobiSym (δ : ℤ) d : ℂ) ^ r δ := by simp only [mul_zpow, Finset.prod_mul_distrib]
    _ = _ := by
      rw [hp, hR, zpow_mul]
      have h2 : x ^ (2 : ℤ) = 1 := by simpa using hx2
      rw [h2, one_zpow, one_mul]

-- Fold a finite product back into one Jacobi symbol.
theorem jacobi_finset_product (s : Finset ℕ) (f : ℕ → ℤ) (d : ℕ) :
    jacobiSym (∏ i ∈ s, f i) d = ∏ i ∈ s, jacobiSym (f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.prod_insert hi, jacobiSym.mul_left, ih]

theorem weight_sign (d : ℕ) (k : ℤ) (ho : Odd d) :
    Complex.exp ((π : ℂ)*I*(k : ℂ)*((d : ℂ)-1)/2) =
      (jacobiSym ((-1 : ℤ)^k.natAbs) d : ℂ) := by
  have hd : d = 2*(d/2)+1 := by obtain ⟨t,ht⟩ := ho; omega
  have hdC : (d : ℂ) = 2*((d/2 : ℕ) : ℂ)+1 := by exact_mod_cast hd
  have hj : jacobiSym (-1) d = (-1 : ℤ)^(d/2) := by
    rw [jacobiSym.at_neg_one ho, ZMod.χ₄_eq_neg_one_pow (by omega : d%2=1)]
  have hjC : (jacobiSym (-1) d : ℂ) = (-1 : ℂ)^(d/2) := by exact_mod_cast hj
  have hbase : Complex.exp ((π : ℂ)*I*((d/2 : ℕ) : ℂ)) = (jacobiSym (-1) d : ℂ) := by
    rw [mul_comm ((π : ℂ)*I), Complex.exp_nat_mul, Complex.exp_pi_mul_I, hjC]
  have harg : (π : ℂ)*I*(k : ℂ)*((d : ℂ)-1)/2 = (k : ℂ)*((π : ℂ)*I*((d/2 : ℕ) : ℂ)) := by rw [hdC]; ring
  have hs : (jacobiSym (-1) d : ℂ)^2 = 1 := by
    exact_mod_cast (jacobiSym.sq_one (a := -1) (b := d) (by simp))
  rw [harg, Complex.exp_int_mul, hbase, sign_zpow_abs _ k hs, jacobiSym.pow_left] ; push_cast ; rfl

theorem character_product (N v d : ℕ) (a b k : ℤ) (r : ℕ → ℤ)
    (ho : Odd d) (hR : exponentSum N r = 2*k)
    (hdet : a * (d : ℤ) - b * ((N*v : ℕ) : ℤ) = 1) :
    (∏ δ ∈ N.divisors, (jacobiSym (scaledC N v δ : ℤ) d : ℂ) ^ r δ) *
      Complex.exp ((π : ℂ)*I*(k : ℂ)*((d : ℂ)-1)/2) =
      (jacobiSym (characterNumerator N r k) d : ℂ) := by
  classical
  rw [jacobi_product_cancel N v d a b k r hR hdet, weight_sign d k ho]
  have hc := FinalProof.Newman76F.determinant_coprime a b (N*v) d hdet
  have hp : (∏ δ ∈ N.divisors, (jacobiSym (δ : ℤ) d : ℂ) ^ r δ) =
      (jacobiSym (∏ δ ∈ N.divisors, (δ : ℤ) ^ (r δ).natAbs) d : ℂ) := by
    rw [jacobi_finset_product]
    push_cast
    apply Finset.prod_congr rfl
    intro δ hδ
    have hscale : scaledC N v δ * δ = N*v := by
      unfold scaledC
      calc
        (N/δ)*v*δ = ((N/δ)*δ)*v := by ring
        _ = N*v := by rw [divisor_factorization N δ hδ]
    have hc' : (scaledC N v δ * δ).Coprime d := by rw [hscale]; exact hc
    have hδc := (Nat.coprime_mul_iff_left.mp hc').2
    have hδZ : (δ : ℤ).gcd (d : ℤ) = 1 := by simpa using hδc
    have hs : (jacobiSym (δ : ℤ) d : ℂ)^2 = 1 := by exact_mod_cast jacobiSym.sq_one hδZ
    rw [sign_zpow_abs _ (r δ) hs, jacobiSym.pow_left] ; push_cast ; rfl
  rw [hp, characterNumerator, jacobiSym.mul_left, Int.cast_mul] ; ring

theorem finite_eta_quotient_character (N v d : ℕ) (a b k : ℤ) (r : ℕ → ℤ)
    (hN : 0 < N) (hv : 0 < v) (hd : 0 < d) (ho : Odd d)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2*k)
    (hdet : a * (d : ℤ) - b * ((N*v : ℕ) : ℤ) = 1)
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (hact : w * (((N*v : ℕ) : ℂ)*z+(d : ℂ)) = (a : ℂ)*z+(b : ℂ)) :
    etaQuotient N r w = (jacobiSym (characterNumerator N r k) d : ℂ) *
      (((N*v : ℕ) : ℂ)*z+(d : ℂ)) ^ k * etaQuotient N r z := by
  have h := finite_eta_quotient_transform N v d a b k r hN hv hd ho hA hB hR hdet z w hz hw hact
  rw [character_product N v d a b k r ho hR hdet] at h
  have hden : (((N*v : ℕ) : ℂ)*z+(d : ℂ)) ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    have hp := FinalProof.den_im_50 (N*v) d (Nat.mul_pos hN hv) z hz
    rw [he] at hp
    simp at hp
  rw [Complex.exp_int_mul, Complex.exp_log hden] at h
  exact h

end FinalProof.Newman76I
