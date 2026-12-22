import Newman.Character
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic

noncomputable section
open scoped BigOperators Function
namespace FinalProof.Batch90
open Newman76I
set_option maxHeartbeats 8000000

/-- An odd prime admits a nonresidue represented by a natural number. -/
theorem prime_nonresidue90 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ a : ℕ, jacobiSym (a : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one (F := ZMod p)
    (by simpa only [ZMod.ringChar_zmod_n] using hp2)
  refine ⟨x.val, ?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simpa only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val] using hx

/-- CRT separates any one prime of the level, including the prime two. -/
theorem isolated_jacobi90 (N p : ℕ) (hN : N ≠ 0) (hp : p ∈ N.primeFactors) :
    ∃ d : ℕ, Odd d ∧ N.Coprime d ∧
      ∀ q ∈ N.primeFactors, jacobiSym (q : ℤ) d = if q = p then -1 else 1 := by
  classical
  let S := insert 2 N.primeFactors
  let m : ℕ → ℕ := fun q => if q = 2 then 8 else q
  have hprime : ∀ q ∈ S, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · subst q; exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors h
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have ha : ∃ a : ℕ, p ≠ 2 → jacobiSym (a : ℤ) p = -1 := by
    by_cases h : p = 2
    · exact ⟨1, fun hn => (hn h).elim⟩
    · obtain ⟨a, ha⟩ := prime_nonresidue90 p hpprime h
      exact ⟨a, fun _ => ha⟩
  obtain ⟨a, ha⟩ := ha
  let r : ℕ → ℕ := fun q => if q = 2 then (if p = 2 then 5 else 1) else (if q = p then a else 1)
  have hm : ∀ q ∈ S, m q ≠ 0 := by
    intro q hq
    by_cases h : q = 2
    · simp [m, h]
    · simpa [m, h] using (hprime q hq).ne_zero
  have hpair : Set.Pairwise (↑S : Set ℕ) (Nat.Coprime on m) := by
    intro q hq s hs hqs
    have hq' : q ∈ S := hq
    have hs' : s ∈ S := hs
    have hc := (Nat.coprime_primes (hprime q hq') (hprime s hs')).mpr hqs
    change (m q).Coprime (m s)
    by_cases hq2 : q = 2
    · subst q
      have hs2 : s ≠ 2 := Ne.symm hqs
      simpa [m, hs2] using Nat.Coprime.pow 3 1 hc
    · by_cases hs2 : s = 2
      · subst s
        simpa [m, hq2] using Nat.Coprime.pow 1 3 hc
      · simpa [m, hq2, hs2] using hc
  obtain ⟨d, hd⟩ := Nat.chineseRemainderOfFinset r m S hm hpair
  have hd8 : d % 8 = if p = 2 then 5 else 1 := by
    have h := hd 2 (Finset.mem_insert_self _ _)
    by_cases h2 : p = 2 <;> simpa [m, r, h2, Nat.ModEq] using h
  have hd4 : d % 4 = 1 := by split at hd8 <;> omega
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hsign : ∀ q ∈ N.primeFactors, jacobiSym (q : ℤ) d = if q = p then -1 else 1 := by
    intro q hq
    by_cases hq2 : q = 2
    · subst q
      rw [jacobiSym.mod_right' 2 hodd, hd8]
      by_cases h2 : p = 2
      · subst p; norm_num
      · norm_num [h2, Ne.symm h2]
    · have hqo : Odd q := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd'.resolve_left hq2
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hqo hd4]
      have h := hd q (Finset.mem_insert_of_mem hq)
      have hmod : d % q = (if q = p then a else 1) % q := by
        simpa [m, r, hq2, Nat.ModEq] using h
      have hmodZ : (d : ℤ) % (q : ℤ) = ((if q = p then a else 1 : ℕ) : ℤ) % (q : ℤ) := by
        exact_mod_cast hmod
      rw [jacobiSym.mod_left' hmodZ]
      by_cases hqp : q = p
      · subst q; simpa using ha hq2
      · simp [hqp]
  have hd0 : d ≠ 0 := by obtain ⟨t, ht⟩ := hodd; omega
  have hcop : N.Coprime d := by
    have : NeZero d := ⟨hd0⟩
    rw [Nat.prod_primeFactors_pow_factorization hN]
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    have hne : jacobiSym (q : ℤ) d ≠ 0 := by
      rw [hsign q hq]; split <;> decide
    have hgc : (q : ℤ).gcd d = 1 := by
      by_contra hbad
      exact hne ((jacobiSym.eq_zero_iff_not_coprime).mpr hbad)
    have hqd : q.Coprime d := by
      simpa only [Int.gcd_natCast_natCast] using hgc
    exact hqd.pow_left _
  exact ⟨d, hodd, hcop, hsign⟩

/-- A positive integer supported on primes of N with trivial Jacobi signs is a square. -/
theorem square_of_trivial_jacobi90 (N A : ℕ) (hN : N ≠ 0) (hA : A ≠ 0)
    (hsub : A.primeFactors ⊆ N.primeFactors)
    (htriv : ∀ d : ℕ, Odd d → N.Coprime d → jacobiSym (A : ℤ) d = 1) :
    ∃ b : ℕ, A = b ^ 2 := by
  classical
  have heven : ∀ p ∈ A.primeFactors, Even (A.factorization p) := by
    intro p hp
    obtain ⟨d, hd, hc, hs⟩ := isolated_jacobi90 N p hN (hsub hp)
    have ht := htriv d hd hc
    have hcast : (A : ℤ) = ∏ q ∈ A.primeFactors, (q : ℤ) ^ A.factorization q := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hA
    rw [hcast, jacobi_finset_product] at ht
    simp only [jacobiSym.pow_left] at ht
    have hprod : (∏ q ∈ A.primeFactors, jacobiSym (q : ℤ) d ^ A.factorization q) =
        (-1 : ℤ) ^ A.factorization p := by
      rw [Finset.prod_eq_single p]
      · rw [hs p (hsub hp), ite_eq_left rfl]
      · intro q hq hqp
        rw [hs q (hsub hq), ite_eq_right hqp, one_pow]
      · exact fun hn => (hn hp).elim
    rw [hprod] at ht
    rcases Nat.even_or_odd (A.factorization p) with he | ho
    · exact he
    · rw [ho.neg_one_pow] at ht
      norm_num at ht
  refine ⟨∏ p ∈ A.primeFactors, p ^ (A.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  calc
    A = ∏ p ∈ A.primeFactors, p ^ A.factorization p := Nat.prod_primeFactors_pow_factorization hA
    _ = ∏ p ∈ A.primeFactors, (p ^ (A.factorization p / 2)) ^ 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul]
      obtain ⟨k, hk⟩ := heven p hp
      congr 1
      omega

end FinalProof.Batch90
