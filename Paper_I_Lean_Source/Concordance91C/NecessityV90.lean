import Concordance91C.SquareDetection90
import Concordance91C.NecessityI
import Citadel87.Sufficiency

noncomputable section
open Complex UpperHalfPlane CongruenceSubgroup
open scoped BigOperators Real MatrixGroups
namespace FinalProof.Batch90
open _root_.FinalProof.Concordance91C Newman76H Newman76I ExactLog
set_option maxHeartbeats 8000000

/-- Recover integer Newman hypotheses without assuming the square condition. -/
theorem integer_linear90 (N : ℕ) (r : ℕ → ℚ)
    (hi : CondI N r) (hii : CondII N r) (hiii : CondIII N r) (hiv : CondIV N r) :
    ∃ e : ℕ → ℤ, (∀ δ ∈ N.divisors, r δ = (e δ : ℚ)) ∧
      24 ∣ firstSum N e ∧ 24 ∣ secondSum N e ∧ exponentSum N e = 0 := by
  classical
  let e : ℕ → ℤ := fun δ => if h : δ ∈ N.divisors then Classical.choose (hi δ h) else 0
  have he : ∀ δ ∈ N.divisors, r δ = (e δ : ℚ) := by
    intro δ hδ
    simpa only [e, dite_eq_left hδ] using Classical.choose_spec (hi δ hδ)
  have hA : (firstSum N e : ℚ) = ∑ δ ∈ N.divisors, (δ : ℚ) * r δ := by
    simp only [firstSum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro δ hδ
    rw [he δ hδ]
  have hB : (secondSum N e : ℚ) = ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℚ) * r δ := by
    simp only [secondSum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro δ hδ
    rw [he δ hδ]
  have hR : (exponentSum N e : ℚ) = ∑ δ ∈ N.divisors, r δ := by
    simp only [exponentSum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro δ hδ
    exact (he δ hδ).symm
  obtain ⟨a, ha⟩ := hii
  obtain ⟨b, hb⟩ := hiii
  have hAi : firstSum N e = 24*a := by exact_mod_cast hA.trans ha
  have hBi : secondSum N e = 24*b := by exact_mod_cast hB.trans hb
  have hRi : exponentSum N e = 0 := by exact_mod_cast hR.trans hiv
  exact ⟨e, he, ⟨a,hAi⟩, ⟨b,hBi⟩, hRi⟩

/-- A weight-zero invariant eta quotient has trivial Jacobi character on odd units. -/
theorem invariant_jacobi90 (N : ℕ) (hN : 1 < N) (r : ℕ → ℚ) (ell : ℂ → ℂ)
    (hl : IsEtaLog ell) (hf : IsMeromorphicModularFunctionX0 N (genEtaH ell N r))
    (e : ℕ → ℤ) (he : ∀ δ ∈ N.divisors, r δ = (e δ : ℚ))
    (hA : 24 ∣ firstSum N e) (hB : 24 ∣ secondSum N e) (hR : exponentSum N e = 0) :
    ∀ d : ℕ, Odd d → N.Coprime d → jacobiSym (characterNumerator N e 0) d = 1 := by
  obtain ⟨χ, _, hne, hΓ0, _, hchar, _, _, _, _⟩ :=
    Newman76T.paperI_theorem_1_8 N e 0 hN hA hB (by simpa using hR)
  have heq (z : ℍ) : genEtaH ell N r z = etaQuotient N e (z : ℂ) := by
    simpa only [genEtaH, pow_one] using genEta_pow ell hl N r 1 e
      (fun δ hδ => by simpa only [Nat.cast_one, one_mul] using he δ hδ) (z : ℂ) z.coe_im_pos
  intro d hd hc
  let a : ℤ := Nat.gcdB N d
  let b : ℤ := -Nat.gcdA N d
  have hdet : a * (d : ℤ) - b * (N : ℤ) = 1 := by
    have hh := Nat.gcd_eq_gcd_ab N d
    change N.gcd d = 1 at hc
    rw [hc] at hh
    norm_num at hh
    dsimp [a,b]
    linear_combination -hh
  let B : SL(2,ℤ) := ⟨!![a,b; (N : ℤ),(d : ℤ)], by simpa [Matrix.det_fin_two_of] using hdet⟩
  have hBmem : B ∈ Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [B]
  have hinv := hf.invariant B hBmem UpperHalfPlane.I
  rw [heq, heq] at hinv
  have hact : ((B • UpperHalfPlane.I : ℍ) : ℂ) =
      ((a : ℂ) * (UpperHalfPlane.I : ℂ) + (b : ℂ)) /
      ((N : ℂ) * (UpperHalfPlane.I : ℂ) + (d : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [B]
  rw [hact] at hinv
  have ht := hΓ0 a b (N : ℤ) (d : ℤ) (dvd_refl _) hdet (UpperHalfPlane.I : ℂ) UpperHalfPlane.I.coe_im_pos
  simp only [zpow_zero, mul_one, Int.cast_natCast] at ht
  have hz := hne (UpperHalfPlane.I : ℂ) UpperHalfPlane.I.coe_im_pos
  have hχ : (χ (d : ZMod N) : ℂ) = 1 := by
    apply mul_right_cancel₀ hz
    rw [one_mul, ← ht]
    simpa only [Int.cast_natCast] using hinv
  have hχZ : χ (d : ZMod N) = 1 := by exact_mod_cast hχ
  rw [← hchar d hc hd]
  exact hχZ

/-- The natural numerator of the weight-zero square class has no extra primes. -/
theorem numerator_support90 (N : ℕ) (hN : N ≠ 0) (e : ℕ → ℤ) :
    let A := ∏ δ ∈ N.divisors, δ ^ (e δ).natAbs
    A ≠ 0 ∧ A.primeFactors ⊆ N.primeFactors ∧ characterNumerator N e 0 = (A : ℤ) := by
  classical
  dsimp only
  have hA : (∏ δ ∈ N.divisors, δ ^ (e δ).natAbs) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro δ hδ
    exact pow_ne_zero _ (Nat.pos_of_mem_divisors hδ).ne'
  refine ⟨hA, ?_, ?_⟩
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨δ, hδ, hpδ⟩ := (Prime.dvd_finsetProd_iff (S := N.divisors) hpp.prime (fun δ : ℕ => δ ^ (e δ).natAbs)).mp hpd
    have hpδ' : p ∣ δ := hpp.prime.dvd_of_dvd_pow hpδ
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpδ'.trans (Nat.mem_divisors.mp hδ).1, hN⟩
  · simp [characterNumerator, Nat.cast_prod, Nat.cast_pow]

/-- Actual condition (v), with no square hypothesis. -/
theorem paperI_theorem_1_9_necessary_v (N : ℕ) (hN : 1 < N) (r : ℕ → ℚ)
    (ell : ℂ → ℂ) (hl : IsEtaLog ell)
    (hf : IsMeromorphicModularFunctionX0 N (genEtaH ell N r)) : CondV N r := by
  have hi := paperI_theorem_1_9_necessary_i N hN r ell hl hf
  obtain ⟨hii,hiii,hiv⟩ := necessary_ii_iii_iv ell hl N hN r hf
  obtain ⟨e,he,hA,hB,hR⟩ := integer_linear90 N r hi hii hiii hiv
  let A := ∏ δ ∈ N.divisors, δ ^ (e δ).natAbs
  have hN0 : N ≠ 0 := by omega
  obtain ⟨hA0,hsub,hnum⟩ : A ≠ 0 ∧ A.primeFactors ⊆ N.primeFactors ∧ characterNumerator N e 0 = (A : ℤ) :=
    numerator_support90 N hN0 e
  have ht := invariant_jacobi90 N hN r ell hl hf e he hA hB hR
  rw [hnum] at ht
  obtain ⟨b,hb⟩ := square_of_trivial_jacobi90 N A hN0 hA0 hsub ht
  let Q : ℚ := ∏ δ ∈ N.divisors, (δ : ℚ) ^ (-e δ).toNat
  have hQ : Q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro δ hδ
    exact pow_ne_zero _ (by exact_mod_cast (Nat.pos_of_mem_divisors hδ).ne')
  have hclass := character_square_class N e 0
  rw [hnum, hb] at hclass
  have hc : (b : ℚ)^2 = (∏ δ ∈ N.divisors, (δ : ℚ)^e δ) * Q^2 := by
    simpa [Q] using hclass
  have hsq : (∏ δ ∈ N.divisors, (δ : ℚ)^e δ) = ((b : ℚ)/Q)^2 := by
    rw [div_pow]
    exact (eq_div_iff (pow_ne_zero _ hQ)).mpr hc.symm
  have hprod : ((∏ δ ∈ N.divisors, (δ : ℚ)^e δ : ℚ) : ℝ) =
      ∏ δ ∈ N.divisors, (δ : ℝ)^((r δ : ℚ) : ℝ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro δ hδ
    rw [he δ hδ]
    simp only [Rat.cast_intCast, Real.rpow_intCast]
  exact ⟨(b : ℚ)/Q, hprod.symm.trans (by exact_mod_cast hsq)⟩

end FinalProof.Batch90
