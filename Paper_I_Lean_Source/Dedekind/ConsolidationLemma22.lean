import Dedekind.ConsolidationTheorem17

namespace FinalProof.Consolidation

private def balanced (q : ℕ) (A : SL) : Prop :=
  A 1 0 = (q : ℤ)^2 * A 0 1

private theorem balanced_sandwich (q : ℕ) {A B : SL} (ha : balanced q A)
    (hb : balanced q B) : balanced q (A*B*A) := by
  unfold balanced at *
  simp only [entry_mul]
  rw [ha, hb]
  ring

private theorem balanced_pow (q : ℕ) {A : SL} (hA : balanced q A) (n : ℕ) :
    balanced q (A^n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [balanced]
  | one => simpa using hA
  | more n hn _ =>
    have eq : A^(n+2) = A*(A^n)*A := by rw [pow_succ, pow_succ' A n]
    rw [eq]
    exact balanced_sandwich q hA hn

private theorem positive_pow_succ {A : SL} (ha : Positive A) (n : ℕ) :
    Positive (A^(n+1)) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ]
    exact positive_mul ih ha

private theorem weight_mul (d : ℕ) {A B : SL} (ha : Positive A) (hb : Positive B) :
    weight d (A*B) = weight d A + weight d B := by
  simp only [weight, (paperI_theorem_1_7 A B ha hb).2]
  ring

private theorem weight_pow_succ (d : ℕ) {A : SL} (ha : Positive A) (n : ℕ) :
    weight d (A^(n+1)) = ((n+1 : ℕ) : ℚ)*weight d A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, weight_mul d (positive_pow_succ ha n) ha, ih]
    push_cast
    ring

/-- Paper I V2, Lemma 2.2. The products and powers are taken in SL₂(ℤ). -/
theorem paperI_lemma_2_2 (q : ℕ) (_hq : 1 < q) (_hodd : Odd q)
    (A B : SL) (hA : A ∈ family q) (hB : B ∈ family q)
    (n : ℕ) (hn : 1 ≤ n) :
    A*B^n*A ∈ family q ∧ A^n ∈ family q ∧
    weight (q.gcd 3) (A*B^n*A) = 2*weight (q.gcd 3) A + (n : ℚ)*weight (q.gcd 3) B ∧
    weight (q.gcd 3) (A^n) = (n : ℚ)*weight (q.gcd 3) A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have bp := positive_pow_succ hB.1 k
  refine ⟨⟨positive_mul (positive_mul hA.1 bp) hA.1,
    balanced_sandwich q hA.2 (balanced_pow q hB.2 _)⟩,
    ⟨positive_pow_succ hA.1 k, balanced_pow q hA.2 _⟩, ?_, weight_pow_succ _ hA.1 k⟩
  rw [weight_mul _ (positive_mul hA.1 bp) hA.1, weight_mul _ hA.1 bp,
    weight_pow_succ _ hB.1 k]
  ring

end FinalProof.Consolidation
