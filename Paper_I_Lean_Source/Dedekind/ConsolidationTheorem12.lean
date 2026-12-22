import Dedekind.ReciprocityUniversal
import Dedekind.MatrixCancellation

namespace FinalProof.Consolidation

/-- Paper I V2, Theorem 1.2. All inverse representatives and all signed
numerators are allowed, including modulus one. -/
theorem paperI_theorem_1_2 :
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      12 * dedekindZ a b + 12 * dedekindZ b a =
        (a : ℚ) / b + (b : ℚ) / a + 1 / ((a : ℚ) * b) - 3) ∧
    (∀ (b : ℕ), 0 < b → ∀ x y : ℤ, x ≡ y [ZMOD (b : ℤ)] →
      dedekindZ x b = dedekindZ y b) ∧
    (∀ (b : ℕ), 0 < b → ∀ x : ℤ,
      (IsCoprime x (b : ℤ) → ∃ y : ℤ, x*y ≡ 1 [ZMOD (b : ℤ)]) ∧
      (∀ y : ℤ, x*y ≡ 1 [ZMOD (b : ℤ)] → dedekindZ y b = dedekindZ x b)) ∧
    (∀ (b : ℕ), 0 < b → ∀ x : ℤ, dedekindZ (-x) b = -dedekindZ x b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb hab
    simpa only [dedekindZ_nat_agrees, scaledReciprocity] using
      scaledReciprocity_universal a b hab ha hb
  · intro b _ x y h
    change x % (b : ℤ) = y % (b : ℤ) at h
    exact (dedekindZ_mod x b).symm.trans ((congrArg (fun z => dedekindZ z b) h).trans
      (dedekindZ_mod y b))
  · intro b hb x
    refine ⟨?_, fun y h => (dedekindZ_inversion x y b hb h).symm⟩
    rintro ⟨y,z,h⟩
    refine ⟨y, Int.modEq_iff_dvd.mpr ⟨z, ?_⟩⟩
    linear_combination -h
  · intro b hb x
    exact dedekindZ_odd x b hb

end FinalProof.Consolidation
