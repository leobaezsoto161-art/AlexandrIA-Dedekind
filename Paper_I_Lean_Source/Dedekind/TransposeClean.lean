
import Dedekind.TransposeIdentity

-- Test 92-R3: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unnecessarySimpa false

namespace FinalProof

/-!
DEDEKIND PAPER I — TEST 14

Theorem: clean universal transpose identity.

For natural numbers a,b,c,d satisfying

   b > 0, c > 0, d > 0,
   a*d = b*c + 1,

the canonical Rademacher expression

   phiPositive a b c d =
      (a+d)/c - 12*dedekindNat d c

satisfies

   phiPositive a b c d
     + phiPositive a c b d = 6.

No separate coprimality assumptions.

Dependencies:
- Test 13-R1: transpose theorem
- Test 12B: universal Dedekind reciprocity
- Test 11B-R1: matrix cancellation

The determinant-one hypothesis itself
implies all required coprimality statements.
-/

-- ==========================================================
-- 1. PRODUCTS DIFFERING BY ONE ARE COPRIME
-- ==========================================================

theorem determinant_products_coprime_14
    (a b c d : ℕ)
    (hdet : a*d = b*c + 1) :
    Nat.Coprime (a*d) (b*c) := by

  rw [hdet]

  have hone :
      Nat.Coprime 1 (b*c) := by
    simp

  have hadd :
      Nat.Coprime (1 + b*c) (b*c) :=
    Nat.coprime_add_self_left.mpr hone

  simpa [add_comm] using hadd

-- ==========================================================
-- 2. D AND C ARE COPRIME
-- ==========================================================

theorem determinant_coprime_dc_14
    (a b c d : ℕ)
    (hdet : a*d = b*c + 1) :
    Nat.Coprime d c := by

  have hproducts :
      Nat.Coprime (a*d) (b*c) :=
    determinant_products_coprime_14
      a b c d hdet

  have hdvdD : d ∣ a*d := by
    refine ⟨a, ?_⟩
    ac_rfl

  have hdvdC : c ∣ b*c := by
    refine ⟨b, ?_⟩
    ac_rfl

  exact Nat.Coprime.of_dvd
    hdvdD hdvdC hproducts

-- ==========================================================
-- 3. D AND B ARE COPRIME
-- ==========================================================

theorem determinant_coprime_db_14
    (a b c d : ℕ)
    (hdet : a*d = b*c + 1) :
    Nat.Coprime d b := by

  have hproducts :
      Nat.Coprime (a*d) (b*c) :=
    determinant_products_coprime_14
      a b c d hdet

  have hdvdD : d ∣ a*d := by
    refine ⟨a, ?_⟩
    ac_rfl

  have hdvdB : b ∣ b*c := by
    refine ⟨c, ?_⟩
    ac_rfl

  exact Nat.Coprime.of_dvd
    hdvdD hdvdB hproducts

-- ==========================================================
-- 4. BOTH COPRIMALITY RESULTS TOGETHER
-- ==========================================================

theorem determinant_coprime_pair_14
    (a b c d : ℕ)
    (hdet : a*d = b*c + 1) :
    Nat.Coprime d c ∧ Nat.Coprime d b := by

  constructor

  · exact determinant_coprime_dc_14
      a b c d hdet

  · exact determinant_coprime_db_14
      a b c d hdet

-- ==========================================================
-- 5. CLEAN UNIVERSAL TRANSPOSE THEOREM
--
-- No coprimality arguments remain.
-- ==========================================================

theorem phi_transpose_clean_14
    (a b c d : ℕ)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = b*c + 1) :
    phiPositive a b c d
      + phiPositive a c b d = 6 := by

  have hcopC :
      Nat.Coprime d c :=
    determinant_coprime_dc_14
      a b c d hdet

  have hcopB :
      Nat.Coprime d b :=
    determinant_coprime_db_14
      a b c d hdet

  exact phi_transpose_universal_13
    a b c d hb hc hd hdet hcopC hcopB

-- ==========================================================
-- 6. MATRIX-TUPLE FORM
--
-- This statement exposes the positivity and
-- determinant conditions in a single hypothesis.
-- ==========================================================

theorem phi_transpose_matrix_form_14
    (a b c d : ℕ)
    (hM :
      0 < b ∧
      0 < c ∧
      0 < d ∧
      a*d = b*c + 1) :
    phiPositive a b c d
      + phiPositive a c b d = 6 := by

  rcases hM with ⟨hb, hc, hd, hdet⟩

  exact phi_transpose_clean_14
    a b c d hb hc hd hdet

-- ==========================================================
-- 7. CONCRETE REGRESSION THEOREM
--
-- M = [[7,4],[5,3]]
-- determinant = 21 - 20 = 1
-- ==========================================================

theorem transpose_clean_example_14 :
    phiPositive 7 4 5 3
      + phiPositive 7 5 4 3 = 6 := by

  apply phi_transpose_clean_14
    7 4 5 3

  · norm_num
  · norm_num
  · norm_num
  · norm_num

-- ==========================================================
-- 8. STRICT AXIOM AUDIT
-- ==========================================================

#print axioms FinalProof.determinant_products_coprime_14

#print axioms FinalProof.determinant_coprime_dc_14

#print axioms FinalProof.determinant_coprime_db_14

#print axioms FinalProof.determinant_coprime_pair_14

#print axioms FinalProof.phi_transpose_clean_14

#print axioms FinalProof.phi_transpose_matrix_form_14

#print axioms FinalProof.transpose_clean_example_14

#check FinalProof.phi_transpose_clean_14

#check FinalProof.phi_transpose_matrix_form_14

end FinalProof
