
import Dedekind.ProductDefect

namespace FinalProof

/-!
DEDEKIND PAPER I — TEST 17

COCYCLE SYMMETRY

Let G=[[a,b],[N*c,d]], N=q^2,
with a*d=N*b*c+1, and let

Gsigma=[[a,c],[N*b,d]].

Let C=G*Gsigma.

The scaled transformation K has

K(C)=C.transpose.

Use the verified transpose identity to prove:

  Phi(C)+Phi(K(C))=6.

Combine this with the two factor relations:

  Phi(G)+Phi(K(Gsigma))=6,

  Phi(Gsigma)+Phi(K(G))=6.

Then the multiplication corrections satisfy:

  cocycleG16+cocycleK16=-6.

Test 16 established:

  deltaProduct16=2*delta15
    iff cocycleG16=cocycleK16.

Consequently:

  deltaProduct16=2*delta15
    iff cocycleG16=-3.

NO universal cocycle law is assumed.
-/

-- ==========================================================
-- 1. POSITIVITY OF THE PRODUCT ENTRIES
-- ==========================================================

theorem product_entries_positive_17
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hd : 0 < d) :
    0 < productU16 a b c d
    ∧ 0 < (q*q)*productU16 a b c d
    ∧ 0 < productD16 q c d := by

  have hbd : 0 < b*d :=
    Nat.mul_pos hb hd

  have hU : 0 < productU16 a b c d := by
    unfold productU16
    omega

  have hN : 0 < q*q :=
    Nat.mul_pos hq hq

  have hNU :
      0 < (q*q)*productU16 a b c d :=
    Nat.mul_pos hN hU

  have hdd : 0 < d*d :=
    Nat.mul_pos hd hd

  have hD : 0 < productD16 q c d := by
    unfold productD16
    omega

  exact ⟨hU, hNU, hD⟩

-- ==========================================================
-- 2. THE PRODUCT AND ITS K-TRANSFORM ARE TRANSPOSES
--
-- We prove the corresponding Phi identity using
-- Test 14, not a new Rademacher assumption.
-- ==========================================================

theorem product_transpose_phi_17
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    phiProduct16 q a b c d
      + phiKProduct16 q a b c d = 6 := by

  obtain ⟨hU, hNU, hD⟩ :=
    product_entries_positive_17
      q a b c d hq hb hd

  have hprod :=
    scaled_product_determinant_16
      q a b c d hdet

  have hdetProduct :
      productA16 q a b
        * productD16 q c d
      =
      productU16 a b c d
        * ((q*q)*productU16 a b c d)
        + 1 := by

    calc
      productA16 q a b * productD16 q c d
          =
          (q*q)*(productU16 a b c d)^2
            + 1 := hprod

      _ =
          productU16 a b c d
            * ((q*q)*productU16 a b c d)
            + 1 := by
          ring

  unfold phiProduct16 phiKProduct16

  exact phi_transpose_clean_14
    (productA16 q a b)
    (productU16 a b c d)
    ((q*q)*productU16 a b c d)
    (productD16 q c d)
    hU hNU hD hdetProduct

-- ==========================================================
-- 3. CENTRAL THEOREM:
-- THE TWO COCYCLE CORRECTIONS SUM TO -6
-- ==========================================================

theorem cocycle_sum_minus_six_17
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    cocycleG16 q a b c d
      + cocycleK16 q a b c d = -6 := by

  have hprod :=
    product_transpose_phi_17
      q a b c d hq hb hd hdet

  have hG :=
    transpose_G15
      q a b c d hq hb hc hd hdet

  have hS :=
    transpose_sigma15
      q a b c d hq hb hc hd hdet

  unfold cocycleG16 cocycleK16

  linarith

-- ==========================================================
-- 4. PRODUCT DOUBLING IFF ONE CORRECTION IS -3
--
-- This is stronger than the two-correction
-- equivalence established in Test 16.
-- ==========================================================

theorem product_doubling_iff_minus_three_17
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    (
      deltaProduct16 q a b c d
        = 2*delta15 q a b c d
    )
    ↔
    (
      cocycleG16 q a b c d = -3
    ) := by

  have hiff :=
    product_doubling_iff_16
      q a b c d hq hb hc hd hdet

  have hsum :=
    cocycle_sum_minus_six_17
      q a b c d hq hb hc hd hdet

  constructor

  · intro hdouble
    have heq := hiff.mp hdouble
    linarith

  · intro hminus
    apply hiff.mpr
    linarith

-- ==========================================================
-- 5. SHARP EXACT OBSTRUCTION
--
-- Every failure of product doubling is exactly
-- twice the deviation of cocycleG from -3.
-- ==========================================================

theorem sharp_doubling_obstruction_17
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    deltaProduct16 q a b c d
      - 2*delta15 q a b c d
    =
      -2*(cocycleG16 q a b c d+3) := by

  have hobs :=
    product_doubling_obstruction_16
      q a b c d hq hb hc hd hdet

  have hsum :=
    cocycle_sum_minus_six_17
      q a b c d hq hb hc hd hdet

  linarith

-- ==========================================================
-- 6. CONDITIONAL ONE-CORRECTION DOUBLING
--
-- The sole remaining hypothesis is explicit.
-- ==========================================================

theorem product_doubling_one_condition_17
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1)
    (hcorrection :
      cocycleG16 q a b c d = -3) :
    deltaProduct16 q a b c d
      = 2*delta15 q a b c d := by

  exact
    (product_doubling_iff_minus_three_17
      q a b c d hq hb hc hd hdet).mpr
        hcorrection

-- ==========================================================
-- 7. NONTRIVIAL NUMERICAL INSTANCE OF THE
-- UNIVERSAL CORRECTION-SUM THEOREM
--
-- q=2, a=1, b=1, c=2, d=9.
-- 1*9 = 4*1*2+1.
-- ==========================================================

theorem example_cocycle_sum_17 :
    cocycleG16 2 1 1 2 9
      + cocycleK16 2 1 1 2 9 = -6 := by

  exact cocycle_sum_minus_six_17
    2 1 1 2 9
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num)

-- ==========================================================
-- 8. STRICT AXIOM AUDIT
-- ==========================================================

#print axioms FinalProof.product_entries_positive_17

#print axioms FinalProof.product_transpose_phi_17

#print axioms FinalProof.cocycle_sum_minus_six_17

#print axioms FinalProof.product_doubling_iff_minus_three_17

#print axioms FinalProof.sharp_doubling_obstruction_17

#print axioms FinalProof.product_doubling_one_condition_17

#print axioms FinalProof.example_cocycle_sum_17

#check FinalProof.product_doubling_iff_minus_three_17

end FinalProof
