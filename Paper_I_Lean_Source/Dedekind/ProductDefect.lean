
import Dedekind.ScaledAdjointDefect

namespace FinalProof

/-!
TEST 16 — PRODUCT-DOUBLING OBSTRUCTION

For G=[[a,b],[N*c,d]], N=q*q,
define Gsigma=[[a,c],[N*b,d]].

The product has entries

 A = a*a + N*b*b
 U = a*c + b*d
 D = N*c*c + d*d

and equals [[A,U],[N*U,D]].

The scaled map K sends the product to

 [[A,N*U],[U,D]].

All Phi expressions refer to the canonical
Dedekind sums in our verified library.

The new obstruction formula is EXACT:

 delta(product) - 2*delta(G)
     = correction_K - correction_G.

The statement is unconditional, assuming the
positive determinant-one hypotheses required
by the Test 15 invariance theorem.

The universal cocycle laws correction=-3
are NOT asserted as proved here.
-/

-- ==========================================================
-- 1. PRODUCT ENTRIES
-- ==========================================================

def productA16 (q a b : ℕ) : ℕ :=
  a*a + (q*q)*b*b

def productU16 (a b c d : ℕ) : ℕ :=
  a*c + b*d

def productD16 (q c d : ℕ) : ℕ :=
  (q*q)*c*c + d*d

-- ==========================================================
-- 2. PRODUCT PHI EXPRESSIONS
-- ==========================================================

def phiProduct16
    (q a b c d : ℕ) : ℚ :=
  phiPositive
    (productA16 q a b)
    (productU16 a b c d)
    ((q*q)*(productU16 a b c d))
    (productD16 q c d)

def phiKProduct16
    (q a b c d : ℕ) : ℚ :=
  phiPositive
    (productA16 q a b)
    ((q*q)*(productU16 a b c d))
    (productU16 a b c d)
    (productD16 q c d)

def deltaProduct16
    (q a b c d : ℕ) : ℚ :=
  phiKProduct16 q a b c d
    - phiProduct16 q a b c d

-- ==========================================================
-- 3. TWO MULTIPLICATION CORRECTIONS
--
-- Their definitions make no claim that
-- they vanish or equal -3 universally.
-- ==========================================================

def cocycleG16
    (q a b c d : ℕ) : ℚ :=
  phiProduct16 q a b c d
    - phiG15 q a b c d
    - phiSigma15 q a b c d

def cocycleK16
    (q a b c d : ℕ) : ℚ :=
  phiKProduct16 q a b c d
    - phiKG15 q a b c d
    - phiKSigma15 q a b c d

-- ==========================================================
-- 4. MATRIX PRODUCT ENTRIES, EXACTLY
-- ==========================================================

theorem scaled_product_entries_16
    (q a b c d : ℕ) :
    a*a + b*((q*q)*b) = productA16 q a b
    ∧ a*c + b*d = productU16 a b c d
    ∧ ((q*q)*c)*a + d*((q*q)*b)
        = (q*q)*productU16 a b c d
    ∧ ((q*q)*c)*c + d*d
        = productD16 q c d := by
  unfold productA16 productU16 productD16
  constructor
  · ring
  constructor
  · rfl
  constructor
  · ring
  · ring

-- ==========================================================
-- 5. PRODUCT DETERMINANT
-- ==========================================================

theorem scaled_product_determinant_16
    (q a b c d : ℕ)
    (hdet : a*d = (q*q)*b*c+1) :
    productA16 q a b * productD16 q c d
      =
      (q*q)*(productU16 a b c d)^2 + 1 := by

  -- Normalize the natural determinant equation.
  have hdetNat :
      a*d = q^2*b*c+1 := by
    calc
      a*d = (q*q)*b*c+1 := hdet
      _ = q^2*b*c+1 := by ring

  -- Lift the determinant-one identity to integers.
  have hdetZ :
      (a : ℤ)*(d : ℤ)
        - (q : ℤ)^2*(b : ℤ)*(c : ℤ) = 1 := by

    have hcast :
        (a : ℤ)*(d : ℤ)
          =
        (q : ℤ)^2*(b : ℤ)*(c : ℤ)+1 := by
      exact_mod_cast hdetNat

    linear_combination hcast

  -- Algebraic determinant identity over the integers.
  have hidentity :
      ((a : ℤ)^2 + (q : ℤ)^2*(b : ℤ)^2)
        *
      ((q : ℤ)^2*(c : ℤ)^2 + (d : ℤ)^2)
        -
      (q : ℤ)^2*
        ((a : ℤ)*(c : ℤ)
          +(b : ℤ)*(d : ℤ))^2
      =
      ((a : ℤ)*(d : ℤ)
        -(q : ℤ)^2*(b : ℤ)*(c : ℤ))^2 := by
    ring

  -- The two determinant expressions now have
  -- exactly matching syntax: both contain q^2.
  rw [hdetZ] at hidentity

  norm_num at hidentity

  have hresultZ :
      ((a : ℤ)^2 + (q : ℤ)^2*(b : ℤ)^2)
        *
      ((q : ℤ)^2*(c : ℤ)^2 + (d : ℤ)^2)
      =
      (q : ℤ)^2*
        ((a : ℤ)*(c : ℤ)
          +(b : ℤ)*(d : ℤ))^2
        +1 := by
    nlinarith [hidentity]

  -- Transfer the exact polynomial identity to N.
  have hresultNat :
      (a^2 + q^2*b^2)
        *
      (q^2*c^2+d^2)
      =
      q^2*(a*c+b*d)^2+1 := by
    exact_mod_cast hresultZ

  -- Reconcile the product definitions:
  -- a*a = a^2, q*q = q^2, and so on.
  unfold productA16 productU16 productD16

  convert hresultNat using 1 <;> ring

-- ==========================================================
-- 6. UNCONDITIONAL ALGEBRAIC DEFECT IDENTITY
--
-- No matrix hypotheses are needed for this
-- identity between the defined expressions.
-- ==========================================================

theorem exact_cocycle_obstruction_16
    (q a b c d : ℕ) :
    deltaProduct16 q a b c d
      - (delta15 q a b c d
          + delta15 q a c b d)
    =
    cocycleK16 q a b c d
      - cocycleG16 q a b c d := by
  unfold deltaProduct16
    cocycleK16 cocycleG16
    delta15
    phiProduct16 phiKProduct16
    phiG15 phiSigma15 phiKG15 phiKSigma15
  ring

-- ==========================================================
-- 7. MAIN OBSTRUCTION FROM TEST 15
--
-- Genuine theorem for all admissible matrices.
-- ==========================================================

theorem product_doubling_obstruction_16
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    deltaProduct16 q a b c d
      - 2*delta15 q a b c d
    =
    cocycleK16 q a b c d
      - cocycleG16 q a b c d := by

  have hidentity :=
    exact_cocycle_obstruction_16 q a b c d

  have hinvariance :=
    scaled_adjoint_defect_invariance_15
      q a b c d hq hb hc hd hdet

  linarith

-- ==========================================================
-- 8. EXACT EQUIVALENCE
--
-- Product doubling is true exactly when
-- the two corrections are equal.
-- ==========================================================

theorem product_doubling_iff_16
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
      cocycleK16 q a b c d
        = cocycleG16 q a b c d
    ) := by

  have h :=
    product_doubling_obstruction_16
      q a b c d hq hb hc hd hdet

  constructor
  · intro heq
    linarith
  · intro heq
    linarith

-- ==========================================================
-- 9. CONDITIONAL DOUBLING FROM EQUAL CORRECTIONS
--
-- Hypothesis is explicit.
-- ==========================================================

theorem product_doubling_if_cocycles_equal_16
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1)
    (heq :
      cocycleK16 q a b c d =
        cocycleG16 q a b c d) :
    deltaProduct16 q a b c d
      = 2*delta15 q a b c d := by

  exact
    (product_doubling_iff_16
      q a b c d hq hb hc hd hdet).mpr heq

-- ==========================================================
-- 10. CONDITIONAL CLASSICAL -3 SPECIALIZATION
--
-- These are not new axioms; they are explicit
-- mathematical hypotheses awaiting proof.
-- ==========================================================

theorem product_doubling_if_minus_three_16
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1)
    (hG : cocycleG16 q a b c d = -3)
    (hK : cocycleK16 q a b c d = -3) :
    deltaProduct16 q a b c d
      = 2*delta15 q a b c d := by

  apply product_doubling_if_cocycles_equal_16
    q a b c d hq hb hc hd hdet

  rw [hG, hK]

-- ==========================================================
-- 11. AXIOM AUDIT
-- ==========================================================

#print axioms FinalProof.scaled_product_entries_16

#print axioms FinalProof.scaled_product_determinant_16

#print axioms FinalProof.exact_cocycle_obstruction_16

#print axioms FinalProof.product_doubling_obstruction_16

#print axioms FinalProof.product_doubling_iff_16

#print axioms FinalProof.product_doubling_if_cocycles_equal_16

#print axioms FinalProof.product_doubling_if_minus_three_16

#check FinalProof.product_doubling_iff_16

end FinalProof
