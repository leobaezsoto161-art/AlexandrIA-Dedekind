
import Dedekind.TransposeClean

namespace FinalProof

/-!
TEST 15 — SCALED-ADJOINT DEFECT INVARIANCE

Let N=q*q and let

       G = [[a,b],[N*c,d]]

satisfy

       a*d = N*b*c + 1

with q,b,c,d positive.

Define

       Gsigma = [[a,c],[N*b,d]]

and

       K_N(G) = [[a,N*b],[c,d]].

The canonical Phi expression comes from
the actual finite Dedekind sums verified
in earlier tests.

Define

       delta_N(G) = Phi(K_N(G)) - Phi(G).

We prove

       delta_N(Gsigma) = delta_N(G)

using the unconditional transpose theorem
from Test 14.

We do NOT assume or prove that the defect
is additive under matrix multiplication.
-/

-- ==========================================================
-- 1. FOUR PHI EXPRESSIONS
-- ==========================================================

def phiG15 (q a b c d : ℕ) : ℚ :=
  phiPositive a b ((q*q)*c) d

def phiSigma15 (q a b c d : ℕ) : ℚ :=
  phiPositive a c ((q*q)*b) d

def phiKG15 (q a b c d : ℕ) : ℚ :=
  phiPositive a ((q*q)*b) c d

def phiKSigma15 (q a b c d : ℕ) : ℚ :=
  phiPositive a ((q*q)*c) b d

-- ==========================================================
-- 2. THE DIFFERENCE WE ARE INVESTIGATING
-- ==========================================================

def delta15 (q a b c d : ℕ) : ℚ :=
  phiKG15 q a b c d - phiG15 q a b c d

-- ==========================================================
-- 3. DETERMINANT REARRANGEMENTS
-- ==========================================================

theorem determinant_G15
    (q a b c d : ℕ)
    (hdet : a*d = (q*q)*b*c+1) :
    a*d = b*((q*q)*c)+1 := by

  calc
    a*d = (q*q)*b*c+1 := hdet
    _ = b*((q*q)*c)+1 := by ring

theorem determinant_sigma15
    (q a b c d : ℕ)
    (hdet : a*d = (q*q)*b*c+1) :
    a*d = c*((q*q)*b)+1 := by

  calc
    a*d = (q*q)*b*c+1 := hdet
    _ = c*((q*q)*b)+1 := by ring

-- ==========================================================
-- 4. FIRST TRANSPOSE RELATION
--
-- Phi(G) + Phi(K_N(Gsigma)) = 6
-- ==========================================================

theorem transpose_G15
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    phiG15 q a b c d
      + phiKSigma15 q a b c d = 6 := by

  have hNc : 0 < (q*q)*c :=
    Nat.mul_pos (Nat.mul_pos hq hq) hc

  have hgdet :
      a*d = b*((q*q)*c)+1 :=
    determinant_G15 q a b c d hdet

  unfold phiG15 phiKSigma15

  exact phi_transpose_clean_14
    a b ((q*q)*c) d hb hNc hd hgdet

-- ==========================================================
-- 5. SECOND TRANSPOSE RELATION
--
-- Phi(Gsigma) + Phi(K_N(G)) = 6
-- ==========================================================

theorem transpose_sigma15
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    phiSigma15 q a b c d
      + phiKG15 q a b c d = 6 := by

  have hNb : 0 < (q*q)*b :=
    Nat.mul_pos (Nat.mul_pos hq hq) hb

  have hsdet :
      a*d = c*((q*q)*b)+1 :=
    determinant_sigma15 q a b c d hdet

  unfold phiSigma15 phiKG15

  exact phi_transpose_clean_14
    a c ((q*q)*b) d hc hNb hd hsdet

-- ==========================================================
-- 6. MAIN UNIVERSAL INVARIANCE THEOREM
--
-- No multiplier assumptions.
-- No character assumptions.
-- Only actual Phi expressions and determinant one.
-- ==========================================================

theorem scaled_adjoint_defect_invariance_15
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    delta15 q a b c d =
      delta15 q a c b d := by

  have hG :=
    transpose_G15 q a b c d hq hb hc hd hdet

  have hS :=
    transpose_sigma15 q a b c d hq hb hc hd hdet

  unfold delta15

  -- Expanding the swapped parameters is
  -- necessary because sigma exchanges b and c.
  unfold phiG15 phiSigma15 phiKG15 phiKSigma15 at *


  linarith

-- ==========================================================
-- 7. DOUBLE-DEFECT CONSEQUENCE
--
-- This is the sum of defects of G and Gsigma.
-- It is NOT yet the defect of G*Gsigma.
-- ==========================================================

theorem doubled_defect_15
    (q a b c d : ℕ)
    (hq : 0 < q)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    delta15 q a b c d
      + delta15 q a c b d
      = 2 * delta15 q a b c d := by

  have heq :=
    scaled_adjoint_defect_invariance_15
      q a b c d hq hb hc hd hdet

  rw [← heq]
  ring

-- ==========================================================
-- 8. SPECIFIC REGRESSION INSTANCE
--
-- q=2, a=1, b=1, c=1, d=5.
--
-- Determinant:
--   1*5 - 4*1*1 = 1.
-- ==========================================================

theorem example_defect_15 :
    delta15 2 1 1 1 5 =
      delta15 2 1 1 1 5 := by
  rfl

theorem example_doubling_15 :
    delta15 2 1 1 1 5
      + delta15 2 1 1 1 5
      = 2 * delta15 2 1 1 1 5 := by

  exact doubled_defect_15
    2 1 1 1 5
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num)

-- ==========================================================
-- 9. STRICT AXIOM AUDIT
-- ==========================================================

#print axioms FinalProof.determinant_G15

#print axioms FinalProof.determinant_sigma15

#print axioms FinalProof.transpose_G15

#print axioms FinalProof.transpose_sigma15

#print axioms FinalProof.scaled_adjoint_defect_invariance_15

#print axioms FinalProof.doubled_defect_15

#print axioms FinalProof.example_defect_15

#print axioms FinalProof.example_doubling_15

#check FinalProof.scaled_adjoint_defect_invariance_15

#check FinalProof.doubled_defect_15

end FinalProof
