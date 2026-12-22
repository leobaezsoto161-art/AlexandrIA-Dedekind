
import Dedekind.ShearGenerators

namespace FinalProof

/-!
TEST 19: LOWER-SHEAR IDENTITIES

Let M=[[a,b],[c,d]] have positive entries
and determinant one.

Define:
  T^n=[[1,n],[0,1]]
  L^n=[[1,0],[n,1]]

Previously verified:
  Phi(MT^n)=Phi(M)+n
  Phi(T^nM)=Phi(M)+n
  Phi(M)+Phi(M.transpose)=6

This module proves:
  Phi(L^nM)=Phi(M)-n
  Phi(ML^n)=Phi(M)-n
  Phi(L^m M T^n)=Phi(M)-m+n

All statements concern the actual canonical
finite Dedekind-sum expression Phi.

No general multiplication cocycle is assumed.
-/

-- ==========================================================
-- 1. LEFT LOWER-SHEAR DETERMINANT
-- ==========================================================

theorem left_lower_det_19
    (a b c d n : ℕ)
    (hdet : a*d = b*c+1) :
    a*(d+n*b) = b*(c+n*a)+1 := by
  calc
    a*(d+n*b) = a*d+n*(a*b) := by ring
    _ = (b*c+1)+n*(a*b) := by rw [hdet]
    _ = b*(c+n*a)+1 := by ring

-- ==========================================================
-- 2. RIGHT LOWER-SHEAR DETERMINANT
-- ==========================================================

theorem right_lower_det_19
    (a b c d n : ℕ)
    (hdet : a*d = b*c+1) :
    (a+b*n)*d = b*(c+d*n)+1 := by
  calc
    (a+b*n)*d = a*d+n*(b*d) := by ring
    _ = (b*c+1)+n*(b*d) := by rw [hdet]
    _ = b*(c+d*n)+1 := by ring

-- ==========================================================
-- 3. LEFT LOWER SHEAR
--
-- L^n M = [[a,b],[c+n*a,d+n*b]]
-- Its transpose is M^T T^n.
-- ==========================================================

theorem phi_left_lower_shear_19
    (a b c d n : ℕ)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = b*c+1) :
    phiPositive a b (c+n*a) (d+n*b)
      = phiPositive a b c d - (n : ℚ) := by

  have hcnew : 0 < c+n*a := by omega
  have hdnew : 0 < d+n*b := by omega

  have hnewdet :=
    left_lower_det_19 a b c d n hdet

  have horig :=
    phi_transpose_clean_14
      a b c d hb hc hd hdet

  have hnew :=
    phi_transpose_clean_14
      a b (c+n*a) (d+n*b)
      hb hcnew hdnew hnewdet

  have hupper :
      phiPositive a (c+n*a) b (d+n*b)
        = phiPositive a c b d + (n : ℚ) := by
    simpa only [
      Nat.mul_comm n a,
      Nat.mul_comm n b
    ] using
      (phi_right_shear_18 a c b d n hb)

  linarith

-- ==========================================================
-- 4. RIGHT LOWER SHEAR
--
-- M L^n = [[a+b*n,b],[c+d*n,d]]
-- Its transpose is T^n M^T.
-- ==========================================================

theorem phi_right_lower_shear_19
    (a b c d n : ℕ)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = b*c+1) :
    phiPositive (a+b*n) b (c+d*n) d
      = phiPositive a b c d - (n : ℚ) := by

  have hcnew : 0 < c+d*n := by omega

  have hnewdet :=
    right_lower_det_19 a b c d n hdet

  have horig :=
    phi_transpose_clean_14
      a b c d hb hc hd hdet

  have hnew :=
    phi_transpose_clean_14
      (a+b*n) b (c+d*n) d
      hb hcnew hd hnewdet

  have hupper :
      phiPositive (a+b*n) (c+d*n) b d
        = phiPositive a c b d + (n : ℚ) := by
    simpa only [
      Nat.mul_comm n b,
      Nat.mul_comm n d
    ] using
      (phi_left_shear_18 a c b d n hb)

  linarith

-- ==========================================================
-- 5. MIXED LOWER AND UPPER SHEARS
--
-- Phi(L^m M T^n)=Phi(M)-m+n
-- ==========================================================

theorem phi_mixed_shear_19
    (a b c d m n : ℕ)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = b*c+1) :
    phiPositive
      a
      (b+a*n)
      (c+m*a)
      (d+m*b+(c+m*a)*n)
    =
      phiPositive a b c d
        - (m : ℚ) + (n : ℚ) := by

  have hcnew : 0 < c+m*a := by omega

  calc
    phiPositive
        a
        (b+a*n)
        (c+m*a)
        (d+m*b+(c+m*a)*n)
      =
        phiPositive a b (c+m*a) (d+m*b)
          + (n : ℚ) := by
            exact phi_right_shear_18
              a b (c+m*a) (d+m*b)
              n hcnew

    _ =
        phiPositive a b c d
          - (m : ℚ) + (n : ℚ) := by
            rw [
              phi_left_lower_shear_19
                a b c d m hb hc hd hdet
            ]

-- ==========================================================
-- 6. CONCRETE REGRESSION
--
-- M = [[2,1],[1,1]]
-- L^2 M = [[2,1],[5,3]]
-- ==========================================================

theorem lower_shear_example_19 :
    phiPositive 2 1 5 3
      = phiPositive 2 1 1 1 - 2 := by
  exact phi_left_lower_shear_19
    2 1 1 1 2
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num)

-- ==========================================================
-- 7. AXIOM AUDIT
-- ==========================================================

#print axioms FinalProof.left_lower_det_19

#print axioms FinalProof.right_lower_det_19

#print axioms FinalProof.phi_left_lower_shear_19

#print axioms FinalProof.phi_right_lower_shear_19

#print axioms FinalProof.phi_mixed_shear_19

#print axioms FinalProof.lower_shear_example_19

#check FinalProof.phi_left_lower_shear_19

#check FinalProof.phi_right_lower_shear_19

end FinalProof
