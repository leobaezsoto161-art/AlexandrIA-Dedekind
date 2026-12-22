
import Dedekind.LowerShear

-- Test 92-R3: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace FinalProof

/-!
TEST 20

The positive-sector Rademacher cocycle.

For A=[[a,b],[c,d]] and B=[[e,f],[g,h]], define

  P(A,B) =
    Phi(A*B) = Phi(A)+Phi(B)-3.

We establish:
  1. The determinant-one product formula.
  2. The cocycle identity for B=T*L.
  3. Stability under B -> B*T^n.
  4. Stability under B -> B*L^n.

A subsequent factorization theorem is still
needed for universal positive-matrix coverage.
-/

-- ==========================================================
-- 1. EXACT COCYCLE PROPOSITION
-- ==========================================================

def positiveCocycle20
    (a b c d e f g h : ℕ) : Prop :=
  phiPositive
    (a*e+b*g)
    (a*f+b*h)
    (c*e+d*g)
    (c*f+d*h)
  =
  phiPositive a b c d
    + phiPositive e f g h - 3

-- ==========================================================
-- 2. DETERMINANT OF A PRODUCT
-- ==========================================================

theorem positive_product_det_20
    (a b c d e f g h : ℕ)
    (hA : a*d = b*c+1)
    (hB : e*h = f*g+1) :
    (a*e+b*g)*(c*f+d*h)
      =
    (a*f+b*h)*(c*e+d*g)+1 := by

  have hAZ :
      (a:ℤ)*(d:ℤ)-(b:ℤ)*(c:ℤ)=1 := by
    have heq :
        (a:ℤ)*(d:ℤ)
          = (b:ℤ)*(c:ℤ)+1 := by
      exact_mod_cast hA
    omega

  have hBZ :
      (e:ℤ)*(h:ℤ)-(f:ℤ)*(g:ℤ)=1 := by
    have heq :
        (e:ℤ)*(h:ℤ)
          = (f:ℤ)*(g:ℤ)+1 := by
      exact_mod_cast hB
    omega

  have hZ :
      ((a:ℤ)*(e:ℤ)+(b:ℤ)*(g:ℤ))
        *((c:ℤ)*(f:ℤ)+(d:ℤ)*(h:ℤ))
      =
      ((a:ℤ)*(f:ℤ)+(b:ℤ)*(h:ℤ))
        *((c:ℤ)*(e:ℤ)+(d:ℤ)*(g:ℤ))+1 := by
    calc
      ((a:ℤ)*(e:ℤ)+(b:ℤ)*(g:ℤ))
          *((c:ℤ)*(f:ℤ)+(d:ℤ)*(h:ℤ))
        =
        ((a:ℤ)*(f:ℤ)+(b:ℤ)*(h:ℤ))
          *((c:ℤ)*(e:ℤ)+(d:ℤ)*(g:ℤ))
          +
          ((a:ℤ)*(d:ℤ)-(b:ℤ)*(c:ℤ))
          *((e:ℤ)*(h:ℤ)-(f:ℤ)*(g:ℤ)) := by
            ring
      _ =
        ((a:ℤ)*(f:ℤ)+(b:ℤ)*(h:ℤ))
          *((c:ℤ)*(e:ℤ)+(d:ℤ)*(g:ℤ))+1 := by
            rw [hAZ, hBZ]
            ring

  exact_mod_cast hZ

-- ==========================================================
-- 3. THE INITIAL POSITIVE BLOCK T*L
--
-- T*L = [[2,1],[1,1]]
-- Phi(TL)=3.
--
-- Therefore Phi(A*TL)=Phi(A).
-- ==========================================================

theorem phi_TL_value_20 :
    phiPositive 2 1 1 1 = 3 := by
  norm_num [phiPositive, dedekindNat, sawNat]

theorem positive_cocycle_TL_20
    (a b c d : ℕ)
    (hb : 0 < b)
    (hc : 0 < c)
    (hd : 0 < d)
    (hdet : a*d = b*c+1) :
    positiveCocycle20
      a b c d 2 1 1 1 := by

  have hdetT :
      a*(d+c)=(b+a)*c+1 := by
    calc
      a*(d+c)=a*d+a*c := by ring
      _=(b*c+1)+a*c := by rw [hdet]
      _=(b+a)*c+1 := by ring

  have hT :
      phiPositive a (b+a) c (d+c)
        = phiPositive a b c d+1 := by
    simpa using
      (phi_right_shear_18 a b c d 1 hc)

  have hL :
      phiPositive
        (a+(b+a)) (b+a)
        (c+(d+c)) (d+c)
      =
        phiPositive a (b+a) c (d+c)-1 := by
    simpa using
      (phi_right_lower_shear_19
        a (b+a) c (d+c) 1
        (by omega)
        hc
        (by omega)
        hdetT)

  have hresult :
      phiPositive
        (2*a+b) (a+b)
        (2*c+d) (c+d)
      =
      phiPositive a b c d := by

    have heq :
        phiPositive
          (2*a+b) (a+b)
          (2*c+d) (c+d)
        =
        phiPositive
          (a+(b+a)) (b+a)
          (c+(d+c)) (d+c) := by
      congr 1 <;> omega

    rw [heq, hL, hT]
    ring

  unfold positiveCocycle20

  calc
    phiPositive
        (a*2+b*1)
        (a*1+b*1)
        (c*2+d*1)
        (c*1+d*1)
      =
        phiPositive
          (2*a+b) (a+b)
          (2*c+d) (c+d) := by
        congr 1 <;> ring
    _ = phiPositive a b c d := hresult
    _ =
        phiPositive a b c d
          + phiPositive 2 1 1 1-3 := by
        rw [phi_TL_value_20]
        ring

-- ==========================================================
-- 4. COCYCLE STABILITY UNDER RIGHT UPPER SHEAR
--
-- If P(A,B), then P(A,B*T^n).
-- ==========================================================

theorem cocycle_append_upper_20
    (a b c d e f g h n : ℕ)
    (hg : 0 < g)
    (hpc : 0 < c*e+d*g)
    (hcoc :
      positiveCocycle20 a b c d e f g h) :
    positiveCocycle20
      a b c d
      e (f+e*n) g (h+g*n) := by

  have hprod :
      phiPositive
        (a*e+b*g)
        (a*(f+e*n)+b*(h+g*n))
        (c*e+d*g)
        (c*(f+e*n)+d*(h+g*n))
      =
      phiPositive
        (a*e+b*g)
        (a*f+b*h)
        (c*e+d*g)
        (c*f+d*h)
        + (n:ℚ) := by

    convert
      (phi_right_shear_18
        (a*e+b*g)
        (a*f+b*h)
        (c*e+d*g)
        (c*f+d*h)
        n hpc) using 1 <;> ring

  have hfactor :
      phiPositive e (f+e*n) g (h+g*n)
      =
      phiPositive e f g h+(n:ℚ) := by
    exact phi_right_shear_18 e f g h n hg

  unfold positiveCocycle20 at hcoc ⊢

  rw [hprod, hfactor, hcoc]
  ring

-- ==========================================================
-- 5. COCYCLE STABILITY UNDER RIGHT LOWER SHEAR
--
-- If P(A,B), then P(A,B*L^n).
-- ==========================================================

theorem cocycle_append_lower_20
    (a b c d e f g h n : ℕ)
    (hb : 0 < b)
    (hd : 0 < d)
    (hf : 0 < f)
    (hg : 0 < g)
    (hh : 0 < h)
    (hA : a*d=b*c+1)
    (hB : e*h=f*g+1)
    (hcoc :
      positiveCocycle20 a b c d e f g h) :
    positiveCocycle20
      a b c d
      (e+f*n) f (g+h*n) h := by

  have hprodB : 0 < a*f+b*h := by
    have hbh : 0 < b*h := Nat.mul_pos hb hh
    omega

  have hprodC : 0 < c*e+d*g := by
    have hdg : 0 < d*g := Nat.mul_pos hd hg
    omega

  have hprodD : 0 < c*f+d*h := by
    have hdh : 0 < d*h := Nat.mul_pos hd hh
    omega

  have hdetProd :=
    positive_product_det_20
      a b c d e f g h hA hB

  have hprod :
      phiPositive
        (a*(e+f*n)+b*(g+h*n))
        (a*f+b*h)
        (c*(e+f*n)+d*(g+h*n))
        (c*f+d*h)
      =
      phiPositive
        (a*e+b*g)
        (a*f+b*h)
        (c*e+d*g)
        (c*f+d*h)
        - (n:ℚ) := by

    convert
      (phi_right_lower_shear_19
        (a*e+b*g)
        (a*f+b*h)
        (c*e+d*g)
        (c*f+d*h)
        n
        hprodB hprodC hprodD
        hdetProd) using 1 <;> ring

  have hfactor :
      phiPositive (e+f*n) f (g+h*n) h
      =
      phiPositive e f g h-(n:ℚ) := by
    exact
      phi_right_lower_shear_19
        e f g h n hf hg hh hB

  unfold positiveCocycle20 at hcoc ⊢

  rw [hprod, hfactor, hcoc]
  ring

-- ==========================================================
-- 6. AUDIT
-- ==========================================================

#print axioms FinalProof.positive_product_det_20
#print axioms FinalProof.phi_TL_value_20
#print axioms FinalProof.positive_cocycle_TL_20
#print axioms FinalProof.cocycle_append_upper_20
#print axioms FinalProof.cocycle_append_lower_20

#check FinalProof.positive_cocycle_TL_20
#check FinalProof.cocycle_append_upper_20
#check FinalProof.cocycle_append_lower_20

end FinalProof
