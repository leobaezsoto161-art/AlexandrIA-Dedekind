
import Dedekind.UniversalPositiveCocycle

-- Test 92-R4: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

set_option maxHeartbeats 1200000

namespace FinalProof

/-!
DEDEKIND PAPER I — TEST 22

The positive-matrix multiplication cocycle is certified
in Test 21-R2:
  Phi(AB) = Phi(A) + Phi(B) - 3.

For G = [[a,b],[q^2*c,d]] with ad=q^2*bc+1,
Gsigma = [[a,c],[q^2*b,d]], and C=G*Gsigma:

  cocycleG16 = -3,
  cocycleK16 = -3,
  deltaProduct16 = 2*delta15.

The paper defines Psi(C)=Phi(C)-3,
W1(C)=-Psi(C)/12. We make this rational expression
explicit and establish W1(C)=delta15(G)/12.

The implication from delta15(G)=24+48*k to
W1(C)=2+4*k is algebraic and CONDITIONAL.

This module does not posit an eta-quotient character,
does not assume its nontriviality, and does not assert
universal Dedekind label coverage.
-/

-- ============================================================
-- 1. THE SINGLE MULTIPLICATION CORRECTION IS -3
-- ============================================================

theorem cocycleG_minus_three_22
    (q a b c d : ℕ)
    (hq : 0 < q) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    cocycleG16 q a b c d = -3 := by

  have ha : 0 < a := by
    by_contra hna
    have ha0 : a = 0 := by omega
    rw [ha0] at hdet
    omega

  have hN : 0 < q*q := Nat.mul_pos hq hq
  have hNc : 0 < (q*q)*c := Nat.mul_pos hN hc
  have hNb : 0 < (q*q)*b := Nat.mul_pos hN hb

  have hdetG : a*d = b*((q*q)*c)+1 := by
    calc
      a*d = (q*q)*b*c+1 := hdet
      _ = b*((q*q)*c)+1 := by ring

  have hdetS : a*d = c*((q*q)*b)+1 := by
    calc
      a*d = (q*q)*b*c+1 := hdet
      _ = c*((q*q)*b)+1 := by ring

  have hmult :=
    phi_positive_product_law_21
      a b ((q*q)*c) d
      a c ((q*q)*b) d
      hb hNc hd hdetG ha hc hNb hd hdetS

  have hPhi :
      phiProduct16 q a b c d
      = phiG15 q a b c d
        + phiSigma15 q a b c d - 3 := by
    dsimp [phiProduct16, phiG15, phiSigma15,
           productA16, productU16, productD16]
    convert hmult using 1 <;> ring

  unfold cocycleG16
  linarith

-- ============================================================
-- 2. BOTH CORRECTIONS ARE -3
-- ============================================================

theorem cocycleK_minus_three_22
    (q a b c d : ℕ)
    (hq : 0 < q) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    cocycleK16 q a b c d = -3 := by
  have hG := cocycleG_minus_three_22 q a b c d hq hb hc hd hdet
  have hSum := cocycle_sum_minus_six_17 q a b c d hq hb hc hd hdet
  linarith

-- ============================================================
-- 3. UNCONDITIONAL PRODUCT DOUBLING
-- ============================================================

theorem unconditional_product_doubling_22
    (q a b c d : ℕ)
    (hq : 0 < q) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    deltaProduct16 q a b c d
      = 2 * delta15 q a b c d := by
  have hG := cocycleG_minus_three_22 q a b c d hq hb hc hd hdet
  exact product_doubling_one_condition_17
    q a b c d hq hb hc hd hdet hG

-- ============================================================
-- 4. EXACT RATIONAL FORM OF PAPER I'S NORMALIZATION
--
-- Ψ(C) = Φ(C)-3,  W1(C) = -Ψ(C)/12.
-- These are definitions. The next theorem is the proof.
-- ============================================================

def psiProduct22 (q a b c d : ℕ) : ℚ :=
  phiProduct16 q a b c d - 3

def w1ViaRademacher22 (q a b c d : ℕ) : ℚ :=
  -(psiProduct22 q a b c d) / 12

theorem weight_normalization_22 (q a b c d : ℕ) :
    w1ViaRademacher22 q a b c d
      = -(phiProduct16 q a b c d-3)/12 := by
  rfl

-- ============================================================
-- 5. THE WEIGHT / DEFECT BRIDGE
--
-- W1(G*Gsigma) = delta_N(G)/12.
-- No divisibility/integrality is assumed here.
-- ============================================================

theorem scaled_adjoint_weight_bridge_22
    (q a b c d : ℕ)
    (hq : 0 < q) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1) :
    w1ViaRademacher22 q a b c d
      = delta15 q a b c d / 12 := by

  have hTranspose :=
    product_transpose_phi_17 q a b c d hq hb hd hdet

  have hDouble :=
    unconditional_product_doubling_22
      q a b c d hq hb hc hd hdet

  unfold w1ViaRademacher22 psiProduct22
  unfold deltaProduct16 at hDouble
  linarith

-- ============================================================
-- 6. THE PAPER'S FINAL ARITHMETIC IMPLICATION
--
-- If δ(G)=24 + 48*k, then W1(GGσ)=2 + 4*k.
-- Existence of such δ(G) is NOT assumed universally.
-- ============================================================

theorem weight_two_mod_four_if_phase_22
    (q a b c d : ℕ)
    (hq : 0 < q) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (hdet : a*d = (q*q)*b*c+1)
    (hphase :
      ∃ k : ℤ,
        delta15 q a b c d = (24:ℚ)+48*(k:ℚ)) :
    ∃ k : ℤ,
      w1ViaRademacher22 q a b c d
        = (2:ℚ)+4*(k:ℚ) := by
  obtain ⟨k,hk⟩ := hphase
  refine ⟨k,?_⟩
  calc
    w1ViaRademacher22 q a b c d
        = delta15 q a b c d / 12 :=
          scaled_adjoint_weight_bridge_22
            q a b c d hq hb hc hd hdet
    _ = (2:ℚ)+4*(k:ℚ) := by
        rw [hk]
        ring

-- ============================================================
-- 7. STRICT AXIOM AUDIT
-- ============================================================

#print axioms FinalProof.cocycleG_minus_three_22
#print axioms FinalProof.cocycleK_minus_three_22
#print axioms FinalProof.unconditional_product_doubling_22
#print axioms FinalProof.weight_normalization_22
#print axioms FinalProof.scaled_adjoint_weight_bridge_22
#print axioms FinalProof.weight_two_mod_four_if_phase_22

#check FinalProof.unconditional_product_doubling_22
#check FinalProof.scaled_adjoint_weight_bridge_22

end FinalProof
