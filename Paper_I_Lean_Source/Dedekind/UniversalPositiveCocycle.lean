
import Dedekind.PositiveCocycle

-- Test 92-R3: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

set_option maxHeartbeats 1500000

namespace FinalProof

/-!
TEST 21-R2: UNIVERSAL POSITIVE-MATRIX COCYCLE
For strictly positive unimodular A, B:
  Phi(A*B) = Phi(A)+Phi(B)-3.
Induction on the sum of the four entries of B, using
strict subtractive Euclidean reduction and two base families.
This is an unverified Lean proof candidate until it compiles.
-/

theorem phi_LT_value_21 :
    phiPositive 1 1 1 2 = 3 := by
  norm_num [phiPositive, dedekindNat, sawNat]

theorem positive_cocycle_LT_21
    (a b c d : ℕ)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : a*d = b*c+1) :
    positiveCocycle20 a b c d 1 1 1 2 := by
  have hdetL := right_lower_det_19 a b c d 1 hA
  have hL :
      phiPositive (a+b) b (c+d) d
        = phiPositive a b c d-1 := by
    simpa using
      (phi_right_lower_shear_19 a b c d 1 hb hc hd hA)
  have hT :
      phiPositive (a+b) ((a+b)+b) (c+d) ((c+d)+d)
        = phiPositive (a+b) b (c+d) d+1 := by
    convert
      (phi_right_shear_18 (a+b) b (c+d) d 1 (by omega))
      using 1 <;> ring
  unfold positiveCocycle20
  calc
    phiPositive (a*1+b*1) (a*1+b*2)
        (c*1+d*1) (c*1+d*2)
      = phiPositive (a+b) ((a+b)+b) (c+d) ((c+d)+d) := by
          congr 1 <;> ring
    _ = phiPositive a b c d := by
          rw [hT, hL]
          ring
    _ = phiPositive a b c d + phiPositive 1 1 1 2-3 := by
          rw [phi_LT_value_21]
          ring

theorem positive_cocycle_TrL_21
    (a b c d r : ℕ)
    (hr : 0 < r)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : a*d = b*c+1) :
    positiveCocycle20 a b c d (r+1) r 1 1 := by
  have hbT : 0 < b+a*r := by omega
  have hdT : 0 < d+c*r := by omega
  have hdetT : a*(d+c*r)=(b+a*r)*c+1 := by
    calc
      a*(d+c*r) = a*d+(a*r)*c := by ring
      _ = (b*c+1)+(a*r)*c := by rw [hA]
      _ = (b+a*r)*c+1 := by ring
  have hT := phi_right_shear_18 a b c d r hc
  have hL :=
    phi_right_lower_shear_19
      a (b+a*r) c (d+c*r) 1 hbT hc hdT hdetT
  -- Normalize the unit factors so Lean can rewrite the exact expression.
  simp only [mul_one, Nat.cast_one] at hL
  have hvalue :
      phiPositive (r+1) r 1 1 = (r:ℚ)+2 := by
    norm_num [phiPositive, dedekindNat, sawNat]
      <;> push_cast <;> ring
  unfold positiveCocycle20
  calc
    phiPositive (a*(r+1)+b*1) (a*r+b*1)
        (c*(r+1)+d*1) (c*r+d*1)
      = phiPositive (a+(b+a*r)) (b+a*r)
          (c+(d+c*r)) (d+c*r) := by
          congr 1 <;> ring
    _ = phiPositive a b c d + (r:ℚ)-1 := by
          rw [hL, hT]
    _ = phiPositive a b c d + phiPositive (r+1) r 1 1-3 := by
          rw [hvalue]
          ring

theorem positive_cocycle_LsT_21
    (a b c d s : ℕ)
    (hs : 0 < s)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : a*d = b*c+1) :
    positiveCocycle20 a b c d 1 1 s (s+1) := by
  have hcL : 0 < c+d*s := by omega
  have hdetL := right_lower_det_19 a b c d s hA
  have hL := phi_right_lower_shear_19 a b c d s hb hc hd hA
  have hT :
      phiPositive (a+b*s) ((a+b*s)+b)
          (c+d*s) ((c+d*s)+d) =
          phiPositive (a+b*s) b (c+d*s) d+1 := by
    convert
      (phi_right_shear_18 (a+b*s) b (c+d*s) d 1 hcL)
      using 1 <;> ring
  have hsNat : (s-1)+1=s := by omega
  have hsRat : ((s-1 : ℕ):ℚ)+1=(s:ℚ) := by
    exact_mod_cast hsNat
  have hseed :=
    phi_left_lower_shear_19
      1 1 1 2 (s-1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hvalue : phiPositive 1 1 s (s+1) = 4-(s:ℚ) := by
    have heq :
        phiPositive 1 1 s (s+1) =
          phiPositive 1 1 (1+(s-1)*1) (2+(s-1)*1) := by
      congr 1 <;> omega
    rw [heq, hseed, phi_LT_value_21]
    linarith
  unfold positiveCocycle20
  calc
    phiPositive (a*1+b*s) (a*1+b*(s+1))
        (c*1+d*s) (c*1+d*(s+1))
      = phiPositive (a+b*s) ((a+b*s)+b)
          (c+d*s) ((c+d*s)+d) := by
          congr 1 <;> ring
    _ = phiPositive a b c d - (s:ℚ)+1 := by
          rw [hT, hL]
    _ = phiPositive a b c d + phiPositive 1 1 s (s+1)-3 := by
          rw [hvalue]
          ring

theorem universal_positive_cocycle_21
    (a b c d e f g h : ℕ)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : a*d=b*c+1)
    (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hh : 0 < h)
    (hB : e*h=f*g+1) :
    positiveCocycle20 a b c d e f g h := by
  have induction_result :
      ∀ k : ℕ, ∀ e f g h : ℕ,
      0 < e → 0 < f → 0 < g → 0 < h →
      e*h=f*g+1 → e+f+g+h=k →
      positiveCocycle20 a b c d e f g h := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro e f g h he hf hg hh hB hsum
      by_cases hef : e=f
      · have hgh : g < h := by
          by_contra hnot
          have hle : h ≤ g := by omega
          have hmul : e*h ≤ f*g := by
            calc
              e*h ≤ e*g := Nat.mul_le_mul_left e hle
              _ = f*g := by rw [hef]
          omega
        have hdetE : e*h=e*g+1 := by
          calc
            e*h=f*g+1 := hB
            _ = e*g+1 := by rw [hef]
        have hmul : e*(g+1) ≤ e*h :=
          Nat.mul_le_mul_left e (by omega)
        have he1 : e=1 := by
          nlinarith [hmul]
        have hf1 : f=1 := by omega
        have hhg : h=g+1 := by
          simpa [he1] using hdetE
        have hbase :=
          positive_cocycle_LsT_21
            a b c d g hg hb hc hd hA
        simpa [he1, hf1, hhg] using hbase
      · by_cases hfe : f < e
        · have hge : h ≤ g := by
            by_contra hnot
            have hhbig : g+1 ≤ h := by omega
            have hebig : f+1 ≤ e := by omega
            have hmul :
                (f+1)*(g+1) ≤ e*h :=
              Nat.mul_le_mul hebig hhbig
            nlinarith [hmul]
          by_cases hgh : g=h
          · have hdetG : e*g=f*g+1 := by
              calc
                e*g=e*h := by rw [hgh]
                _=f*g+1 := hB
            have hmul : (f+1)*g ≤ e*g :=
              Nat.mul_le_mul_right g (by omega)
            have hg1 : g=1 := by
              nlinarith [hmul]
            have hh1 : h=1 := by omega
            have headd : e=f+1 := by
              simpa [hg1] using hdetG
            have hbase :=
              positive_cocycle_TrL_21
                a b c d f hf hb hc hd hA
            simpa [headd, hg1, hh1] using hbase
          · have hhg : h < g := by omega
            have heSmall : 0 < e-f := by omega
            have hgSmall : 0 < g-h := by omega
            have heq : (e-f)+f=e := by omega
            have hgq : (g-h)+h=g := by omega
            have eq1 : e*h=(e-f)*h+f*h := by
              calc
                e*h=((e-f)+f)*h := by rw [heq]
                _=(e-f)*h+f*h := by ring
            have eq2 : f*g=f*(g-h)+f*h := by
              calc
                f*g=f*((g-h)+h) := by rw [hgq]
                _=f*(g-h)+f*h := by ring
            have hB' : (e-f)*h=f*(g-h)+1 := by omega
            have hsmaller : (e-f)+f+(g-h)+h < k := by
              omega
            have hrec :=
              ih ((e-f)+f+(g-h)+h)
                hsmaller (e-f) f (g-h) h
                heSmall hf hgSmall hh hB' rfl
            have hclose :=
              cocycle_append_lower_20
                a b c d (e-f) f (g-h) h 1
                hb hd hf hgSmall hh hA hB' hrec
            simpa only [
              mul_one,
              Nat.sub_add_cancel (Nat.le_of_lt hfe),
              Nat.sub_add_cancel (Nat.le_of_lt hhg)
            ] using hclose
        · have hef' : e < f := by omega
          have hgh : g < h := by
            by_contra hnot
            have hhg : h ≤ g := by omega
            have hele : e ≤ f := by omega
            have hmul : e*h ≤ f*g :=
              Nat.mul_le_mul hele hhg
            omega
          have hfSmall : 0 < f-e := by omega
          have hhSmall : 0 < h-g := by omega
          have heq : (f-e)+e=f := by omega
          have hgq : (h-g)+g=h := by omega
          have eq1 : e*h=e*(h-g)+e*g := by
            calc
              e*h=e*((h-g)+g) := by rw [hgq]
              _=e*(h-g)+e*g := by ring
          have eq2 : f*g=(f-e)*g+e*g := by
            calc
              f*g=((f-e)+e)*g := by rw [heq]
              _=(f-e)*g+e*g := by ring
          have hB' : e*(h-g)=(f-e)*g+1 := by
            omega
          have hsmaller : e+(f-e)+g+(h-g) < k := by
            omega
          have hrec :=
            ih (e+(f-e)+g+(h-g))
              hsmaller e (f-e) g (h-g)
              he hfSmall hg hhSmall hB' rfl
          have hprodC : 0 < c*e+d*g := by
            have hce : 0 < c*e := Nat.mul_pos hc he
            omega
          have hclose :=
            cocycle_append_upper_20
              a b c d e (f-e) g (h-g) 1
              hg hprodC hrec
          simpa only [
            mul_one,
            Nat.sub_add_cancel (Nat.le_of_lt hef'),
            Nat.sub_add_cancel (Nat.le_of_lt hgh)
          ] using hclose
  exact induction_result
    (e+f+g+h) e f g h he hf hg hh hB rfl

theorem phi_positive_product_law_21
    (a b c d e f g h : ℕ)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : a*d=b*c+1)
    (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hh : 0 < h)
    (hB : e*h=f*g+1) :
    phiPositive
      (a*e+b*g) (a*f+b*h)
      (c*e+d*g) (c*f+d*h)
    = phiPositive a b c d + phiPositive e f g h-3 := by
  exact universal_positive_cocycle_21
    a b c d e f g h hb hc hd hA he hf hg hh hB

#print axioms FinalProof.phi_LT_value_21
#print axioms FinalProof.positive_cocycle_LT_21
#print axioms FinalProof.positive_cocycle_TrL_21
#print axioms FinalProof.positive_cocycle_LsT_21
#print axioms FinalProof.universal_positive_cocycle_21
#print axioms FinalProof.phi_positive_product_law_21
#check FinalProof.phi_positive_product_law_21

end FinalProof
