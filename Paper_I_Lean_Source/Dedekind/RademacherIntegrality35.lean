import Dedekind.IntegralKuralNormalization
import Dedekind.LowerShear

set_option maxHeartbeats 3500000

namespace FinalProof

/-!
DedekindLab Test 35 — corrected Paper_1_Referee-Corrected-2026-11-22

The first task is independent of Kural's containment theorem:
prove integer-valuedness of Phi for a strictly positive
unimodular matrix, using only previously formalized finite
Dedekind-sum identities and the upper/lower shear formulas.

The descent is on c+d, the bottom-row sum. Each step has a
strictly smaller sum, and the exceptional equality cases are
handled explicitly. No integrality assertion is imported as an axiom.

The square-case half-weight result still assumes the published
24-divisibility of the actual Kural lift; it does NOT assume
Psi is integral. A later test must formalize Kural containment.
-/

-- A convenient base matrix with Phi=3.
theorem phi_base_35 : phiPositive 1 1 1 2 = 3 := by
  norm_num [phiPositive, dedekindNat, sawNat, Finset.sum_range_succ]

-- One of the boundary families of positive unimodular matrices.
theorem phi_boundary_35 (c : ℕ) (hc : 0 < c) :
    phiPositive 1 1 c (c+1) = 4 - (c : ℚ) := by
  have hcsub : c-1+1=c := by omega
  have hleft : 1+(c-1)=c := by omega
  have hright : 2+(c-1)=c+1 := by omega
  have hs := phi_left_lower_shear_19
    1 1 1 2 (c-1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [mul_one] at hs
  rw [hleft, hright, phi_base_35] at hs
  have hcast : ((c-1 : ℕ) : ℚ) = (c : ℚ)-1 := by
    have hcq : ((c-1 : ℕ) : ℚ)+1 = (c : ℚ) := by
      exact_mod_cast hcsub
    linarith
  rw [hcast] at hs
  linarith

/-- Unconditional integer-valuedness of the positive-sector Rademacher Phi.
    The Dedekind sum here is the actual finite sum from Test 08D. -/
theorem phi_integral_positive_35 (a b c d : ℕ)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hdet : a*d = b*c+1) :
    ∃ z : ℤ, phiPositive a b c d = (z : ℚ) := by
  have aux :
      ∀ n : ℕ, ∀ a b c d : ℕ,
        c+d=n → 0 < b → 0 < c → 0 < d →
        a*d=b*c+1 →
        ∃ z : ℤ, phiPositive a b c d = (z : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b c d hsum hb hc hd hdet
      rcases lt_trichotomy c d with hlt | heq | hgt
      · -- c < d. The top row has a ≤ b.
        have hab : a ≤ b := by
          by_contra hn
          have hba : b+1 ≤ a := by omega
          have hdc : c+1 ≤ d := by omega
          have hmul : (b+1)*(c+1) ≤ a*d := by
            calc
              (b+1)*(c+1) ≤ a*(c+1) :=
                Nat.mul_le_mul_right (c+1) hba
              _ ≤ a*d := Nat.mul_le_mul_left a hdc
          nlinarith [hmul, hdet]
        by_cases heqab : a=b
        · -- Equality forces a=b=1 and d=c+1.
          have hadd : d-c+c=d := by omega
          have hproduct : a*(d-c)=1 := by
            have hrew : a*((d-c)+c)=a*c+1 := by
              simpa only [heqab, hadd] using hdet
            nlinarith [hrew]
          have ha1 : a=1 :=
            Nat.dvd_one.mp ⟨d-c, hproduct.symm⟩
          have hdc1 : d-c=1 :=
            Nat.dvd_one.mp ⟨a, by simpa [mul_comm] using hproduct.symm⟩
          have hdc : d=c+1 := by omega
          have hphi : phiPositive a b c d = 4-(c:ℚ) := by
            rw [← heqab, ha1, hdc]
            exact phi_boundary_35 c hc
          refine ⟨4-(c:ℤ), ?_⟩
          rw [hphi]
          push_cast
          ring
        · -- Strict column subtraction: M = M' U.
          have hnewb : 0 < b-a := by omega
          have hnewd : 0 < d-c := by omega
          have hbadd : b-a+a=b := by omega
          have hdadd : d-c+c=d := by omega
          have hnewdet : a*(d-c) = (b-a)*c+1 := by
            have hrew : a*((d-c)+c)=((b-a)+a)*c+1 := by
              simpa only [hbadd, hdadd] using hdet
            nlinarith [hrew]
          have hsmall : c+(d-c)<n := by omega
          obtain ⟨z,hz⟩ :=
            ih (c+(d-c)) hsmall a (b-a) c (d-c)
              rfl hnewb hc hnewd hnewdet
          have hshear :=
            phi_right_shear_18 a (b-a) c (d-c) 1 hc
          simp only [mul_one] at hshear
          rw [hbadd, hdadd] at hshear
          refine ⟨z+1, ?_⟩
          rw [hshear, hz]
          push_cast
          ring
      · -- c=d: determinant 1 implies c=d=1.
        have hcop : Nat.Coprime d c :=
          determinant_coprime_dc_14 a b c d hdet
        have hd1 : d=1 := by
          have hg : Nat.gcd d d=1 := by
            simpa [Nat.Coprime, heq] using hcop
          simpa using hg
        have hc1 : c=1 := heq.trans hd1
        refine ⟨((a+1 : ℕ) : ℤ), ?_⟩
        rw [hc1, hd1]
        norm_num [phiPositive, dedekindNat, sawNat, Finset.sum_range_succ]
      · -- d < c. The top row has b < a.
        have hba : b < a := by
          by_contra hn
          have hab : a ≤ b := by omega
          have hmul : a*d ≤ b*c := by
            calc
              a*d ≤ b*d := Nat.mul_le_mul_right d hab
              _ ≤ b*c := Nat.mul_le_mul_left b (by omega)
          omega
        have hnewa : 0 < a-b := by omega
        have hnewc : 0 < c-d := by omega
        have haadd : a-b+b=a := by omega
        have hcadd : c-d+d=c := by omega
        have hnewdet : (a-b)*d=b*(c-d)+1 := by
          have hrew : ((a-b)+b)*d=b*((c-d)+d)+1 := by
            simpa only [haadd, hcadd] using hdet
          nlinarith [hrew]
        have hsmall : (c-d)+d<n := by omega
        obtain ⟨z,hz⟩ :=
          ih ((c-d)+d) hsmall (a-b) b (c-d) d
            rfl hb hnewc hd hnewdet
        have hshear :=
          phi_right_lower_shear_19 (a-b) b (c-d) d 1
            hb hnewc hd hnewdet
        simp only [mul_one] at hshear
        rw [haadd, hcadd] at hshear
        refine ⟨z-1, ?_⟩
        rw [hshear, hz]
        push_cast
        ring
  exact aux (c+d) a b c d rfl hb hc hd hdet

/-- The actual matrix Psi is integral, without a hypothesis about Psi. -/
theorem psi_matrix_integral_35
    (q D u t : ℕ)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t)
    (hdet : D*t=q*q*u*u+1) :
    ∃ z : ℤ, psiMatrix24 q D u t = (z : ℚ) := by
  have hc : 0 < q*q*u := by positivity
  have hdet' : D*t=u*(q*q*u)+1 := by
    calc
      D*t=q*q*u*u+1 := hdet
      _=u*(q*q*u)+1 := by ring
  obtain ⟨z,hz⟩ :=
    phi_integral_positive_35 D u (q*q*u) t hu hc ht hdet'
  refine ⟨z-3, ?_⟩
  unfold psiMatrix24
  rw [hz]
  push_cast
  ring

/-- Removes the hPsiInt premise from Test 24's existing theorem.
    Still CONDITIONAL on the 12-divisibility of Kural's actual lift. -/
theorem square_weight_if_kural12_35
    (q D u t n : ℕ)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t)
    (hdet : D*t=q*q*u*u+1)
    (hq12 : q=12*n+1)
    (hKural12 : ∃ k : ℤ, originalKuralLift24 q D u t=12*(k:ℚ)) :
    ∃ w : ℤ, paperWeight23 q u t = (w : ℚ) := by
  have hpsi := psi_matrix_integral_35 q D u t hq hu ht hdet
  exact square_case_integrality_conditional_24
    q D u t n hq hu ht hdet hq12 hpsi hKural12

/-- The stronger odd-square half-weight, with no Psi integrality hypothesis.
    Kural's 24-divisible lift is still explicitly assumed. -/
theorem square_half_weight_if_kural24_35
    (q D u t n : ℕ)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t)
    (hdet : D*t=q*q*u*u+1)
    (hq24 : q=24*n+1)
    (hKural24 : ∃ k : ℤ, originalKuralLift24 q D u t=24*(k:ℚ)) :
    ∃ w : ℤ, paperWeight23 q u t = 2*(w : ℚ) := by
  obtain ⟨z,hz⟩ := psi_matrix_integral_35 q D u t hq hu ht hdet
  obtain ⟨k,hk⟩ := hKural24
  let r : ℕ := 24*n*n+2*n
  have hqR : (q:ℚ)=24*(n:ℚ)+1 := by
    exact_mod_cast hq24
  have hQR : (q:ℚ)^2-1=24*(r:ℚ) := by
    rw [hqR]
    dsimp [r]
    push_cast
    ring
  have hLift := original_lift_matrix_psi_24
    q D u t hq hu ht hdet
  rw [hk, hz, hQR] at hLift
  have hqz : (q:ℚ)*(z:ℚ)=(24*(n:ℚ)+1)*(z:ℚ) := by
    rw [hqR]
  have hZ : -(z:ℚ) =
      24*((k:ℚ)+(r:ℚ)*(q:ℚ)*(u:ℚ)*(D:ℚ)+(n:ℚ)*(z:ℚ)) := by
    nlinarith [hLift, hqz]
  refine ⟨k+(r:ℤ)*(q:ℤ)*(u:ℤ)*(D:ℤ)+(n:ℤ)*z, ?_⟩
  rw [matrix_weight_paper_weight_24 q D u t hq hu ht hdet, hz]
  have hZ' : -(z:ℚ)/12 =
      2*((k:ℚ)+(r:ℚ)*(q:ℚ)*(u:ℚ)*(D:ℚ)+(n:ℚ)*(z:ℚ)) := by
    linarith
  convert hZ' using 1; push_cast; ring

#print axioms FinalProof.phi_base_35
#print axioms FinalProof.phi_boundary_35
#print axioms FinalProof.phi_integral_positive_35
#print axioms FinalProof.psi_matrix_integral_35
#print axioms FinalProof.square_weight_if_kural12_35
#print axioms FinalProof.square_half_weight_if_kural24_35

#check FinalProof.phi_integral_positive_35
#check FinalProof.square_half_weight_if_kural24_35

end FinalProof
