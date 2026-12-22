import Newman.SignedZolotarev
import Newman.PhaseReduction
import Citadel75G.Theorem15
import Mathlib.Tactic

-- Test 92-R4: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Finset
open scoped BigOperators
open FinalProof
open FinalProof.Citadel75E

namespace FinalProof.Newman76F

set_option maxHeartbeats 4000000

-- The signed inversion count is exactly the historical manuscript count.
theorem signed_inversion_jacobi (u : ℤ) (n : ℕ)
    (hn : 0 < n) (ho : Odd n) (hc : Int.gcd u (n : ℤ) = 1) :
    (-1 : ℤ) ^ signedInversionCount u n = jacobiSym u n := by
  have h := Newman76E.generalized_zolotarev_signed u n hn ho hc
  unfold Newman76E.signedModularPermutation at h
  rw [Newman76D.modularPermutation_compatibility,
    Citadel75B.modular_inversion_sign] at h
  rw [Citadel75E.signed_inversion_count_eq u n hn]
  exact h

-- Signed Meyer, in its integral numerator normalization.
def meyerNumerator (u : ℤ) (n : ℕ) : ℤ :=
  ((n : ℤ)-1)*((n : ℤ)-2)-4*(signedInversionCount u n : ℤ)

theorem meyer_numerator_cast (u : ℤ) (n : ℕ) (hn : 0 < n)
    (hc : Int.gcd u (n : ℤ) = 1) :
    (meyerNumerator u n : ℚ) = 12*(n : ℚ)*dedekindZ u n := by
  unfold meyerNumerator
  push_cast
  linear_combination -4 * (Citadel75G.paperI_meyer_signed u n hn hc)

-- Exact scaled numerator of the actual canonical sawtooth.
def sawNumerator (u : ℤ) (n : ℕ) : ℤ :=
  if u % (n : ℤ) = 0 then 0 else 2*(u % (n : ℤ))-(n : ℤ)

theorem saw_numerator_cast (u : ℤ) (n : ℕ) (hn : 0 < n) :
    (sawNumerator u n : ℚ) = 2*(n : ℚ)*sawZ u n := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases h : u % (n : ℤ) = 0
  · simp [sawNumerator, sawZ, h]
  · simp only [sawNumerator, sawZ, h, if_false]
    push_cast
    field_simp [hnq] <;> ring

-- From the finite sum itself: 12 n² s(u,n) is divisible by 3.
theorem scaled_meyer_div_three (u : ℤ) (n : ℕ) (hn : 0 < n)
    (hc : Int.gcd u (n : ℤ) = 1) :
    (3 : ℤ) ∣ (n : ℤ)*meyerNumerator u n := by
  let W : ℤ := ∑ r ∈ range n,
    sawNumerator (r : ℤ) n * sawNumerator (u*(r : ℤ)) n
  refine ⟨W, ?_⟩
  have hq : (n : ℚ)*(meyerNumerator u n : ℚ) = 3*(W : ℚ) := by
    rw [meyer_numerator_cast u n hn hc]
    unfold dedekindZ
    dsimp [W]
    push_cast
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [saw_numerator_cast (r : ℤ) n hn,
      saw_numerator_cast (u*(r : ℤ)) n hn]
    ring
  exact_mod_cast hq

-- The determinant supplies coprimality; it is not an extra assumption.
theorem determinant_coprime (a b : ℤ) (c d : ℕ)
    (hdet : a*(d : ℤ)-b*(c : ℤ)=1) : c.Coprime d := by
  let g := Nat.gcd c d
  obtain ⟨x,hx⟩ := Nat.gcd_dvd_left c d
  obtain ⟨y,hy⟩ := Nat.gcd_dvd_right c d
  have hx' : (c : ℤ) = (g : ℤ)*(x : ℤ) := by
    dsimp [g]
    exact_mod_cast hx
  have hy' : (d : ℤ) = (g : ℤ)*(y : ℤ) := by
    dsimp [g]
    exact_mod_cast hy
  have h1 : (g : ℤ) ∣ (1 : ℤ) := by
    refine ⟨a*(y : ℤ)-b*(x : ℤ), ?_⟩
    linear_combination -hdet+a*hy'-b*hx'
  have h2 : g ∣ 1 := by exact_mod_cast h1
  exact Nat.dvd_one.mp h2

-- P is the actual Dedekind phase, with the -3 branch term.
def dedekindPhase (a : ℤ) (c d : ℕ) : ℚ :=
  ((a : ℚ)+(d : ℚ))/(c : ℚ)-12*dedekindZ (d : ℤ) c-3

def phaseC (a : ℤ) (c d : ℕ) : ℤ :=
  a+(d : ℤ)-3*(c : ℤ)-meyerNumerator (d : ℤ) c

def phaseD (b : ℤ) (c d : ℕ) : ℤ :=
  b-(c : ℤ)+meyerNumerator (c : ℤ) d

-- cP and dP are both actual integers, via Meyer and reciprocity.
theorem phaseC_cast (a : ℤ) (c d : ℕ) (hc : 0 < c)
    (hcop : Int.gcd (d : ℤ) (c : ℤ) = 1) :
    (c : ℚ)*dedekindPhase a c d = (phaseC a c d : ℚ) := by
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold dedekindPhase phaseC
  push_cast
  rw [meyer_numerator_cast (d : ℤ) c hc hcop]
  field_simp [hcq] <;> ring

theorem phaseD_cast (a b : ℤ) (c d : ℕ)
    (hc : 0 < c) (hd : 0 < d) (hcop : c.Coprime d)
    (hdet : a*(d : ℤ)-b*(c : ℤ)=1) :
    (d : ℚ)*dedekindPhase a c d = (phaseD b c d : ℚ) := by
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdetq : (a : ℚ)*(d : ℚ)-(b : ℚ)*(c : ℚ)=1 := by
    exact_mod_cast hdet
  have hcd : Int.gcd (c : ℤ) (d : ℤ)=1 := by
    simpa using (show Nat.gcd c d = 1 from hcop)
  have hrec := scaledReciprocity_universal c d hcop hc hd
  unfold scaledReciprocity at hrec
  rw [← dedekindZ_nat_agrees c d, ← dedekindZ_nat_agrees d c] at hrec
  have hrec2 : (c : ℚ)*(d : ℚ)*
      (12*dedekindZ (c : ℤ) d+12*dedekindZ (d : ℤ) c) =
        (c : ℚ)^2+(d : ℚ)^2+1-3*(c : ℚ)*(d : ℚ) := by
    rw [hrec]
    field_simp [hcq, hdq] <;> ring
  calc
    _ = ((a : ℚ)*(d : ℚ)+(d : ℚ)^2-
          12*(c : ℚ)*(d : ℚ)*dedekindZ (d : ℤ) c-
          3*(c : ℚ)*(d : ℚ))/(c : ℚ) := by
      unfold dedekindPhase
      field_simp [hcq] <;> ring
    _ = ((b : ℚ)*(c : ℚ)-(c : ℚ)^2+
          12*(c : ℚ)*(d : ℚ)*dedekindZ (c : ℤ) d)/(c : ℚ) := by
      apply congrArg (fun x : ℚ => x/(c : ℚ))
      linear_combination hdetq-hrec2
    _ = (b : ℚ)-(c : ℚ)+12*(d : ℚ)*dedekindZ (c : ℤ) d := by
      field_simp [hcq] <;> ring
    _ = (phaseD b c d : ℚ) := by
      unfold phaseD
      push_cast
      rw [meyer_numerator_cast (c : ℤ) d hd hcd]

-- A determinant-based Bezout combination proves P is integral.
def phaseInt (a b : ℤ) (c d : ℕ) : ℤ :=
  a*phaseD b c d-b*phaseC a c d

theorem phaseInt_cast (a b : ℤ) (c d : ℕ)
    (hc : 0 < c) (hd : 0 < d) (hcop : c.Coprime d)
    (hdet : a*(d : ℤ)-b*(c : ℤ)=1) :
    (phaseInt a b c d : ℚ) = dedekindPhase a c d := by
  have hdc : Int.gcd (d : ℤ) (c : ℤ)=1 := by
    simpa using (show Nat.gcd d c = 1 from hcop.symm)
  have hdetq : (a : ℚ)*(d : ℚ)-(b : ℚ)*(c : ℚ)=1 := by
    exact_mod_cast hdet
  unfold phaseInt
  push_cast
  rw [← phaseD_cast a b c d hc hd hcop hdet,
    ← phaseC_cast a c d hc hdc]
  linear_combination dedekindPhase a c d * hdetq

-- Elementary divisibility facts, used only in the phase proof below.
theorem square_mod_three (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) :
    (3 : ℤ) ∣ x^2-1 := by
  by_cases h : x % 3 = 1
  · obtain ⟨t,ht⟩ : ∃ t : ℤ, x=3*t+1 := ⟨x/3, by omega⟩
    refine ⟨3*t^2+2*t, ?_⟩
    rw [ht]
    ring
  · obtain ⟨t,ht⟩ : ∃ t : ℤ, x=3*t+2 := ⟨x/3, by omega⟩
    refine ⟨3*t^2+4*t+1, ?_⟩
    rw [ht]
    ring

theorem odd_square_div_eight (x t : ℤ) (h : x=2*t+1) :
    (8 : ℤ) ∣ x^2-1 := by
  by_cases ht : t % 2 = 0
  · obtain ⟨r,hr⟩ : ∃ r : ℤ, t=2*r := ⟨t/2, by omega⟩
    refine ⟨2*r^2+r, ?_⟩
    rw [h,hr]
    ring
  · obtain ⟨r,hr⟩ : ∃ r : ℤ, t=2*r+1 := ⟨t/2, by omega⟩
    refine ⟨2*r^2+3*r+1, ?_⟩
    rw [h,hr]
    ring

-- Exact arithmetic multiplier theorem. No assumed phase integrality,
-- no assumed coprimality, and no restriction on the parity of c.
theorem dedekind_newman_phase (a b : ℤ) (c d : ℕ)
    (hc : 0 < c) (hd : 0 < d) (hodd : Odd d)
    (hdet : a*(d : ℤ)-b*(c : ℤ)=1) :
    ∃ p : ℤ, dedekindPhase a c d = (p : ℚ) ∧
      (24 : ℤ) ∣ p-Newman76A.uniformPhase a b (c : ℤ) (d : ℤ)-
        12*(signedInversionCount (c : ℤ) d : ℤ) ∧
      (-1 : ℤ)^signedInversionCount (c : ℤ) d = jacobiSym (c : ℤ) d := by
  have hcop := determinant_coprime a b c d hdet
  have hcd : Int.gcd (c : ℤ) (d : ℤ)=1 := by
    simpa using (show Nat.gcd c d=1 from hcop)
  have hdc : Int.gcd (d : ℤ) (c : ℤ)=1 := by
    simpa using (show Nat.gcd d c=1 from hcop.symm)
  have hpar := signed_inversion_jacobi (c : ℤ) d hd hodd hcd
  let C : ℤ := c
  let D : ℤ := d
  let p : ℤ := phaseInt a b c d
  let e : ℤ := Newman76A.uniformPhase a b C D
  let i : ℤ := signedInversionCount (c : ℤ) d
  let tC := meyerNumerator (d : ℤ) c
  let tD := meyerNumerator (c : ℤ) d
  have hp : (p : ℚ)=dedekindPhase a c d :=
    phaseInt_cast a b c d hc hd hcop hdet
  have hdet' : a*D-b*C=1 := hdet
  have hcp : C*p=a+D-3*C-tC := by
    change (c : ℤ)*p=phaseC a c d
    have hq := phaseC_cast a c d hc hdc
    rw [← hp] at hq
    exact_mod_cast hq
  have hdp : D*p=b-C+tD := by
    change (d : ℤ)*p=phaseD b c d
    have hq := phaseD_cast a b c d hc hd hcop hdet
    rw [← hp] at hq
    exact_mod_cast hq
  have htD : tD=(D-1)*(D-2)-4*i := rfl

  -- Polynomial identity following from the determinant and signed Meyer.
  have hpoly : D*(p-e)=(C-1)*(D^2-1)*(b*(C+1)+2)-4*i := by
    dsimp only [e]
    unfold Newman76A.uniformPhase
    linear_combination hdp+htD-C*hdet'

  -- Modulo 3: at least one of c,d is nonzero modulo 3.
  have hthree : (3 : ℤ) ∣ p-e := by
    by_cases hc3 : (3 : ℤ) ∣ C
    · obtain ⟨j,hj⟩ := hc3
      have hd3 : ¬ (3 : ℤ) ∣ D := by
        intro h
        obtain ⟨k,hk⟩ := h
        have he : (1 : ℤ)=3*(a*k-b*j) := by
          linear_combination -hdet'+a*hk-b*hj
        omega
      obtain ⟨l,hl⟩ := square_mod_three D hd3
      obtain ⟨w,hw⟩ := scaled_meyer_div_three (c : ℤ) d hd hcd
      change D*tD=3*w at hw
      refine ⟨-l*p+w+j*(b*D*C+D-a)+1-D, ?_⟩
      dsimp only [e]
      unfold Newman76A.uniformPhase
      linear_combination D*hdp-p*hl+hw+(b*D*C+D-a)*hj
    · obtain ⟨k,hk⟩ := square_mod_three C hc3
      obtain ⟨w,hw⟩ := scaled_meyer_div_three (d : ℤ) c hc hdc
      change C*tC=3*w at hw
      refine ⟨k*(b*D-p)-w-C^2-D+1+C*D, ?_⟩
      dsimp only [e]
      unfold Newman76A.uniformPhase
      linear_combination C*hcp+(b*D-p)*hk-hw

  -- Modulo 8: odd d has d²=1 modulo 8.
  obtain ⟨t,ht⟩ := hodd
  have ht' : d=2*t+1 := by omega
  have hdodd : D=2*(t : ℤ)+1 := by
    dsimp [D]
    exact_mod_cast ht'
  obtain ⟨k,hk⟩ := odd_square_div_eight D (t : ℤ) hdodd
  have hj : 1+3*D=2*(3*(t : ℤ)+2) := by rw [hdodd]; ring
  let X : ℤ := p-e-12*i
  let w : ℤ := (C-1)*(b*(C+1)+2)*k-i*(3*(t : ℤ)+2)
  have hDx : D*X=8*w := by
    dsimp only [X,w]
    linear_combination hpoly+(C-1)*(b*(C+1)+2)*hk-4*i*hj
  have h8 : (8 : ℤ) ∣ X := by
    refine ⟨D*w-k*X, ?_⟩
    linear_combination D*hDx-X*hk
  obtain ⟨v,hv⟩ := hthree
  have h3 : (3 : ℤ) ∣ X := by
    refine ⟨v-4*i, ?_⟩
    dsimp only [X]
    omega
  obtain ⟨r,hr⟩ := h3
  obtain ⟨s,hs⟩ := h8
  have h24 : (24 : ℤ) ∣ X := ⟨3*s-r, by omega⟩
  exact ⟨p,hp.symm,h24,hpar⟩

end FinalProof.Newman76F
