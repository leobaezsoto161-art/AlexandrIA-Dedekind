import Dedekind.OriginalKuralBridge

-- Test 92-R4: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

set_option maxHeartbeats 2200000

namespace FinalProof

/-!
Test 24: exact identity of the positive-matrix
Rademacher symbol with Paper I's Dedekind expression.

The final integrality theorem is explicitly CONDITIONAL
on two published inputs: integer-valuedness of Psi and
Kural's original lifted-label containment.
No new axioms are introduced.
-/

theorem coprime_of_det_24 (D t x y : ℕ)
    (h : D*t = x*y+1) : Nat.Coprime t x := by
  change Nat.gcd t x = 1
  have hdleft : Nat.gcd t x ∣ D*t := by
    obtain ⟨v,hv⟩ := Nat.gcd_dvd_left t x
    refine ⟨D*v, ?_⟩
    calc
      D*t = D*(Nat.gcd t x*v) :=
        congrArg (fun z : ℕ => D*z) hv
      _ = Nat.gcd t x*(D*v) := by ring
  have hdright : Nat.gcd t x ∣ x*y := by
    obtain ⟨v,hv⟩ := Nat.gcd_dvd_right t x
    refine ⟨v*y, ?_⟩
    calc
      x*y = (Nat.gcd t x*v)*y :=
        congrArg (fun z : ℕ => z*y) hv
      _ = Nat.gcd t x*(v*y) := by ring
  have hsub : D*t - x*y = 1 := by omega
  have hdsub : Nat.gcd t x ∣ D*t - x*y :=
    Nat.dvd_sub hdleft hdright
  apply Nat.dvd_one.mp
  simpa only [hsub] using hdsub

theorem coprimalities_24 (q D u t : ℕ)
    (hdet : D*t = q*q*u*u+1) :
    Nat.Coprime t u ∧ Nat.Coprime t q := by
  constructor
  · apply coprime_of_det_24 D t u (q*q*u)
    calc
      D*t = q*q*u*u+1 := hdet
      _ = u*(q*q*u)+1 := by ring
  · apply coprime_of_det_24 D t q (q*u*u)
    calc
      D*t = q*q*u*u+1 := hdet
      _ = q*(q*u*u)+1 := by ring

theorem inverse_lift_24 (q D u t : ℕ)
    (hdet : D*t = q*q*u*u+1) :
    (t*D)%q = 1%q := by
  rw [Nat.mul_comm t D, hdet]
  simp [Nat.add_mod, Nat.mul_mod, Nat.mul_assoc]

def psiMatrix24 (q D u t : ℕ) : ℚ :=
  phiPositive D u (q*q*u) t - 3

theorem matrix_psi_dedekind_24
    (q D u t : ℕ)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t)
    (hdet : D*t = q*q*u*u+1) :
    psiMatrix24 q D u t =
      12*dedekindNat (q*q*u) t
      - (((q:ℚ)^2-1)*(u:ℚ))/(t:ℚ) := by
  have hc : 0 < q*q*u := by positivity
  have hdet' : D*t = (q*q*u)*u+1 := by
    calc
      D*t = q*q*u*u+1 := hdet
      _ = (q*q*u)*u+1 := by ring
  have hcop : Nat.Coprime t (q*q*u) :=
    coprime_of_det_24 D t (q*q*u) u hdet'
  have hrec := scaledReciprocity_universal
    t (q*q*u) hcop ht hc
  unfold scaledReciprocity at hrec
  have ht0 : (t:ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ht)
  have hq0 : (q:ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hq)
  have hu0 : (u:ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hu)
  have hdetQ : (D:ℚ)*(t:ℚ) =
      (q:ℚ)^2*(u:ℚ)^2+1 := by
    have h : (D:ℚ)*(t:ℚ) =
        (q:ℚ)*(q:ℚ)*(u:ℚ)*(u:ℚ)+1 := by
      exact_mod_cast hdet
    nlinarith [h]
  have hcast : ((q*q*u:ℕ):ℚ) =
      (q:ℚ)^2*(u:ℚ) := by
    push_cast
    ring
  unfold psiMatrix24 phiPositive
  rw [hcast] at hrec ⊢
  field_simp [ht0, hq0, hu0] at hrec ⊢
  nlinarith [hdetQ]

theorem matrix_weight_paper_weight_24
    (q D u t : ℕ)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t)
    (hdet : D*t = q*q*u*u+1) :
    paperWeight23 q u t =
      -psiMatrix24 q D u t/12 := by
  have hp :=
    matrix_psi_dedekind_24 q D u t hq hu ht hdet
  have hc :=
    original_kural_dedekind_cancel_23 q D u t ht hdet
  unfold paperWeight23
  rw [hp]
  linarith

def originalKuralLift24 (q D u t : ℕ) : ℚ :=
  originalKuralLabel23 q u t
    - (((q:ℚ)^2-1)*(q:ℚ)*(u:ℚ)*(D:ℚ))

theorem original_lift_matrix_psi_24
    (q D u t : ℕ)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t)
    (hdet : D*t = q*q*u*u+1) :
    originalKuralLift24 q D u t =
      -(q:ℚ)*psiMatrix24 q D u t
      - (((q:ℚ)^2-1)*(q:ℚ)*(u:ℚ)*(D:ℚ)) := by
  have hp :=
    matrix_psi_dedekind_24 q D u t hq hu ht hdet
  rw [hp]
  unfold originalKuralLift24 originalKuralLabel23
  ring

theorem square_case_integrality_conditional_24
    (q D u t n : ℕ)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t)
    (hdet : D*t = q*q*u*u+1)
    (hq12 : q = 12*n+1)
    (hPsiInt :
      ∃ z:ℤ, psiMatrix24 q D u t = (z:ℚ))
    (hKural12 :
      ∃ k:ℤ, originalKuralLift24 q D u t =
        12*(k:ℚ)) :
    ∃ w:ℤ, paperWeight23 q u t = (w:ℚ) := by
  obtain ⟨z,hz⟩ := hPsiInt
  obtain ⟨k,hk⟩ := hKural12
  let r : ℕ := 12*n*n+2*n
  have hqR : (q:ℚ) = 12*(n:ℚ)+1 := by
    exact_mod_cast hq12
  have hQR : (q:ℚ)^2-1 = 12*(r:ℚ) := by
    rw [hqR]
    dsimp [r]
    push_cast
    ring
  have hLift := original_lift_matrix_psi_24
    q D u t hq hu ht hdet
  rw [hk,hz,hQR] at hLift
  have hqz :
      (q:ℚ)*(z:ℚ) =
      (12*(n:ℚ)+1)*(z:ℚ) := by
    rw [hqR]
  have hZ : -(z:ℚ) =
      12*((k:ℚ)
          +(r:ℚ)*(q:ℚ)*(u:ℚ)*(D:ℚ)
          +(n:ℚ)*(z:ℚ)) := by
    nlinarith [hLift,hqz]
  refine
    ⟨k+(r:ℤ)*(q:ℤ)*(u:ℤ)*(D:ℤ)+(n:ℤ)*z, ?_⟩
  rw [
    matrix_weight_paper_weight_24
      q D u t hq hu ht hdet,
    hz
  ]
  have hZ' : -(z:ℚ)/12 =
      ((k:ℚ)
       +(r:ℚ)*(q:ℚ)*(u:ℚ)*(D:ℚ)
       +(n:ℚ)*(z:ℚ)) := by
    linarith
  convert hZ' using 1 <;> push_cast <;> ring

#print axioms FinalProof.coprime_of_det_24
#print axioms FinalProof.coprimalities_24
#print axioms FinalProof.inverse_lift_24
#print axioms FinalProof.matrix_psi_dedekind_24
#print axioms FinalProof.matrix_weight_paper_weight_24
#print axioms FinalProof.original_lift_matrix_psi_24
#print axioms FinalProof.square_case_integrality_conditional_24

#check FinalProof.square_case_integrality_conditional_24

end FinalProof
