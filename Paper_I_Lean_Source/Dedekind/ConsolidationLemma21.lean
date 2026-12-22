import Dedekind.ConsolidationFamily
import Dedekind.PaperI_Lemma51Arithmetic
import Dedekind.KuralContainmentBridge36

namespace FinalProof.Consolidation

private theorem diagonal_residues (D t x : ℕ) (det : D*t = x^2+1) :
    (t%2=1 ∨ D%2=1) ∧ t%3≠0 ∧ D%3≠0 := by
  have mod_det (p : ℕ) : (D%p)*(t%p) ≡ (x%p)^2+1 [MOD p] := by
    calc
      (D%p)*(t%p) ≡ D*t [MOD p] := (Nat.mod_modEq D p).mul (Nat.mod_modEq t p)
      _ = x^2+1 := det
      _ ≡ (x%p)^2+1 [MOD p] := ((Nat.mod_modEq x p).pow 2).symm.add_right 1
  have four : ∀ a b x : Fin 4, a.val*b.val ≡ x.val^2+1 [MOD 4] →
      b.val%2=1 ∨ a.val%2=1 := by decide
  have three : ∀ a b x : Fin 3, a.val*b.val ≡ x.val^2+1 [MOD 3] →
      b.val≠0 ∧ a.val≠0 := by decide
  have h4 := four ⟨D%4, Nat.mod_lt _ (by decide)⟩ ⟨t%4, Nat.mod_lt _ (by decide)⟩
    ⟨x%4, Nat.mod_lt _ (by decide)⟩ (mod_det 4)
  have h3 := three ⟨D%3, Nat.mod_lt _ (by decide)⟩ ⟨t%3, Nat.mod_lt _ (by decide)⟩
    ⟨x%3, Nat.mod_lt _ (by decide)⟩ (mod_det 3)
  change (t%4)%2=1 ∨ (D%4)%2=1 at h4
  exact ⟨by omega, h3⟩

private theorem level_factor (q : ℕ) (ho : Odd q) :
    ((q.gcd 3 : ℕ) : ZMod 12) * ((q : ZMod 12)^2-1) = 0 := by
  have gcd_reduce : q.gcd 3 = (q%3).gcd 3 := (Nat.gcd_comm q 3).trans (Nat.gcd_rec 3 q)
  have tab : ∀ i : Fin 12, i.val%2=1 →
      ((((i.val%3).gcd 3 : ℕ) : ZMod 12) * ((i.val : ZMod 12)^2-1))=0 := by decide
  obtain ⟨l,hl⟩ := ho
  have h := tab ⟨q%12, Nat.mod_lt _ (by decide)⟩ (by change (q%12)%2=1; omega)
  change (((((q%12)%3).gcd 3 : ℕ) : ZMod 12) * (((q%12 : ℕ) : ZMod 12)^2-1))=0 at h
  rwa [show (q%12)%3=q%3 by omega, ← gcd_reduce, ZMod.natCast_mod] at h

/-- For an odd diagonal entry t, the companion in the frozen phase identity
is the transpose. The certified square parity makes the J-difference even. -/
private theorem divisible_at_odd_diagonal (q D u t : ℕ) (hq : 0 < q) (ho : Odd q)
    (hu : 0 < u) (ht : 0 < t) (ht2 : t%2=1) (ht3 : t%3≠0)
    (det : D*t=q*q*u*u+1) (z : ℤ) (hz : psiMatrix24 q D u t = (z : ℚ)) :
    (12 : ℤ) ∣ (q.gcd 3 : ℕ)*z := by
  obtain ⟨tu,tq⟩ := coprimalities_24 q D u t det
  have par := Lemma51Arithmetic.square_parity t u q ht2
    (Nat.coprime_mul_iff_left.mpr ⟨tu.symm,tq.symm⟩)
  rw [show u*q^2=q*q*u by ring] at par
  have even : (2 : ℤ) ∣ ((J52_R1 t u : ℤ)-(J52_R1 t (q*q*u) : ℤ)) := by omega
  obtain ⟨k,hk⟩ := even
  have main := Lemma51Arithmetic.phase_identity (q*q) D u u t (by positivity) hu det
  have tr := phi_transpose_clean_14 D u (q*q*u) t hu (by positivity) ht
    (by simpa only [mul_comm u (q*q*u)] using det)
  have phase : phiPositive D (q*q*u) u t - phiPositive D u (q*q*u) t = -2*(z : ℚ) := by
    unfold psiMatrix24 at hz
    linarith
  rw [phase] at main
  have I : (t : ℤ)^2*(-2*z) = (t : ℤ)*(((q*q : ℕ) : ℤ)-1)*(u+u) +
      12*((J52_R1 t u : ℤ)-(J52_R1 t (q*q*u) : ℤ)) := by exact_mod_cast main
  rw [hk] at I
  push_cast at I
  have H : (t : ℤ)^2*z = -(t : ℤ)*((q : ℤ)^2-1)*u-12*k := by nlinarith only [I]
  have Hmod := congrArg (fun n : ℤ => (n : ZMod 12)) H
  push_cast at Hmod
  have tsq : (t : ZMod 12)^2 = 1 := by
    have tab : ∀ i : Fin 12, i.val%2=1 → i.val%3≠0 → (i.val : ZMod 12)^2=1 := by decide
    have h := tab ⟨t%12,Nat.mod_lt _ (by decide)⟩
      (by change (t%12)%2=1; omega) (by change (t%12)%3≠0; omega)
    simpa only [ZMod.natCast_mod] using h
  have zmod : (z : ZMod 12) = -(t : ZMod 12)*((q : ZMod 12)^2-1)*u := by
    simpa only [tsq, one_mul, show (12 : ZMod 12)=0 by decide, zero_mul,sub_zero] using Hmod
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
  push_cast
  rw [zmod]
  linear_combination -(t : ZMod 12)*(u : ZMod 12)*level_factor q ho

private theorem integral_family_weight (q D u t : ℕ) (hq : 0 < q) (ho : Odd q)
    (hD : 0 < D) (hu : 0 < u) (ht : 0 < t) (det : D*t=q*q*u*u+1) :
    ∃ w : ℤ, weight (q.gcd 3) (familyMatrix q D u t det) = (w : ℚ) := by
  obtain ⟨z,hz⟩ := psi_matrix_integral_35 q D u t hq hu ht det
  obtain ⟨par,t3,D3⟩ := diagonal_residues D t (q*u) (by rw [det]; ring)
  have div : (12 : ℤ) ∣ (q.gcd 3 : ℕ)*z := by
    rcases par with t2 | D2
    · exact divisible_at_odd_diagonal q D u t hq ho hu ht t2 t3 det z hz
    · have inv : dedekindNat D (q*q*u) = dedekindNat t (q*q*u) := by
        apply dedekindNat_inversion _ _ _ (by positivity)
        rw [det, Nat.add_mod]
        simp
      have swap : psiMatrix24 q t u D = psiMatrix24 q D u t := by
        unfold psiMatrix24 phiPositive
        rw [inv,add_comm (t : ℚ) (D : ℚ)]
      exact divisible_at_odd_diagonal q t u D hq ho hu hD D2 D3
        (by simpa only [mul_comm t D] using det) z (swap.trans hz)
  obtain ⟨k,hk⟩ := div
  refine ⟨-k,?_⟩
  rw [weight, psi_familyMatrix, hz]
  have K := congrArg (fun i : ℤ => (i : ℚ)) hk
  push_cast at K ⊢
  linarith

/-- The value has the admissibility conditions of (1.3) and agrees modulo Q
with the actual integral lift (1.4) at t* = D. -/
def RepresentsKural (q D u t : ℕ) (value : ℚ) : Prop :=
  t ∣ (q*u)^2+1 ∧ ((q*u)*q).Coprime t ∧ t*D ≡ 1 [MOD q] ∧
  ∃ v k : ℤ, value = (v : ℚ) ∧
    originalKuralLift24 q D u t = (v : ℚ) + ((q : ℚ)^2-1)*(k : ℚ)

/-- Paper I V2, Lemma 2.1, including the integrality in (2.4) and the
representative in (2.5), for both possible values of gcd(q,3). -/
theorem paperI_lemma_2_1 (q : ℕ) (hq : 1 < q) (ho : Odd q) (A : SL) (hA : A ∈ family q) :
    let D := (A 0 0).toNat
    let u := (A 0 1).toNat
    let t := (A 1 1).toNat
    let d := q.gcd 3
    let H : ℚ := (d : ℚ)*((q : ℚ)^2-1)/12
    weight d A = (u : ℚ)*H/t + (d : ℚ)*dedekindNat u t ∧
    (∃ w : ℤ, weight d A = (w : ℚ)) ∧
    originalKuralLabel23 q u t = (12*(q : ℚ)/d)*weight d A ∧
    RepresentsKural q D u t (originalKuralLabel23 q u t) := by
  obtain ⟨D,u,t,hD,hu,ht,det,rfl⟩ := family_coordinates hA
  dsimp only
  change weight _ _ = (u : ℚ)*(_ : ℚ)/t + _*dedekindNat u t ∧
    (∃ w : ℤ, weight _ _ = (w : ℚ)) ∧
    originalKuralLabel23 q u t = _ ∧ RepresentsKural q D u t _
  have qp : 0 < q := by omega
  have wt := weight_familyMatrix (q.gcd 3) q D u t det qp hu ht
  refine ⟨?_, integral_family_weight q D u t qp ho hD hu ht det, ?_, ?_⟩
  · rw [wt]
    unfold paperWeight23
    ring
  · have dp : 0 < q.gcd 3 := Nat.gcd_pos_of_pos_right _ (by decide)
    have dn : ((q.gcd 3 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast dp.ne'
    rw [original_kural_label_bridge_23 q D u t ht det, wt]
    field_simp
  · obtain ⟨tu,tq⟩ := coprimalities_24 q D u t det
    obtain ⟨v,hv⟩ := original_kural_label_integer_36 q D u t qp hu ht det
    refine ⟨kural_divisibility_23 q D u t det,
      (tq.symm.mul_left tu.symm).mul_left tq.symm,
      inverse_lift_24 q D u t det,v,-((q : ℤ)*u*D),hv,?_⟩
    rw [originalKuralLift24, hv]
    push_cast
    ring

end FinalProof.Consolidation
