
import Dedekind.PaperI_Square59
import Dedekind.PaperI_Lemma51Arithmetic
import Dedekind.ConsolidationTheorem12

set_option maxHeartbeats 4000000

namespace FinalProof.Consolidation60

open FinalProof.Consolidation
open FinalProof.Consolidation59

theorem level24_60 (m : ℕ) (hc : m.Coprime 6) :
    ∃ H : ℕ, m^2*m^2 = 24*H+1 := by
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have hodd : m%2=1 := by omega
  have hthree : m%3 ≠ 0 := by omega
  refine ⟨2*((m^4-1)/48), ?_⟩
  calc
    m^2*m^2 = m^4 := by ring
    _ = 48*((m^4-1)/48)+1 :=
      eta_exponent_integer_33 m hodd hthree
    _ = _ := by ring

-- Level q rather than q²:
-- the companion is symmetric.

theorem psi24_at_odd_diagonal_60
    (m q D u t H : ℕ)
    (hqm : q=m^2)
    (hq : 0 < q)
    (hu : 0 < u)
    (ht : 0 < t)
    (ht2 : t%2=1)
    (ht3 : t%3 ≠ 0)
    (hQ : q*q=24*H+1)
    (det : D*t=q*q*u*u+1) :
    ∃ k : ℤ, psiMatrix24 q D u t = 24*(k:ℚ) := by

  obtain ⟨tu,tq⟩ := coprimalities_24 q D u t det

  have hmT : m.Coprime t := by
    apply Nat.Coprime.of_dvd_left
      (dvd_pow_self m (by decide : 2 ≠ 0))
    simpa only [← hqm] using tq.symm

  have hqu : (q*u).Coprime t :=
    Nat.coprime_mul_iff_left.mpr ⟨tq.symm,tu.symm⟩

  have par := Lemma51Arithmetic.square_parity t (q*u) m ht2
    (Nat.coprime_mul_iff_left.mpr ⟨hqu,hmT⟩)

  rw [show q*u*m^2=q*q*u by rw [← hqm]; ring] at par

  have even :
      (2:ℤ) ∣ ((J52_R1 t (q*u):ℤ)-
                (J52_R1 t (q*q*u):ℤ)) := by omega

  obtain ⟨k,hk⟩ := even

  obtain ⟨z,hz⟩ :=
    psi_matrix_integral_35 q D u t hq hu ht det

  have symdet : D*t=(q*u)*(q*u)+1 := by
    rw [det]
    ring

  have hqupos : 0 < q*u := Nat.mul_pos hq hu

  have sym :=
    phi_transpose_clean_14
      D (q*u) (q*u) t hqupos hqupos ht symdet

  have phase :
      phiPositive D (q*u) (q*u) t -
      phiPositive D u (q*q*u) t = -(z:ℚ) := by
    unfold psiMatrix24 at hz
    linarith only [sym,hz]

  have main :=
    Lemma51Arithmetic.phase_identity q D u (q*u) t
      hq hqupos
      (show D*t=q*u*(q*u)+1 by rw [det]; ring)

  rw [show q*(q*u)=q*q*u by ring,phase] at main

  have I :
      (t:ℤ)^2*(-z) =
        (t:ℤ)*((q:ℤ)-1)*((u:ℤ)+((q*u:ℕ):ℤ)) +
        12*((J52_R1 t (q*u):ℤ)-
            (J52_R1 t (q*q*u):ℤ)) := by
    exact_mod_cast main

  rw [hk] at I
  push_cast at I

  have E :
      (t:ℤ)^2*z =
        -(t:ℤ)*((q:ℤ)^2-1)*u-24*k := by
    linear_combination -I

  have QZ : (q:ℤ)^2-1=24*(H:ℤ) := by
    have eq :
        (q:ℤ)*(q:ℤ)=24*(H:ℤ)+1 := by
      exact_mod_cast hQ
    linear_combination eq

  have div : (24:ℤ) ∣ (t:ℤ)^2*z := by
    refine ⟨-(t:ℤ)*(H:ℤ)*u-k, ?_⟩
    rw [E,QZ]
    ring

  have tsq : (t:ZMod 24)^2=1 := by
    have tab :
        ∀ i : Fin 24,
          i.val%2=1 →
          i.val%3 ≠ 0 →
          (i.val:ZMod 24)^2=1 := by decide

    have h := tab
      ⟨t%24,Nat.mod_lt _ (by decide)⟩
      (by change (t%24)%2=1; omega)
      (by change (t%24)%3 ≠ 0; omega)

    simpa only [ZMod.natCast_mod] using h

  have zero :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mpr div

  push_cast at zero
  rw [tsq,one_mul] at zero

  obtain ⟨j,hj⟩ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp zero

  rw [hz]
  exact ⟨j,by exact_mod_cast hj⟩

-- Every admissible family has an odd diagonal.
-- Both diagonal entries are prime to 3.

theorem diagonal_residues_60
    (D t x : ℕ)
    (det : D*t=x^2+1) :
    (t%2=1 ∨ D%2=1) ∧
      t%3 ≠ 0 ∧ D%3 ≠ 0 := by

  have mod_det (p : ℕ) :
      (D%p)*(t%p) ≡ (x%p)^2+1 [MOD p] := by
    calc
      (D%p)*(t%p) ≡ D*t [MOD p] :=
        (Nat.mod_modEq D p).mul (Nat.mod_modEq t p)
      _ = x^2+1 := det
      _ ≡ (x%p)^2+1 [MOD p] :=
        ((Nat.mod_modEq x p).pow 2).symm.add_right 1

  have four :
      ∀ a b x : Fin 4,
        a.val*b.val ≡ x.val^2+1 [MOD 4] →
        b.val%2=1 ∨ a.val%2=1 := by decide

  have three :
      ∀ a b x : Fin 3,
        a.val*b.val ≡ x.val^2+1 [MOD 3] →
        b.val ≠ 0 ∧ a.val ≠ 0 := by decide

  have h4 := four
    ⟨D%4,Nat.mod_lt _ (by decide)⟩
    ⟨t%4,Nat.mod_lt _ (by decide)⟩
    ⟨x%4,Nat.mod_lt _ (by decide)⟩
    (mod_det 4)

  have h3 := three
    ⟨D%3,Nat.mod_lt _ (by decide)⟩
    ⟨t%3,Nat.mod_lt _ (by decide)⟩
    ⟨x%3,Nat.mod_lt _ (by decide)⟩
    (mod_det 3)

  change (t%4)%2=1 ∨ (D%4)%2=1 at h4
  exact ⟨by omega,h3⟩

-- Unconditional family divisibility.
-- No Kural containment assumption.

theorem square_family_psi24_60
    (m D u t : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6)
    (hD : 0 < D)
    (hu : 0 < u)
    (ht : 0 < t)
    (det : D*t=(m^2)*(m^2)*u*u+1) :
    ∃ k : ℤ,
      psiMatrix24 (m^2) D u t = 24*(k:ℚ) := by

  let q := m^2

  have qp : 0 < q := by
    dsimp [q]
    positivity

  obtain ⟨H,hH⟩ := level24_60 m hc

  obtain ⟨par,t3,D3⟩ :=
    diagonal_residues_60 D t (q*u)
      (by
        rw [det]
        dsimp [q]
        ring)

  rcases par with t2 | D2

  · exact psi24_at_odd_diagonal_60
      m q D u t H rfl qp hu ht t2 t3 hH det

  · have inv :
        dedekindNat D (q*q*u) =
        dedekindNat t (q*q*u) := by
      apply dedekindNat_inversion _ _ _ (by positivity)
      rw [show D*t=q*q*u*u+1 from det,Nat.add_mod]
      simp

    have swap :
        psiMatrix24 q t u D =
        psiMatrix24 q D u t := by
      unfold psiMatrix24 phiPositive
      rw [inv,add_comm (t:ℚ) (D:ℚ)]

    obtain ⟨j,hj⟩ :=
      psi24_at_odd_diagonal_60
        m q t u D H rfl qp hu hD D2 D3 hH
        (by simpa only [mul_comm t D] using det)

    exact ⟨j,swap.symm.trans hj⟩

end FinalProof.Consolidation60
