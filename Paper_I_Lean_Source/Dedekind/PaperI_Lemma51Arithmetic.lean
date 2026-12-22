import Dedekind.EtaFiniteArithmetic52_R5
import Dedekind.RademacherIntegrality35

set_option maxHeartbeats 2000000

namespace FinalProof.Lemma51Arithmetic
open Finset

private lemma J_mod (d t : ℕ) [NeZero d] : (J52_R1 d t : ZMod 2) =
    ∑ x : ZMod d, (x.val : ZMod 2) * (((t:ZMod d)*x).val : ZMod 2) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  unfold J52_R1; push_cast
  simp only [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  change _ = ∑ x : Fin (e+1), (x.val : ZMod 2) * ((t*x.val % (e+1) : ℕ) : ZMod 2)
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ZMod 2)*((t*i%(e+1):ℕ):ZMod 2)) _).symm

/-- Multiplication by a square preserves the parity of the genuine finite sum. -/
theorem square_parity (d u v : ℕ) (hd : d%2=1) (huv : (u*v).Coprime d) :
    J52_R1 d (u*v^2) % 2 = J52_R1 d u % 2 := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp huv
  let p (x : ZMod d) : ZMod 2 := x.val
  let U := ZMod.unitOfCoprime u hu
  let V := ZMod.unitOfCoprime v hv
  have bar (x : ZMod d) (hx : x ≠ 0) : p (-x) = 1+p x := by
    let _ : NeZero x := ⟨hx⟩
    have h := opposite_residue_parity_R5 d x.val hd (ZMod.val_lt x).le
    have bound : x.val % 2 ≤ 1 := by omega
    unfold p
    rw [ZMod.val_neg_of_ne_zero, ← ZMod.natCast_mod (d-x.val) 2, h,
      Nat.cast_sub bound, Nat.cast_one, ZMod.natCast_mod, CharTwo.sub_eq_add]
  -- B takes the same value at x and -x. Its sum vanishes in characteristic two.
  let B (x : ZMod d) := (p (V*x)+p x)*(p (U*(V*(V*x)))+p (U*(V*x)))
  have flip (x : ZMod d) : B (-x)=B x := by
    by_cases hx : x=0
    · simp [hx]
    · have vx : (V:ZMod d)*x ≠ 0 := by simpa using hx
      have vvx : (V:ZMod d)*(V*x) ≠ 0 := by simpa using vx
      have ux : (U:ZMod d)*(V*x) ≠ 0 := by simpa using vx
      have uvx : (U:ZMod d)*(V*(V*x)) ≠ 0 := by simpa using vvx
      simp only [B, mul_neg, bar _ hx, bar _ vx, bar _ ux, bar _ uvx]
      have pair (s t : ZMod 2) : (1+s)+(1+t)=s+t := by
        calc _ = (1+1)+(s+t) := by ring
             _ = _ := by rw [CharTwo.add_self_eq_zero,zero_add]
      rw [pair,pair]
  have Bzero : ∑ x, B x = 0 := by
    apply Finset.sum_ninvolution (fun x : ZMod d => -x)
    · intro x; rw [flip]; exact CharTwo.add_self_eq_zero _
    · intro x h e
      by_cases hx : x=0
      · subst x; exact h (by simp [B,p])
      · have h1 := bar x hx; rw [e] at h1
        exact one_ne_zero (show (1:ZMod 2)=0 by linear_combination -h1)
    · simp
    · simp
  -- Reindex the two terms containing V*x in the first factor.
  let F (s : ZMod d) := ∑ x : ZMod d, p x * p (s*x)
  have perm (s : ZMod d) : (∑ x : ZMod d, p (V*x)*p (s*(V*x))) = F s :=
    Equiv.sum_comp V.mulLeft (fun x => p x*p (s*x))
  simp only [B, add_mul, mul_add, sum_add_distrib] at Bzero
  have A := perm ((U:ZMod d)*V)
  simp only [mul_assoc] at A
  rw [A, perm (U:ZMod d)] at Bzero
  have mixed : (∑ x : ZMod d, p x*p (U*(V*x))) = F ((U:ZMod d)*V) := by simp [F,mul_assoc]
  rw [mixed] at Bzero
  have eq : (J52_R1 d (u*v^2):ZMod 2) = (J52_R1 d u:ZMod 2) := by
    rw [J_mod,J_mod]; push_cast
    change (∑ x : ZMod d, p x * p (((U:ZMod d)*(V:ZMod d)^2)*x)) = F U
    simp only [pow_two,mul_assoc]
    linear_combination Bzero - CharTwo.add_self_eq_zero (F ((U:ZMod d)*V)) - CharTwo.add_self_eq_zero (F U)
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eq

private lemma sum_J (t d : ℕ) : (J52_R1 d t : ℚ) =
    t * (((d:ℚ)-1)*d*(2*d-1)/6) - d * DedekindSum.P t d := by
  unfold J52_R1 DedekindSum.P
  push_cast
  simp only [DedekindSum.rho_cast]
  rw [← DedekindSum.sum_sq d,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl; intro r _; ring

private lemma square_ded (t d : ℕ) (hu : t.Coprime d) (hd : 0 < d) :
    (d:ℚ)^2 * (dedekindNat t d + (d-1)/4) = J52_R1 d t := by
  have D : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [dedekindNat_external,DedekindSum.ded_formula hu hd,sum_J]
  linear_combination (norm := (field_simp [D]; ring)) (-(d:ℚ)/2)*(DedekindSum.eqn1 hu)

private lemma reciprocal_phase (a b c d : ℕ) (hc : 0 < c) (hd : 0 < d) (H : a*d=b*c+1) :
    phiPositive a b c d-3 = ((b:ℚ)-c)/d + 12*dedekindNat c d := by
  have hrec := classicalReciprocity_universal d c (determinant_coprime_dc_14 a b c d H) hd hc
  unfold classicalReciprocity at hrec
  have det : (a:ℚ)*d=b*c+1 := by exact_mod_cast H
  have C : (c:ℚ)≠0 := by exact_mod_cast hc.ne'
  have D : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  unfold phiPositive
  linear_combination (norm := (field_simp [C,D]; ring)) (1/((c:ℚ)*d))*det - 12*hrec

/-- Exact rational identity for the two determinant-one matrices in Test 51. -/
theorem phase_identity (N a b c d : ℕ) (hN : 0 < N) (hc : 0 < c)
    (det : a*d=N*b*c+1) :
    (d:ℚ)^2*(phiPositive a (N*b) c d - phiPositive a b (N*c) d) =
      d*((N:ℚ)-1)*(b+c)+12*((J52_R1 d c:ℚ)-(J52_R1 d (N*c):ℚ)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at det)
  have detG : a*d=b*(N*c)+1 := by simpa [mul_assoc,mul_left_comm,mul_comm] using det
  have nc := Nat.mul_pos hN hc
  have unit := (determinant_coprime_dc_14 a b (N*c) d detG).symm
  have cu : c.Coprime d := (Nat.coprime_mul_iff_left.mp unit).2
  have p := reciprocal_phase a (N*b) c d hc hd det
  have q := reciprocal_phase a b (N*c) d nc hd detG
  push_cast at p q
  have d0 : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  linear_combination (norm := (field_simp [d0]; ring)) (d:ℚ)^2*p-(d:ℚ)^2*q
    + 12*(square_ded c d cu hd) - 12*(square_ded (N*c) d unit hd)

/-- The normalized mod-24 conclusion, with divisibility interpreted in the integers. -/
theorem phase_mod24 (m a b c d : ℕ) (hm : 1 < m) (hm6 : m.Coprime 6) (hc : 0 < c)
    (hd6 : d.Coprime 6) (det : a*d=m^4*b*c+1) :
    ∃ k : ℤ, phiPositive a (m^4*b) c d - phiPositive a b (m^4*c) d = 24*(k:ℚ) := by
  let N := m^4
  have Npos : 0 < N := pow_pos (by omega : 0 < m) _
  have detG : a*d=b*(N*c)+1 := by simpa [N,mul_assoc,mul_left_comm,mul_comm] using det
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at det)
  have unit := (determinant_coprime_dc_14 a b (N*c) d detG).symm
  obtain ⟨Nu,cu⟩ := Nat.coprime_mul_iff_left.mp unit
  have mu : m.Coprime d := Nat.Coprime.of_dvd_left (dvd_pow_self m (by decide : 4≠0)) Nu
  have residues (s : ℕ) (H : s.Coprime 6) : s%2=1 ∧ s%3≠0 := by
    have A := Nat.prime_two.coprime_iff_not_dvd.mp (H.coprime_dvd_right (by decide : 2 ∣ 6)).symm
    have B := Nat.prime_three.coprime_iff_not_dvd.mp (H.coprime_dvd_right (by decide : 3 ∣ 6)).symm
    omega
  obtain ⟨m2,m3⟩ := residues m hm6
  obtain ⟨d2,d3⟩ := residues d hd6
  have NN := eta_exponent_integer_33 m m2 m3
  have divN : (24:ℤ) ∣ ((N:ℤ)-1) := by
    refine ⟨2*(((m^4-1)/48:ℕ):ℤ),?_⟩
    have eq := congrArg (fun x:ℕ => (x:ℤ)) NN
    push_cast at eq; dsimp [N]; omega
  have par := square_parity d c (m^2) d2 (Nat.coprime_mul_iff_left.mpr ⟨cu,mu.pow_left 2⟩)
  rw [show c*(m^2)^2=N*c by dsimp [N]; ring] at par
  have even : (2:ℤ) ∣ ((J52_R1 d c:ℤ)-(J52_R1 d (N*c):ℤ)) := by omega
  obtain ⟨s,hs⟩ := even
  obtain ⟨t,ht⟩ := divN
  have main := phase_identity N a b c d Npos hc det
  change ∃ k:ℤ, phiPositive a (N*b) c d - phiPositive a b (N*c) d = 24*(k:ℚ)
  by_cases hb : b=0
  · subst b
    have ad : a*d=1 := by simpa using det
    have d1 : d=1 := Nat.dvd_one.mp ⟨a, by simpa [mul_comm] using ad.symm⟩
    subst d
    refine ⟨t*c+s,?_⟩
    have T := congrArg (fun i:ℤ => (i:ℚ)) ht
    have S := congrArg (fun i:ℤ => (i:ℚ)) hs
    push_cast at T S ⊢
    simp only [Nat.cast_one,one_pow,one_mul,Nat.cast_zero,zero_add] at main
    rw [main,T,S]; ring
  · obtain ⟨i,hi⟩ := phi_integral_positive_35 a (N*b) c d (Nat.mul_pos Npos (by omega)) hc hd det
    obtain ⟨j,hj⟩ := phi_integral_positive_35 a b (N*c) d (by omega) (Nat.mul_pos Npos hc) hd detG
    rw [hi,hj] at main ⊢
    have Z : (d:ℤ)^2*(i-j) = d*((N:ℤ)-1)*(b+c)+12*((J52_R1 d c:ℤ)-(J52_R1 d (N*c):ℤ)) := by exact_mod_cast main
    rw [hs,ht] at Z
    have div : (24:ℤ) ∣ (d:ℤ)^2*(i-j) := ⟨d*t*(b+c)+s,by rw [Z]; ring⟩
    have ud : (d:ZMod 24)^2=1 := by
      have tab : ∀ x : Fin 24, x.val%2=1 → x.val%3≠0 → (x.val:ZMod 24)^2=1 := by decide
      have dd := tab ⟨d%24,Nat.mod_lt _ (by decide)⟩ (by change (d%24)%2=1; omega) (by change (d%24)%3≠0; omega)
      simpa only [ZMod.natCast_mod] using dd
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mpr div
    push_cast at h; rw [ud,one_mul] at h
    have h' : ((i-j:ℤ):ZMod 24)=0 := by push_cast; exact h
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp h'
    exact ⟨k,by exact_mod_cast hk⟩

end FinalProof.Lemma51Arithmetic
#print axioms FinalProof.Lemma51Arithmetic.square_parity
#print axioms FinalProof.Lemma51Arithmetic.phase_identity
#print axioms FinalProof.Lemma51Arithmetic.phase_mod24
