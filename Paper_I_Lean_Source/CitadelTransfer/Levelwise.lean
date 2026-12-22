import CitadelTransfer.Containment
import Dedekind.KuralRealization
import Dedekind.PaperI_Lemma51Arithmetic

set_option maxHeartbeats 4000000
open Finset
namespace FinalProof.KuralLevelwise
open Consolidation Consolidation59 Citadel NumeratorTransfer

/-- Girstmair's local conditions, expressed by equality in the finite rings.
The mod-4 condition is k = q-1, equivalent to the two odd nonsquare branches.
The additional mod-8 condition is required only for odd squares. -/
def LocalConditions (q : ℕ) (k : ℤ) : Prop :=
  (q % 3 ≠ 0 → (k : ZMod 3) = 0) ∧
  (q % 2 = 1 → (k : ZMod 4) = (q : ZMod 4)-1) ∧
  (q % 2 = 1 → (∃ m : ℕ, q=m^2) → (k : ZMod 8)=0)

-- This is the exact finite-sum identity used in the already certified
-- phase_identity. Its private supporting declaration is not exported.
private theorem J_formula (d t : ℕ) (hd : 0 < d) (hc : t.Coprime d) :
    (d:ℚ)^2*(12*dedekindNat t d) =
      12*(J52_R1 d t:ℚ)-3*(d:ℚ)^2*((d:ℚ)-1) := by
  have hJ : (J52_R1 d t : ℚ) =
      t * (((d:ℚ)-1)*d*(2*d-1)/6) - d * DedekindSum.P t d := by
    unfold J52_R1 DedekindSum.P
    push_cast
    simp only [DedekindSum.rho_cast]
    rw [← DedekindSum.sum_sq d,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl; intro r _; ring
  have D : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [dedekindNat_external,DedekindSum.ded_formula hc hd,hJ]
  linear_combination (norm := (field_simp [D]; ring)) (-6*(d:ℚ))*(DedekindSum.eqn1 hc)

private theorem odd_sq8 (n : ℕ) (h : n%2=1) : (n:ZMod 8)^2=1 := by
  have tab : ∀ x : Fin 8, x.val%2=1 → (x.val:ZMod 8)^2=1 := by decide
  simpa only [ZMod.natCast_mod] using tab ⟨n%8,Nat.mod_lt _ (by decide)⟩ (by change (n%8)%2=1; omega)

private theorem unit_sq3 (n : ℕ) (h : n%3≠0) : (n:ZMod 3)^2=1 := by
  have tab : ∀ x : Fin 3, x.val%3≠0 → (x.val:ZMod 3)^2=1 := by decide
  simpa only [ZMod.natCast_mod] using tab ⟨n%3,Nat.mod_lt _ (by decide)⟩ (by change (n%3)%3≠0; omega)

private theorem odd_sq4 (n : ℕ) (h : n%2=1) : (n:ZMod 4)^2=1 := by
  have tab : ∀ x : Fin 4, x.val%2=1 → (x.val:ZMod 4)^2=1 := by decide
  simpa only [ZMod.natCast_mod] using tab ⟨n%4,Nat.mod_lt _ (by decide)⟩ (by change (n%4)%2=1; omega)

/-- The baseline delta-coordinate satisfies the same necessary local conditions.
This proof uses reciprocity and square_parity, not an assumed external theorem. -/
private theorem delta_local_nat (q u : ℕ) (hq : 2≤q) (hu : 0<u)
    (hc : u.Coprime q) (hou : q%2=1 → u%2=1) (z : ℤ)
    (dz : delta q (u:ℤ)=(z:ℚ)) : LocalConditions q z := by
  have qpos : 0<q := by omega
  have q0 : (q:ℚ)≠0 := by positivity
  have u0 : (u:ℚ)≠0 := by positivity
  have dzR := dz
  unfold delta at dzR
  rw [dedekindZ_nat_agrees] at dzR
  push_cast at dzR
  have Jq := J_formula q u qpos hc
  have main : (q:ℤ)*z = (q:ℤ)*((q:ℤ)^2-1)*u + 12*(J52_R1 q u:ℤ)-3*(q:ℤ)^2*((q:ℤ)-1) := by
    exact_mod_cast (show (q:ℚ)*z = (q:ℚ)*((q:ℚ)^2-1)*u + 12*(J52_R1 q u:ℚ)-3*(q:ℚ)^2*((q:ℚ)-1) by
      linear_combination -(q:ℚ)*dzR+Jq)
  refine ⟨?_,?_,?_⟩
  · intro h3
    have E := congrArg (fun x : ℤ => (x:ZMod 3)) main
    push_cast at E
    have h := unit_sq3 q h3
    rw [h] at E
    norm_num at E
    simp only [show (12 : ZMod 3) = 0 by decide,
      show (3 : ZMod 3) = 0 by decide, zero_mul, sub_zero] at E
    calc (z:ZMod 3) = (q:ZMod 3)^2*z := by rw [h,one_mul]
      _ = (q:ZMod 3)*((q:ZMod 3)*z) := by ring
      _ = 0 := by rw [E]; ring
  · intro ho
    have E := congrArg (fun x : ℤ => (x:ZMod 4)) main
    push_cast at E
    have h := odd_sq4 q ho
    rw [h] at E
    norm_num at E
    have hodd : (q:ZMod 4)=1 ∨ (q:ZMod 4)=3 := by
      have tab : ∀ x : Fin 4, x.val%2=1 → (x.val:ZMod 4)=1 ∨ (x.val:ZMod 4)=3 := by decide
      simpa only [ZMod.natCast_mod] using tab ⟨q%4,Nat.mod_lt _ (by decide)⟩ (by change (q%4)%2=1; omega)
    rcases hodd with h1|h3
    · rw [h1] at E ⊢; norm_num at E ⊢
      simp only [show (12 : ZMod 4) = 0 by decide, zero_mul] at E
      exact E
    · rw [h3] at E ⊢
      calc (z:ZMod 4) = 3*(3*(z:ZMod 4)) := by
             rw [← mul_assoc, show (3 : ZMod 4)*3 = 1 by decide, one_mul]
        _ = 3-1 := by
             rw [E, show (12 : ZMod 4) = 0 by decide, zero_mul] ; decide
  · intro ho hs
    obtain ⟨m,hm⟩ := hs
    have mo : m%2=1 := by
      have H : q%2=m^2%2 := congrArg (fun n : ℕ => n%2) hm
      rw [pow_two,Nat.mul_mod] at H
      have cases : m%2=0 ∨ m%2=1 := by omega
      rcases cases with h0|h1
      · simp [h0,ho] at H
      · exact h1
    have Q8 : (q:ZMod 8)=1 := by rw [hm,Nat.cast_pow,odd_sq8 m mo]
    have U8 := odd_sq8 u (hou ho)
    have cm : m.Coprime u := Nat.Coprime.of_dvd_left (by rw [hm]; exact dvd_pow_self m (by decide : 2≠0)) hc.symm
    have par := Lemma51Arithmetic.square_parity u 1 m (hou ho) (by simpa using cm)
    rw [one_mul,←hm] at par
    have even : (2:ℤ) ∣ ((J52_R1 u q:ℤ)-(J52_R1 u 1:ℤ)) := by omega
    obtain ⟨l,hl⟩ := even
    have J8 : (12:ZMod 8)*(J52_R1 u q:ZMod 8)=12*(J52_R1 u 1:ZMod 8) := by
      have H := congrArg (fun x : ℤ => (x:ZMod 8)) hl
      push_cast at H
      linear_combination (norm := (ring_nf; simp only [
        show (24 : ZMod 8) = 0 by decide, mul_zero])) 12*H
    have J1 : (12:ℤ)*(J52_R1 u 1:ℤ) = 2*((u:ℤ)-1)*u*(2*(u:ℤ)-1) := by
      have H : (J52_R1 u 1:ℚ) = ((u:ℚ)-1)*u*(2*(u:ℚ)-1)/6 := by
        rw [J52_one_R1]; push_cast; simpa [pow_two] using DedekindSum.sum_sq u
      exact_mod_cast (show (12:ℚ)*(J52_R1 u 1:ℚ)=2*((u:ℚ)-1)*u*(2*(u:ℚ)-1) by linear_combination 12*H)
    have R := paperI_theorem_1_2.1 u q hu qpos hc
    rw [dedekindZ_nat_agrees,dedekindZ_nat_agrees] at R
    have Ju := J_formula u q hu hc.symm
    have H : (u:ℤ)^2*z = ((q:ℤ)^2-1)*(u:ℤ)^3+(u:ℤ)^3+u*(q:ℤ)^2+u-3*(q:ℤ)*(u:ℤ)^2-12*(q:ℤ)*(J52_R1 u q:ℤ)+3*(q:ℤ)*(u:ℤ)^2*((u:ℤ)-1) := by
      exact_mod_cast (show (u:ℚ)^2*z = ((q:ℚ)^2-1)*(u:ℚ)^3+(u:ℚ)^3+u*(q:ℚ)^2+u-3*(q:ℚ)*(u:ℚ)^2-12*(q:ℚ)*(J52_R1 u q:ℚ)+3*(q:ℚ)*(u:ℚ)^2*((u:ℚ)-1) by
        linear_combination (norm := (field_simp [q0,u0]; ring)) -(u:ℚ)^2*dzR+(q:ℚ)*(u:ℚ)^2*R-(q:ℚ)*Ju)
    have E := congrArg (fun x : ℤ => (x:ZMod 8)) H
    have F := congrArg (fun x : ℤ => (x:ZMod 8)) J1
    push_cast at E F
    rw [Q8] at E
    simp only [one_pow,sub_self,zero_mul,zero_add,mul_one] at E
    -- Preserve the exact polynomial cancellation rather than a residue search.
    have EE : (u:ZMod 8)^2*z = 0 := by
      linear_combination E-J8-F
    rwa [U8,one_mul] at EE

/-- Signed coordinate, including all negative representatives. -/
theorem delta_local (q : ℕ) (hq : 2≤q) (u z : ℤ)
    (cu : IsCoprime u (q:ℤ)) (dz : delta q u=(z:ℚ)) : LocalConditions q z := by
  let r := u % (q:ℤ)
  let j : ℤ := if r%2=0 then 1 else 0
  let n : ℤ := -(u/(q:ℤ))+j
  let v := u+(q:ℤ)*n
  have vr : v=r+(q:ℤ)*j := by
    dsimp [v,n,r]
    linear_combination -(Int.emod_add_mul_ediv u (q:ℤ))
  have qp : (0:ℤ)<q := by exact_mod_cast (show 0<q by omega)
  have rp : 0≤r := Int.emod_nonneg _ (by omega)
  have vp : 0<v := by
    rw [vr]
    dsimp [j]
    split <;> simp only [mul_one,mul_zero,add_zero] <;> omega
  let U := v.toNat
  have hU : (U:ℤ)=v := Int.toNat_of_nonneg vp.le
  have Up : 0<U := by omega
  have CU : U.Coprime q := Nat.isCoprime_iff_coprime.mp (by rw [hU]; exact cu.add_mul_left_left n)
  have OU : q%2=1 → U%2=1 := by
    intro h
    have H : (U:ℤ)=r+(q:ℤ)*j := hU.trans vr
    dsimp [j] at H
    split at H <;> simp only [mul_one,mul_zero,add_zero] at H <;> omega
  let Z : ℤ := z+((q:ℤ)^2-1)*q*n
  have dz' : delta q (U:ℤ)=(Z:ℚ) := by
    rw [hU,show v=u+(q:ℤ)*n from rfl,delta_shift q (by omega),dz]
    dsimp [Z]; push_cast; ring
  obtain ⟨A,B,C⟩ := delta_local_nat q U hq Up CU OU Z dz'
  refine ⟨?_,?_,?_⟩
  · intro h
    specialize A h
    dsimp [Z] at A; push_cast at A
    rw [unit_sq3 q h] at A; simpa using A
  · intro h
    specialize B h
    dsimp [Z] at B; push_cast at B
    rw [odd_sq4 q h] at B; simpa using B
  · intro h hs
    specialize C h hs
    dsimp [Z] at C; push_cast at C
    rw [odd_sq8 q h] at C; simpa using C

-- Exact small-modulus bridge: these finite tables only prove integer
-- residue identities, not finite coverage of Dedekind sums.
private theorem gamma_from_difference (q : ℕ) (hq : 2≤q) (r : ℤ)
    (h3 : q%3≠0 → (r:ZMod 3)=0)
    (h4 : q%2=1 → (r:ZMod 4)=0)
    (h8 : q%2=1 → (∃ m:ℕ,q=m^2) → (r:ZMod 8)=0) :
    (r:ZMod (q*q-1))∈Gamma q := by
  classical
  let Q := q*q-1
  have hqq : 1≤q*q := by have := Nat.mul_le_mul hq hq; omega
  have QZ : (Q:ℤ)=(q:ℤ)^2-1 := by dsimp [Q]; rw [Nat.cast_sub hqq]; push_cast; ring
  by_cases hs : ∃ m:ℕ,q=m^2
  · rw [Gamma,ite_eq_left hs]
    let i : Fin 24 := ⟨q%24,Nat.mod_lt _ (by decide)⟩
    let j : Fin 24 := ⟨(r%24).toNat,by omega⟩
    have jZ : (j.val:ℤ)=r%24 := Int.toNat_of_nonneg (by omega)
    have t3 : i.val%3≠0 → j.val%3=0 := by
      intro h; have H := (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp (h3 (by dsimp [i] at h; omega)); omega
    have t8 : i.val%2=1 → j.val%8=0 := by
      intro h; have H := (ZMod.intCast_zmod_eq_zero_iff_dvd r 8).mp (h8 (by dsimp [i] at h; omega) hs); omega
    have tab : ∀ a b : Fin 24, (a.val%3≠0 → b.val%3=0) → (a.val%2=1 → b.val%8=0) → ∃ v : Fin 24, (b.val:ZMod 24)=((a.val:ZMod 24)^2-1)*(v.val:ZMod 24) := by decide
    obtain ⟨v,hv⟩ := tab i j t3 t8
    have hi : (i.val:ZMod 24)=(q:ZMod 24) := ZMod.natCast_mod q 24
    have hj : (j.val:ZMod 24)=(r:ZMod 24) := by
      have H := congrArg (fun x:ℤ => (x:ZMod 24)) jZ
      simp only [Int.cast_natCast] at H
      exact H.trans (ZMod.intCast_mod r 24)
    rw [hi,hj] at hv
    have e : ((r-(Q:ℤ)*v.val:ℤ):ZMod 24)=0 := by
      have QC := congrArg (fun x : ℤ => (x:ZMod 24)) QZ
      push_cast at QC ⊢
      rw [QC,hv]; ring
    obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp e
    refine ⟨w,?_⟩
    change ((24*w:ℤ):ZMod Q)=(r:ZMod Q)
    have R : r=24*w+(Q:ℤ)*v.val := by linear_combination hw
    rw [R]; push_cast; rw [ZMod.natCast_self]; ring
  · rw [Gamma,ite_eq_right hs]
    let i : Fin 12 := ⟨q%12,Nat.mod_lt _ (by decide)⟩
    let j : Fin 12 := ⟨(r%12).toNat,by omega⟩
    have jZ : (j.val:ℤ)=r%12 := Int.toNat_of_nonneg (by omega)
    have t3 : i.val%3≠0 → j.val%3=0 := by
      intro h; have H := (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp (h3 (by dsimp [i] at h; omega)); omega
    have t4 : i.val%2=1 → j.val%4=0 := by
      intro h; have H := (ZMod.intCast_zmod_eq_zero_iff_dvd r 4).mp (h4 (by dsimp [i] at h; omega)); omega
    have tab : ∀ a b : Fin 12, (a.val%3≠0 → b.val%3=0) → (a.val%2=1 → b.val%4=0) → ∃ v : Fin 12, (b.val:ZMod 12)=((a.val:ZMod 12)^2-1)*(v.val:ZMod 12) := by decide
    obtain ⟨v,hv⟩ := tab i j t3 t4
    have hi : (i.val:ZMod 12)=(q:ZMod 12) := ZMod.natCast_mod q 12
    have hj : (j.val:ZMod 12)=(r:ZMod 12) := by
      have H := congrArg (fun x:ℤ => (x:ZMod 12)) jZ
      simp only [Int.cast_natCast] at H
      exact H.trans (ZMod.intCast_mod r 12)
    rw [hi,hj] at hv
    have e : ((r-(Q:ℤ)*v.val:ℤ):ZMod 12)=0 := by
      have QC := congrArg (fun x : ℤ => (x:ZMod 12)) QZ
      push_cast at QC ⊢
      rw [QC,hv]; ring
    obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp e
    refine ⟨w,?_⟩
    change ((12*w:ℤ):ZMod Q)=(r:ZMod Q)
    have R : r=12*w+(Q:ℤ)*v.val := by linear_combination hw
    rw [R]; push_cast; rw [ZMod.natCast_self]; ring

/-- Exact sufficiency direction of Kural's levelwise transfer theorem.
No assumption of Girstmair's necessary congruences is used. -/
theorem paperI_numerator_sufficiency (q : ℕ) (hq : 2≤q)
    (eq : Lambda59 q=Gamma q) (k : ℤ) (ck : IsCoprime k (q:ℤ))
    (hk : LocalConditions q k) : Represents q k := by
  obtain ⟨u,iu⟩ := (paperI_theorem_1_2.2.2.1 q (by omega) k).1 ck
  have inv : u*k ≡ 1 [ZMOD (q:ℤ)] := by simpa [mul_comm] using iu
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp inv
  have cu : IsCoprime u (q:ℤ) := ⟨k,v,by linear_combination -hv⟩
  obtain ⟨z,dz,_⟩ := delta_inverse q (by omega) u k inv
  obtain ⟨A,B,C⟩ := delta_local q hq u z cu dz
  have g : ((k-z:ℤ):ZMod (q*q-1))∈Gamma q := by
    apply gamma_from_difference q hq
    · intro h; push_cast; rw [hk.1 h,A h]; ring
    · intro h; push_cast; rw [hk.2.1 h,B h]; ring
    · intro h hs; push_cast; rw [hk.2.2 h hs,C h hs]; ring
  rw [←eq] at g
  exact numerator_of_label_residue q hq k u z inv dz g

end FinalProof.KuralLevelwise

namespace FinalProof.KuralLevelwise
open Consolidation Consolidation59 Citadel NumeratorTransfer

/-- Reverse coordinate decomposition for a genuine reduced rational value.
Uses the certified numerator congruence to recover the divisor parameter. -/
private theorem actual_coordinates (q : ℕ) (hq : 2≤q) (k : ℤ)
    (ck : IsCoprime k (q:ℤ)) (rep : Represents q k) :
    ∃ u z : ℤ, IsCoprime u (q:ℤ) ∧ delta q u=(z:ℚ) ∧
      ((k-z:ℤ):ZMod (q*q-1))∈Lambda59 q := by
  obtain ⟨a,b,hb,cab,eq⟩ := rep
  obtain ⟨v,iv⟩ := (paperI_theorem_1_2.2.2.1 b hb a).1 cab
  obtain ⟨h,hh⟩ := residue_numerator b hb a v iv
  have q0 : (q:ℚ)≠0 := by positivity
  have e : (b:ℤ)*k=(q:ℤ)*(a+v+(b:ℤ)*h) := by
    exact_mod_cast (show (b:ℚ)*k=(q:ℚ)*(a+v+(b:ℚ)*h) by
      unfold S at eq
      rw [eq] at hh
      push_cast at hh
      linear_combination (norm := (field_simp [q0]; ring)) (q:ℚ)*hh)
  obtain ⟨w,hw⟩ := ck.symm.dvd_mul_right_iff.mp (show (q:ℤ)∣(b:ℤ)*k from ⟨_,e⟩)
  have wp : 0<w := pos_of_mul_pos_right (by rw [←hw]; exact_mod_cast hb) (by omega)
  have qnz : (q:ℤ)≠0 := by omega
  have E : w*k=a+v+(b:ℤ)*h := by
    apply mul_left_cancel₀ qnz
    rw [hw] at e
    rw [hw]
    linear_combination e
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp iv
  let T : ℤ := a*k+(q:ℤ)*(j-a*h)
  have ET : a^2+1=w*T := by
    dsimp [T]
    linear_combination -a*E + hj + (j-a*h)*hw
  have Tp : 0<T := pos_of_mul_pos_right (by rw [←ET]; positivity) wp.le
  let t := T.toNat
  have tZ : (t:ℤ)=T := Int.toNat_of_nonneg Tp.le
  have ht : 0<t := by omega
  have div : (t:ℤ)∣a^2+1 := ⟨w,by rw [tZ,ET]; ring⟩
  have cabCopy := cab
  obtain ⟨i,l,hil⟩ := cabCopy
  have caq : IsCoprime a (q:ℤ) := ⟨i,l*w,by rw [hw] at hil; linear_combination hil⟩
  have cat : IsCoprime a (t:ℤ) := ⟨-a,w,by rw [tZ]; linear_combination -ET⟩
  have ctq : IsCoprime (t:ℤ) (q:ℤ) := by
    rw [tZ]; dsimp [T]
    exact (caq.mul_left ck).add_mul_left_left _
  have cp : IsCoprime (a*(q:ℤ)) (t:ℤ) := cat.mul_left ctq.symm
  obtain ⟨s,si⟩ := (paperI_theorem_1_2.2.2.1 q (by omega) t).1 ctq
  obtain ⟨p,hp⟩ := Int.modEq_iff_dvd.mp si
  have cs : IsCoprime s (q:ℤ) := ⟨t,p,by linear_combination -hp⟩
  let u : ℤ := a*s
  have cu : IsCoprime u (q:ℤ) := caq.mul_left cs
  obtain ⟨u',iu⟩ := (paperI_theorem_1_2.2.2.1 q (by omega) u).1 cu
  obtain ⟨z,dz,_⟩ := delta_inverse q (by omega) u u' iu
  have det : (b:ℤ)*(t:ℤ)=(q:ℤ)*(a^2+1) := by rw [hw,tZ,ET]; ring
  have eval := girstmair_evaluation q t b a s hq ht hb cab cp det si
  have val : (q:ℚ)*S a b=(k:ℚ) := by rw [eq]; field_simp [q0]
  rw [val] at eval
  have dzR := dz
  unfold delta at dzR
  dsimp [u] at dzR
  refine ⟨u,z,cu,dz, k-z,rfl,a,t,ht,div,?_,a*s,?_⟩
  · apply Nat.coprime_iff_gcd_eq_one.mpr
    simpa [Int.gcd,Int.natAbs_mul] using Int.isCoprime_iff_gcd_eq_one.mp cp
  · unfold label59
    unfold S at eval
    push_cast at dzR ⊢
    linear_combination -eval-dzR

/-- Every member of the predicted subgroup is zero in the local factors. -/
private theorem gamma_difference (q : ℕ) (hq : 2≤q) (r : ℤ)
    (mem : (r:ZMod (q*q-1))∈Gamma q) :
    (q%3≠0 → (r:ZMod 3)=0) ∧ (q%2=1 → (r:ZMod 4)=0) ∧
      (q%2=1 → (∃ m:ℕ,q=m^2) → (r:ZMod 8)=0) := by
  classical
  let Q := q*q-1
  have hqq : 1≤q*q := by have := Nat.mul_le_mul hq hq; omega
  have QZ : (Q:ℤ)=(q:ℤ)^2-1 := by dsimp [Q]; rw [Nat.cast_sub hqq]; push_cast; ring
  by_cases hs : ∃ m:ℕ,q=m^2
  · rw [Gamma,ite_eq_left hs] at mem
    obtain ⟨n,hn⟩ := mem
    obtain ⟨v,hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hn
    have H : r=24*n+((q:ℤ)^2-1)*v := by change r-24*n=(Q:ℤ)*v at hv; rw [QZ] at hv; linear_combination hv
    refine ⟨?_,?_,?_⟩
    · intro h; rw [H]; push_cast
      rw [unit_sq3 q h, show (24 : ZMod 3) = 0 by decide]; ring
    · intro h; rw [H]; push_cast
      rw [odd_sq4 q h, show (24 : ZMod 4) = 0 by decide]; ring
    · intro h _; rw [H]; push_cast
      rw [odd_sq8 q h, show (24 : ZMod 8) = 0 by decide]; ring
  · rw [Gamma,ite_eq_right hs] at mem
    obtain ⟨n,hn⟩ := mem
    obtain ⟨v,hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hn
    have H : r=12*n+((q:ℤ)^2-1)*v := by change r-12*n=(Q:ℤ)*v at hv; rw [QZ] at hv; linear_combination hv
    refine ⟨?_,?_,fun _ h => False.elim (hs h)⟩
    · intro h; rw [H]; push_cast
      rw [unit_sq3 q h, show (12 : ZMod 3) = 0 by decide]; ring
    · intro h; rw [H]; push_cast
      rw [odd_sq4 q h, show (12 : ZMod 4) = 0 by decide]; ring

/-- Necessity for reduced fractions using the independently verified label containment. -/
theorem paperI_numerator_necessity (q : ℕ) (hq : 2≤q) (k : ℤ)
    (ck : IsCoprime k (q:ℤ)) (rep : Represents q k) : LocalConditions q k := by
  obtain ⟨u,z,cu,dz,mem⟩ := actual_coordinates q hq k ck rep
  have contained := labels_subset q hq mem
  obtain ⟨A,B,C⟩ := delta_local q hq u z cu dz
  obtain ⟨D,E,F⟩ := gamma_difference q hq (k-z) contained
  refine ⟨?_,?_,?_⟩
  · intro h; specialize D h; push_cast at D; linear_combination D + A h
  · intro h; specialize E h; push_cast at E; linear_combination E + B h
  · intro h hs; specialize F h hs; push_cast at F; linear_combination F + C h hs

/-- Paper I V2, Theorem 1.3, exact levelwise containment and transfer. -/
theorem paperI_theorem_1_3 (q : ℕ) (hq : 2≤q) :
    Lambda59 q ⊆ Gamma q ∧ (Lambda59 q = Gamma q →
      ∀ k : ℤ, IsCoprime k (q:ℤ) → (Represents q k ↔ LocalConditions q k)) := by
  refine ⟨labels_subset q hq, ?_⟩
  intro e k ck
  exact ⟨paperI_numerator_necessity q hq k ck, paperI_numerator_sufficiency q hq e k ck⟩

end FinalProof.KuralLevelwise
