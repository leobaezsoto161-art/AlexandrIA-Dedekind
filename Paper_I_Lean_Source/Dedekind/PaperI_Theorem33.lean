import Dedekind.PaperI_NonsquareLabels
import Citadel64FR2.PaperILemma32

namespace FinalProof.Citadel
open Consolidation Consolidation59

/-- Paper I V2, Theorem 3.3. Both equalities are in the actual Kural label ring. -/
theorem paperI_theorem_3_3 (q : ℕ) (hq : 1 < q) (ho : Odd q)
    (hns : ¬ ∃ m : ℕ, q = m^2) :
    Lambda59 q = Gamma q ∧ Gamma q = Gamma12 q := by
  classical
  have branch : Gamma q = Gamma12 q := by simp [Gamma,hns]
  refine ⟨?_,branch⟩
  rw [branch]
  apply Set.Subset.antisymm (odd_labels_subset q hq ho)
  let d := q.gcd 3
  let Q := q*q-1
  have hqq : 1 < q*q := by nlinarith [Nat.mul_le_mul hq hq]
  have hQpos : 0 < Q := by dsimp [Q]; omega
  have hQnat : q*q = Q+1 := by dsimp [Q]; omega
  have hQZ : (q:ℤ)*q = (Q:ℤ)+1 := by exact_mod_cast hQnat
  have hQR : (q:ℚ)^2-1 = (Q:ℚ) := by
    have h : (q:ℚ)*q = (Q:ℚ)+1 := by exact_mod_cast hQnat
    linear_combination h
  have h8 : q*q%8 = 1 := by
    have hh : q%2=1 := Nat.odd_iff.mp ho
    have cases8 : q%8=1 ∨ q%8=3 ∨ q%8=5 ∨ q%8=7 := by omega
    rw [Nat.mul_mod]
    rcases cases8 with H|H|H|H <;> simp [H]
  let t0 := q*q/8
  have eq8 : q*q=8*t0+1 := by dsimp [t0]; omega
  obtain ⟨r,k,hodd,hfac⟩ := odd_factor_59 t0 (by omega)
  let v := r+3
  let P := 2^r
  have hp : 2^v=8*P := by dsimp [v,P]; rw [pow_add]; norm_num; ring
  have seed : q*q = 2^v*k+1 := by rw [eq8,hfac,hp]; dsimp [P]; ring
  have Qfac : Q=2^v*k := by omega
  have QfacZ : (Q:ℤ)=(2:ℤ)^v*(k:ℤ) := by exact_mod_cast Qfac
  obtain ⟨detA,hA,ha⟩ :=
    paperI_lemma_3_1_59 q v k hq ho (by dsimp [v]; omega) hodd seed
  let A := familyMatrix q _ _ _ detA
  change A ∈ family q at hA
  change weight d A = (d:ℚ)*((2^(v-3):ℕ):ℚ) at ha
  rw [show v-3=r by dsimp [v]; omega] at ha
  obtain ⟨B,hB,b,hb,hbodd⟩ := Citadel64FR2.paperI_lemma_3_2 q hq ho hns
  obtain ⟨l,hl⟩ := hodd
  have hk : 1 ≤ k := by omega
  have hlZ : (k:ℤ)=2*(l:ℤ)+1 := by exact_mod_cast hl
  obtain ⟨j,hj⟩ := hbodd
  let C := A*B^k*A
  let w : ℤ := 2*(d:ℤ)*(P:ℤ)+(k:ℤ)*b
  have glue := paperI_lemma_2_2 q hq ho A B hA hB k hk
  have hC : C ∈ family q := glue.1
  have hw : weight d C = (w:ℚ) := by
    have h := glue.2.2.1
    change weight d C = 2*weight d A+(k:ℚ)*weight d B at h
    rw [h,ha,hb]
    dsimp [w,P]; push_cast; ring
  have cpq : IsCoprime (q:ℤ) (Q:ℤ) := ⟨q,-1,by linear_combination hQZ⟩
  obtain ⟨s,hs⟩ : d ∣ q := Nat.gcd_dvd_left q 3
  have hsZ : (q:ℤ)=(d:ℤ)*s := by exact_mod_cast hs
  have cpd : IsCoprime (d:ℤ) (k:ℤ) :=
    (cpq.of_isCoprime_of_dvd_left ⟨s,hsZ⟩).of_isCoprime_of_dvd_right
      ⟨(2:ℤ)^v, by rw [QfacZ,mul_comm]⟩
  have cp2k : IsCoprime (2:ℤ) (k:ℤ) := ⟨-(l:ℤ),1,by rw [hlZ]; ring⟩
  have cpPk : IsCoprime (P:ℤ) (k:ℤ) := by
    change IsCoprime ((2^r:ℕ):ℤ) (k:ℤ)
    push_cast
    exact (cp2k.symm.pow_right).symm
  have cpbase : IsCoprime (2*(d:ℤ)*(P:ℤ)) (k:ℤ) :=
    (cp2k.mul_left cpd).mul_left cpPk
  have cpwk : IsCoprime w (k:ℤ) := by
    obtain ⟨i,j,hij⟩ := cpbase
    exact ⟨i,j-i*b,by dsimp [w]; linear_combination hij⟩
  have hoddw : w = 2*((d:ℤ)*(P:ℤ)+(l:ℤ)*b+j)+1 := by
    dsimp [w]; rw [hlZ,hj]; ring
  have cpw2 : IsCoprime w (2:ℤ) :=
    ⟨1,-((d:ℤ)*(P:ℤ)+(l:ℤ)*b+j),by rw [hoddw]; ring⟩
  have cpw : IsCoprime w (Q:ℤ) := by
    rw [QfacZ]
    exact cpw2.pow_right.mul_right cpwk
  have cps : IsCoprime (s:ℤ) (Q:ℤ) :=
    cpq.of_isCoprime_of_dvd_left ⟨d,by rw [hsZ,mul_comm]⟩
  obtain ⟨i,j0,hij⟩ := cps.mul_left cpw
  have hd : (d:ℚ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right q (by decide : 0<3)).ne'
  have factor : 12*(q:ℚ)/d=12*(s:ℚ) := by
    have h : (q:ℚ)=d*s := by exact_mod_cast hs
    rw [h]; field_simp
  intro x hx
  obtain ⟨z,hz⟩ := hx
  let J : ℤ := i*z+(|i*z|+1)*(Q:ℤ)
  have hQ1 : (1:ℤ)≤Q := by exact_mod_cast hQpos
  have Jpos : 0 < J := by
    have h := mul_le_mul_of_nonneg_left hQ1 (show 0≤|i*z|+1 by positivity)
    dsimp [J]; nlinarith only [neg_abs_le (i*z),h]
  let n := J.toNat
  have hn : (n:ℤ)=J := Int.toNat_of_nonneg Jpos.le
  let L : ℤ := -j0*z+(|i*z|+1)*((s:ℤ)*w)
  have residue : (s:ℤ)*(n:ℤ)*w=z+(Q:ℤ)*L := by
    rw [hn]; dsimp [J,L]; linear_combination z*hij
  have resQ : (s:ℚ)*(n:ℚ)*(w:ℚ)=(z:ℚ)+(Q:ℚ)*(L:ℚ) := by
    exact_mod_cast residue
  let E := C^n
  have power := paperI_lemma_2_2 q hq ho C C hC hC n (by omega)
  have hE : E∈family q := power.2.1
  have hEw : weight d E=(n:ℚ)*(w:ℚ) := by rw [←hw]; exact power.2.2.2
  let u := (E 0 1).toNat
  let t := (E 1 1).toNat
  have ht : 0 < t := by dsimp [t]; have h := hE.1 1 1; omega
  obtain ⟨_,_,hlabel,hrep⟩ := paperI_lemma_2_1 q hq ho E hE
  change originalKuralLabel23 q u t=(12*(q:ℚ)/d)*weight d E at hlabel
  obtain ⟨hdiv,hcop,_,_⟩ := hrep
  change t ∣ (q*u)^2+1 at hdiv
  change ((q*u)*q).Coprime t at hcop
  have leq : label59 q ((q*u:ℕ):ℤ) t = originalKuralLabel23 q u t := by
    unfold label59 originalKuralLabel23
    have arg : ((q*u:ℕ):ℤ)*(q:ℤ)=((q*q*u:ℕ):ℤ) := by push_cast; ring
    rw [arg,dedekindZ_nat_agrees]; push_cast; ring
  refine ⟨12*z,hz,((q*u:ℕ):ℤ),t,ht,?_,?_,12*L,?_⟩
  · obtain ⟨v0,he⟩ := hdiv
    exact ⟨(v0:ℤ),by exact_mod_cast he⟩
  · simpa [Int.natAbs_mul] using hcop
  · rw [leq,hlabel,factor,hEw,hQR]
    push_cast
    linear_combination 12*resQ

end FinalProof.Citadel
