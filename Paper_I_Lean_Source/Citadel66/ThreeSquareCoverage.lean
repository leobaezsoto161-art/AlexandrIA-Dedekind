
import Dedekind.PaperI_Containment60

namespace FinalProof.Citadel66
open FinalProof Consolidation59 Consolidation60

set_option maxHeartbeats 4000000

/-- Explicit Kural progression at q=9h, using the cofactor g=q/3.
    Both the label and coprimality concern the actual definitions. -/
private theorem three_cofactor_progression (h n : ℕ) (hh : 0 < h) :
    let g := 3*h
    let q := 3*g
    let a := g*(1+3*n)
    label59 q (a:ℤ) (a^2+1) = (a:ℚ)*((g:ℚ)^2-1) ∧
      (a*q).Coprime (a^2+1) := by
  dsimp only
  let g : ℕ := 3*h
  let q : ℕ := 3*g
  let b : ℕ := 1+3*n
  let j : ℕ := 1+2*n
  let a : ℕ := g*b
  let t : ℕ := a^2+1
  let v : ℕ := 3*h*h*b-1
  let e : ℕ := 3*v+1
  let d : ℕ := b*v+j
  change label59 q (a:ℤ) t = (a:ℚ)*((g:ℚ)^2-1) ∧ (a*q).Coprime t
  have hb : 0<b := by dsimp [b]; positivity
  have hj : 0<j := by dsimp [j]; positivity
  have hprod : 3 ≤ 3*h*h*b := by
    have H : 0 < h*h*b := by positivity
    have H1 : 1 ≤ h*h*b := by omega
    calc
      3 = 3*1 := by norm_num
      _ ≤ 3*(h*h*b) := Nat.mul_le_mul_left 3 H1
      _ = 3*h*h*b := by ring
  have hv : 0<v := by dsimp [v]; omega
  have he : 0<e := by dsimp [e]; positivity
  have ht : 0<t := by dsimp [t]; positivity
  have hv1 : v+1=3*h*h*b := by dsimp [v]; omega
  have hA : 3*j=2*b+1 := by dsimp [j,b]; ring
  have hB : e*1=v*3+1 := by dsimp [e]; ring
  have he2 : e+2=g*g*b := by
    calc
      e+2=3*(v+1) := by dsimp [e]; ring
      _=g*g*b := by rw [hv1]; dsimp [g]; ring
  have htop : 3*e+2*3=a*q := by
    calc
      3*e+2*3=3*(e+2) := by ring
      _=a*q := by rw [he2]; dsimp [a,q]; ring
  have hbottom : b*e+j*3=t := by
    calc
      b*e+j*3=b*e+(2*b+1) := by rw [mul_comm j 3,hA]
      _=b*(e+2)+1 := by ring
      _=t := by rw [he2]; dsimp [t,a]; ring
  have hdrel : 3*d+b=t := by
    rw [← hbottom]
    dsimp [d,e]
    ring
  have hdet := positive_product_det_20 3 2 b j e v 3 1 hA hB
  rw [htop,hbottom] at hdet
  simp only [mul_one] at hdet
  change (a*q)*d=(3*v+2*1)*t+1 at hdet
  have hcop : (a*q).Coprime t := by
    apply coprime_of_det_24 d (a*q) t (3*v+2*1)
    calc
      d*(a*q)=(a*q)*d := by ring
      _=t*(3*v+2*1)+1 := by simpa only [mul_comm t (3*v+2*1)] using hdet
  have hinv : dedekindNat (a*q) t = dedekindNat d t := by
    apply dedekindNat_inversion _ _ _ ht
    rw [hdet,Nat.add_mod]
    simp
  have hphi := universal_positive_cocycle_21 3 2 b j e v 3 1
    (by decide) hb hj hA he hv (by decide) (by decide) hB
  unfold positiveCocycle20 at hphi
  rw [htop,hbottom] at hphi
  simp only [mul_one] at hphi
  change phiPositive (a*q) (3*v+2*1) t d =
    phiPositive 3 2 b j + phiPositive e v 3 1-3 at hphi
  have hbase : phiPositive 3 2 1 1=4 := by
    norm_num [phiPositive,dedekindNat,sawNat,Finset.sum_range_succ]
  have hphiA : phiPositive 3 2 b j=4-(n:ℚ) := by
    have H := phi_left_lower_shear_19 3 2 1 1 n
      (by decide) (by decide) (by decide) (by decide)
    rw [hbase] at H
    simpa [b,j,mul_comm] using H
  have hsmall : 12*dedekindNat 1 3=(2:ℚ)/3 := by
    norm_num [dedekindNat,sawNat,Finset.sum_range_succ]
  have hphiB : phiPositive e v 3 1=(v:ℚ) := by
    unfold phiPositive
    rw [hsmall]
    dsimp [e]
    push_cast
    ring
  have ht0 : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  have hD : (3:ℚ)*(d:ℚ)+(b:ℚ)=(t:ℚ) := by exact_mod_cast hdrel
  have haQ : (a:ℚ)=(g:ℚ)*b := by simp [a]
  have hqQ : (q:ℚ)=3*(g:ℚ) := by simp [q]
  have hcancel : ((q:ℚ)^2-1)*(a:ℚ)/(t:ℚ) -
      (q:ℚ)*(((a:ℚ)*(q:ℚ)+(d:ℚ))/(t:ℚ)) = -(g:ℚ) := by
    rw [haQ,hqQ]
    linear_combination (norm := (field_simp [ht0]; ring))
      (-(g:ℚ)/(t:ℚ))*hD
  have harg : (a:ℤ)*(q:ℤ)=((a*q:ℕ):ℤ) := by push_cast; ring
  have hlabel : label59 q (a:ℤ) t =
      (q:ℚ)*phiPositive (a*q) (3*v+2*1) t d-(g:ℚ) := by
    unfold label59 phiPositive
    rw [harg,dedekindZ_nat_agrees,hinv]
    push_cast
    linear_combination hcancel
  refine ⟨?_,hcop⟩
  rw [hlabel,hphi,hphiA,hphiB,haQ,hqQ]
  have hvQ : (v:ℚ)+1=3*(h:ℚ)*h*b := by exact_mod_cast hv1
  have hbQ : (b:ℚ)=1+3*(n:ℚ) := by simp [b]
  have hgQ : (g:ℚ)=3*(h:ℚ) := by simp [g]
  rw [hgQ]
  linear_combination 9*(h:ℚ)*hvQ + 3*(h:ℚ)*hbQ

/-- Odd-diagonal parity, using the existing square phase identity modulo 8. -/
private theorem psi8_at_odd_diagonal
    (m q D u t H : ℕ) (hqm : q=m^2)
    (hq : 0<q) (hu : 0<u) (ht : 0<t) (ht2 : t%2=1)
    (hQ : q*q=8*H+1) (det : D*t=q*q*u*u+1) :
    ∃ k : ℤ, psiMatrix24 q D u t=8*(k:ℚ) := by
  obtain ⟨tu,tq⟩ := coprimalities_24 q D u t det
  have hmT : m.Coprime t := by
    apply Nat.Coprime.of_dvd_left (dvd_pow_self m (by decide : 2≠0))
    simpa only [← hqm] using tq.symm
  have hqu : (q*u).Coprime t :=
    Nat.coprime_mul_iff_left.mpr ⟨tq.symm,tu.symm⟩
  have par := Lemma51Arithmetic.square_parity t (q*u) m ht2
    (Nat.coprime_mul_iff_left.mpr ⟨hqu,hmT⟩)
  rw [show q*u*m^2=q*q*u by rw [← hqm]; ring] at par
  have even : (2:ℤ) ∣ ((J52_R1 t (q*u):ℤ)-(J52_R1 t (q*q*u):ℤ)) := by omega
  obtain ⟨k,hk⟩ := even
  obtain ⟨z,hz⟩ := psi_matrix_integral_35 q D u t hq hu ht det
  have symdet : D*t=(q*u)*(q*u)+1 := by rw [det]; ring
  have hqupos : 0<q*u := Nat.mul_pos hq hu
  have sym := phi_transpose_clean_14 D (q*u) (q*u) t hqupos hqupos ht symdet
  have phase : phiPositive D (q*u) (q*u) t-phiPositive D u (q*q*u) t = -(z:ℚ) := by
    unfold psiMatrix24 at hz
    linarith only [sym,hz]
  have main := Lemma51Arithmetic.phase_identity q D u (q*u) t hq hqupos
    (show D*t=q*u*(q*u)+1 by rw [det]; ring)
  rw [show q*(q*u)=q*q*u by ring,phase] at main
  have I : (t:ℤ)^2*(-z) = (t:ℤ)*((q:ℤ)-1)*((u:ℤ)+((q*u:ℕ):ℤ)) +
      12*((J52_R1 t (q*u):ℤ)-(J52_R1 t (q*q*u):ℤ)) := by exact_mod_cast main
  rw [hk] at I
  push_cast at I
  have E : (t:ℤ)^2*z = -(t:ℤ)*((q:ℤ)^2-1)*u-24*k := by linear_combination -I
  have QZ : (q:ℤ)^2-1=8*(H:ℤ) := by
    have eq : (q:ℤ)*(q:ℤ)=8*(H:ℤ)+1 := by exact_mod_cast hQ
    linear_combination eq
  have div : (8:ℤ) ∣ (t:ℤ)^2*z := by
    refine ⟨-(t:ℤ)*(H:ℤ)*u-3*k,?_⟩
    rw [E,QZ]; ring
  have tsq : (t:ZMod 8)^2=1 := by
    have tab : ∀ i : Fin 8, i.val%2=1 → (i.val:ZMod 8)^2=1 := by decide
    have h := tab ⟨t%8,Nat.mod_lt _ (by decide)⟩ (by change (t%8)%2=1; omega)
    simpa only [ZMod.natCast_mod] using h
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr div
  push_cast at zero
  rw [tsq,one_mul] at zero
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp zero
  rw [hz]
  exact ⟨j,by exact_mod_cast hj⟩

/-- Exactly the second residual family in Astra's Section 6 equivalence. -/
theorem three_square_coverage (m : ℕ) (hm : 1 < m) (ho : Odd m) (h3 : 3 ∣ m) :
    Lambda59 (m^2)=Gamma24_59 (m^2) := by
  let q : ℕ := m^2
  have hq : 1<q := by dsimp [q]; nlinarith
  have hqo : Odd q := (Nat.odd_pow_iff (by decide : (2:ℕ)≠0)).mpr ho
  have h8 : q*q%8=1 := by
    have hh : q%2=1 := Nat.odd_iff.mp hqo
    have cases8 : q%8=1 ∨ q%8=3 ∨ q%8=5 ∨ q%8=7 := by omega
    rw [Nat.mul_mod]
    rcases cases8 with H|H|H|H <;> simp [H]
  let H := q*q/8
  have hH : q*q=8*H+1 := by dsimp [H]; omega
  let Q := q*q-1
  have hqq : 1<q*q := by nlinarith [Nat.mul_le_mul hq.le hq.le]
  have hQ : 0<Q := by dsimp [Q]; omega
  have hQnat : q*q=Q+1 := by dsimp [Q]; omega
  have hQR : (q:ℚ)^2-1=(Q:ℚ) := by
    have h : (q:ℚ)*(q:ℚ)=(Q:ℚ)+1 := by exact_mod_cast hQnat
    linear_combination h
  obtain ⟨l,hl⟩ := h3
  let h : ℕ := l*l
  let g : ℕ := 3*h
  have hh : 0<h := by
    have hlpos : 0<l := by omega
    dsimp [h]; positivity
  have hqg : q=3*g := by dsimp [q,g,h]; rw [hl]; ring
  have hqgQ : (q:ℚ)=3*(g:ℚ) := by exact_mod_cast hqg
  change Lambda59 q=Gamma24_59 q
  apply Set.Subset.antisymm
  · -- Reverse containment for EVERY signed admissible label.
    intro x hx
    obtain ⟨r,hr,a,t,ht,ha,hab,k,hlabel⟩ := hx
    obtain ⟨D,u,hD,hu,det,j,hshift⟩ := label_normalize_60 q t a ht ha hab
    obtain ⟨par,_,_⟩ := diagonal_residues_60 D t (q*u)
      (by rw [det]; ring)
    have hp8 : ∃ z : ℤ, psiMatrix24 q D u t=8*(z:ℚ) := by
      rcases par with t2|D2
      · exact psi8_at_odd_diagonal m q D u t H rfl (by omega) hu ht t2 hH det
      · have inv : dedekindNat D (q*q*u)=dedekindNat t (q*q*u) := by
          apply dedekindNat_inversion _ _ _ (by positivity)
          rw [det,Nat.add_mod]; simp
        have swap : psiMatrix24 q t u D=psiMatrix24 q D u t := by
          unfold psiMatrix24 phiPositive
          rw [inv,add_comm (t:ℚ) (D:ℚ)]
        obtain ⟨z,hz⟩ := psi8_at_odd_diagonal m q t u D H rfl (by omega) hu hD D2 hH
          (by simpa only [mul_comm t D] using det)
        exact ⟨z,swap.symm.trans hz⟩
    obtain ⟨z,hz⟩ := hp8
    have hw : paperWeight23 q u t=-(8*(z:ℚ))/12 := by
      rw [matrix_weight_paper_weight_24 q D u t (by omega) hu ht det,hz]
    have hL := original_kural_label_bridge_23 q D u t ht det
    rw [hw,hqgQ] at hL
    rw [hlabel,hQR] at hshift
    have R : (r:ℚ)=24*(-(g:ℚ)*(z:ℚ))-(Q:ℚ)*((k:ℚ)+j) := by
      linear_combination hL-hshift
    have RZ : r=24*(-(g:ℤ)*z)-(Q:ℤ)*(k+j) := by exact_mod_cast R
    refine ⟨-(g:ℤ)*z,?_⟩
    rw [←hr,RZ]
    change ((24*(-(g:ℤ)*z):ℤ):ZMod Q)=
      ((24*(-(g:ℤ)*z)-(Q:ℤ)*(k+j):ℤ):ZMod Q)
    push_cast
    rw [ZMod.natCast_self]
    ring
  · -- Forward containment via explicit matrices, not a CRT seed search.
    intro x hx
    obtain ⟨r,hr⟩ := hx
    let : NeZero Q := ⟨hQ.ne'⟩
    have qsq : (q:ZMod Q)^2=1 := by
      have z := congrArg (fun i:ℕ => (i:ZMod Q)) hQnat
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add,pow_two] using z
    have qg : (q:ZMod Q)=3*(g:ZMod Q) := by
      have z := congrArg (fun i:ℕ => (i:ZMod Q)) hqg
      simpa [Nat.cast_mul] using z
    have srel : 9*((g:ZMod Q)^2-1)+8=0 := by
      have sqg := qsq
      rw [qg] at sqg
      linear_combination sqg
    let N : ZMod Q := (q:ZMod Q)*(-27*(r:ZMod Q)-(g:ZMod Q))
    let n := N.val
    have hn : (n:ZMod Q)=N := ZMod.natCast_zmod_val N
    let a : ℕ := g*(1+3*n)
    have aR : (a:ZMod Q) = -27*(r:ZMod Q) := by
      calc
        (a:ZMod Q) = (g:ZMod Q)+(q:ZMod Q)*(n:ZMod Q) := by
          dsimp [a]; push_cast; rw [qg]; ring
        _ = -27*(r:ZMod Q) := by
          rw [hn]; dsimp [N]
          linear_combination (-27*(r:ZMod Q)-(g:ZMod Q))*qsq
    let R : ℤ := (a:ℤ)*((g:ℤ)^2-1)
    have res : (R:ZMod Q)=((24*r:ℤ):ZMod Q) := by
      dsimp [R]; push_cast; rw [aR]
      linear_combination (-3*(r:ZMod Q))*srel
    have prog := three_cofactor_progression h n hh
    change label59 (3*g) (a:ℤ) (a^2+1)=(a:ℚ)*((g:ℚ)^2-1) ∧
      (a*(3*g)).Coprime (a^2+1) at prog
    rw [←hqg] at prog
    refine ⟨R,res.trans hr,(a:ℤ),a^2+1,by positivity,?_,?_,0,?_⟩
    · refine ⟨1,?_⟩
      push_cast; ring
    · simpa using prog.2
    · rw [prog.1]
      dsimp [R]; push_cast; ring

end FinalProof.Citadel66
