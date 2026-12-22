
import Dedekind.ConsolidationLemma21
import Dedekind.ConsolidationLemma22

set_option maxHeartbeats 4000000
namespace FinalProof.Consolidation59
open FinalProof.Consolidation

/-- The actual rational label (1.3), allowing signed a. -/
def label59 (q : ℕ) (a : ℤ) (t : ℕ) : ℚ :=
  ((q:ℚ)^2-1)*(a:ℚ)/(t:ℚ)-(q:ℚ)*12*dedekindZ (a*(q:ℤ)) t

/-- Actual label residues in Z/(q²-1)Z, with divisor and coprimality
conditions independent of matrix weights. -/
def Lambda59 (q : ℕ) : Set (ZMod (q*q-1)) :=
  {x | ∃ r : ℤ, (r : ZMod (q*q-1)) = x ∧
    ∃ (a : ℤ) (t : ℕ), 0<t ∧ (t:ℤ) ∣ a^2+1 ∧
      (a.natAbs*q).Coprime t ∧ ∃ k : ℤ,
        label59 q a t=(r:ℚ)+((q:ℚ)^2-1)*(k:ℚ)}

def Gamma24_59 (q : ℕ) : Set (ZMod (q*q-1)) :=
  {x | ∃ r : ℤ, ((24*r : ℤ) : ZMod (q*q-1)) = x}

/-- Core of Lemma 4.1, without invoking Kural's reverse inclusion.
The pure power-of-two seed and the odd half-weight are the only
matrix inputs. -/
theorem square_gluing_forward_59 (q e h : ℕ) (hq : 1<q) (ho : Odd q)
    (hd : q.gcd 3=1) (he : 1≤e) (hh : Odd h)
    (hQ : q*q=24*(2^e*h)+1)
    (A B : SL) (hA : A∈family q) (hB : B∈family q)
    (ha : weight 1 A=((2^e:ℕ):ℚ)) (b : ℤ)
    (hb : weight 1 B=4*(b:ℚ)+2) :
    Gamma24_59 q ⊆ Lambda59 q := by
  let P : ℕ := 2^e
  let H : ℕ := P*h
  let w : ℤ := (P:ℤ)+(h:ℤ)*(2*b+1)
  have hhpos : 0<h := by obtain ⟨l,hl⟩ := hh; omega
  have hHpos : 0<H := by dsimp [H,P]; positivity
  have hQ' : q*q=24*H+1 := hQ
  have hQZ : (q:ℤ)*(q:ℤ)=24*(H:ℤ)+1 := by exact_mod_cast hQ'
  have hQR : (q:ℚ)^2-1=24*(H:ℚ) := by
    have eq : (q:ℚ)*(q:ℚ)=24*(H:ℚ)+1 := by exact_mod_cast hQ'
    nlinarith only [eq]
  let C := A*B^h*A
  have glue := paperI_lemma_2_2 q hq ho A B hA hB h (by omega)
  have hC : C∈family q := glue.1
  have hw : weight 1 C=2*(w:ℚ) := by
    have eq := glue.2.2.1
    rw [hd,ha,hb] at eq
    change weight 1 C = _ at eq
    rw [eq]
    dsimp [w,P]
    push_cast
    ring
  obtain ⟨l,hl⟩ := hh
  have hlZ : (h:ℤ)=2*(l:ℤ)+1 := by exact_mod_cast hl
  obtain ⟨s,hs⟩ : ∃ s : ℕ, e=s+1 := ⟨e-1,by omega⟩
  have hPZ : (P:ℤ)=(2:ℤ)^e := by simp [P]
  have hPe : (P:ℤ)=2*(2:ℤ)^s := by rw [hPZ,hs,pow_succ]; ring
  have hwodd : w=2*((2:ℤ)^s+(l:ℤ)*(2*b+1)+b)+1 := by
    dsimp [w]
    rw [hPe,hlZ]
    ring
  have cpw2 : IsCoprime w (2:ℤ) := by
    refine ⟨1,-((2:ℤ)^s+(l:ℤ)*(2*b+1)+b),?_⟩
    rw [hwodd]; ring
  have cp2h : IsCoprime (2:ℤ) (h:ℤ) := by
    refine ⟨-(l:ℤ),1,?_⟩
    rw [hlZ]; ring
  have cpwP : IsCoprime w (P:ℤ) := by
    rw [hPZ]
    exact cpw2.pow_right
  have cpPh : IsCoprime (P:ℤ) (h:ℤ) := by
    rw [hPZ]
    exact (cp2h.symm.pow_right).symm
  have cpwh : IsCoprime w (h:ℤ) := by
    obtain ⟨i,j,hij⟩ := cpPh
    refine ⟨i,j-i*(2*b+1),?_⟩
    dsimp [w]
    linear_combination hij
  have cpwH : IsCoprime w (H:ℤ) := by
    rw [show (H:ℤ)=(P:ℤ)*(h:ℤ) by simp [H]]
    exact cpwP.mul_right cpwh
  have cpqH : IsCoprime (q:ℤ) (H:ℤ) := ⟨q,-24,by linear_combination hQZ⟩
  have cp : IsCoprime ((q:ℤ)*w) (H:ℤ) := by
    exact cpqH.mul_left cpwH
  obtain ⟨i,j,hij⟩ := cp
  intro x hx
  obtain ⟨r,hr⟩ := hx
  let J : ℤ := i*r+(|i*r|+1)*(H:ℤ)
  have hH1 : (1:ℤ)≤H := by exact_mod_cast hHpos
  have hJ : 0<J := by
    have hmul := mul_le_mul_of_nonneg_left hH1 (show 0≤|i*r|+1 by positivity)
    dsimp [J]
    nlinarith only [neg_abs_le (i*r),hmul]
  let n := J.toNat
  have hn : (n:ℤ)=J := Int.toNat_of_nonneg hJ.le
  have hnpos : 1≤n := by omega
  let k : ℤ := -j*r+(|i*r|+1)*((q:ℤ)*w)
  have residue : (q:ℤ)*(n:ℤ)*w=r+(H:ℤ)*k := by
    rw [hn]
    dsimp [J,k]
    linear_combination r*hij
  let E := C^n
  have powlaw := paperI_lemma_2_2 q hq ho C C hC hC n hnpos
  have hE : E∈family q := powlaw.2.1
  have hEw : weight 1 E=(n:ℚ)*(2*(w:ℚ)) := by
    have eq := powlaw.2.2.2
    rw [hd,hw] at eq
    exact eq
  let u := (E 0 1).toNat
  let t := (E 1 1).toNat
  have ht : 0<t := by dsimp [t]; have h := hE.1 1 1; omega
  obtain ⟨_,_,hlabel,hrep⟩ := paperI_lemma_2_1 q hq ho E hE
  change originalKuralLabel23 q u t=(12*(q:ℚ)/(q.gcd 3:ℕ))*weight (q.gcd 3) E at hlabel
  obtain ⟨hdiv,hcop,_,_⟩ := hrep
  change t ∣ (q*u)^2+1 at hdiv
  change ((q*u)*q).Coprime t at hcop
  have label_eq : label59 q ((q*u:ℕ):ℤ) t=originalKuralLabel23 q u t := by
    unfold label59 originalKuralLabel23
    have arg : (((q*u:ℕ):ℤ)*(q:ℤ))=((q*q*u:ℕ):ℤ) := by push_cast; ring
    rw [arg,dedekindZ_nat_agrees]
    push_cast
    ring
  refine ⟨24*r,hr,((q*u:ℕ):ℤ),t,ht,?_,?_,k,?_⟩
  · obtain ⟨d,hdiv⟩ := hdiv
    exact ⟨(d:ℤ),by exact_mod_cast hdiv⟩
  · simpa [Int.natAbs_mul] using hcop
  · rw [label_eq,hlabel,hd,hEw,hQR]
    have resQ : (q:ℚ)*(n:ℚ)*(w:ℚ)=(r:ℚ)+(H:ℚ)*(k:ℚ) := by exact_mod_cast residue
    push_cast
    norm_num; linear_combination 24*resQ

end FinalProof.Consolidation59
