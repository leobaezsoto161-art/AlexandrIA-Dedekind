import Dedekind.KuralEvaluation
import Dedekind.KuralCoordinates

namespace FinalProof.NumeratorTransfer
open Consolidation Consolidation59

/-- Actual values of the normalized sawtooth sum, allowing signed first arguments. -/
def Represents (q : ℕ) (k : ℤ) : Prop :=
  ∃ (x : ℤ) (b : ℕ), 0 < b ∧ IsCoprime x (b:ℤ) ∧ S x b = (k:ℚ)/q

/-- Kural's two independent coordinates give an exact rational equality. -/
theorem realize_pair (q t : ℕ) (hq : 2≤q) (ht : 0<t) (a s u : ℤ)
    (div : (t:ℤ) ∣ a^2+1) (cop : IsCoprime (a*(q:ℤ)) (t:ℤ))
    (inv : (t:ℤ)*s ≡ 1 [ZMOD (q:ℤ)]) (unit : IsCoprime u (q:ℤ)) :
    ∃ (x : ℤ) (b : ℕ), 0<b ∧ IsCoprime x (b:ℤ) ∧
      (q:ℚ)*S x b=liftLabel q t a s+delta q u := by
  obtain ⟨v,hv⟩ := div
  obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp inv
  let j := u-a*s
  let x := a+(t:ℤ)*j
  let w := v+2*a*j+(t:ℤ)*j^2
  have eq : x^2+1=(t:ℤ)*w := by dsimp [x,w]; linear_combination hv
  have tp : (0:ℤ)<t := by exact_mod_cast ht
  have wp : 0<w := pos_of_mul_pos_right (by rw [←eq]; positivity) tp.le
  let b := q*w.toNat
  have wb : (w.toNat:ℤ)=w := Int.toNat_of_nonneg wp.le
  have bc : (b:ℤ)=(q:ℤ)*w := by simp [b,wb]
  have bp : 0<b := Nat.mul_pos (by omega) (by omega)
  have xt : IsCoprime x (t:ℤ) := ⟨-x,w,by linear_combination -eq⟩
  have xw : IsCoprime x w := ⟨-x,(t:ℤ),by linear_combination -eq⟩
  have qt := (IsCoprime.mul_left_iff.mp cop).2
  have xq : IsCoprime x (q:ℤ) := by
    have ex : x=(t:ℤ)*u+(q:ℤ)*(a*n) := by dsimp [x,j]; linear_combination a*hn
    rw [ex]; exact (qt.symm.mul_left unit).add_mul_left_left _
  have xb : IsCoprime x (b:ℤ) := by rw [bc]; exact xq.mul_right xw
  refine ⟨x,b,bp,xb,?_⟩
  rw [girstmair_evaluation q t b x s hq ht bp xb (xt.mul_left qt)
    (by rw [bc,eq]; ring) inv]
  have p := paperI_theorem_1_2.2.1 t ht (x*q) (a*q)
    (Int.modEq_iff_dvd.mpr ⟨-j*q,by dsimp [x]; ring⟩)
  have p' := paperI_theorem_1_2.2.1 q (by omega) (x*s) u
    (Int.modEq_iff_dvd.mpr ⟨j*n,by dsimp [x,j]; linear_combination (u-a*s)*hn⟩)
  unfold S liftLabel label59 delta
  rw [p,p']; dsimp [x,j]; push_cast
  field_simp [show (t:ℚ)≠0 by exact_mod_cast ht.ne']; ring

/-- CRT plus the exact qQ-period realizes the requested integer, including negative ones. -/
theorem numerator_of_label_residue (q : ℕ) (hq : 2≤q) (k u z : ℤ)
    (iu : u*k ≡ 1 [ZMOD (q:ℤ)]) (dz : delta q u=z)
    (mem : (((k-z:ℤ)):ZMod (q*q-1)) ∈ Lambda59 q) : Represents q k := by
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp iu
  have cu : IsCoprime u (q:ℤ) := ⟨k,w,by linear_combination -hw⟩
  obtain ⟨z',de,zi⟩ := delta_inverse q (by omega) u k iu
  have zz : z'=z := by exact_mod_cast de.symm.trans dz
  subst z'
  obtain ⟨r,hr,a,t,ht,div,cn,j,hj⟩ := mem
  have cp : IsCoprime (a*(q:ℤ)) (t:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa [Int.gcd,Int.natAbs_mul,Nat.Coprime] using cn
  have qt := (IsCoprime.mul_left_iff.mp cp).2
  obtain ⟨s,si⟩ := (paperI_theorem_1_2.2.2.1 q (by omega) t).1 qt.symm
  obtain ⟨h,lh⟩ := lift_multiple q t ht a s div cp si
  let Q := q*q-1
  have hqq : 1≤q*q := by have := Nat.mul_le_mul hq hq; omega
  have QZ : (Q:ℤ)=(q:ℤ)^2-1 := by dsimp [Q]; rw [Nat.cast_sub hqq]; push_cast; ring
  have QR : (Q:ℚ)=(q:ℚ)^2-1 := by exact_mod_cast QZ
  have rl : (q:ℤ)*h=r+(Q:ℤ)*(j-a*s) := by
    have aux : (((q:ℤ)*h:ℤ):ℚ)=(r:ℚ)+(Q:ℚ)*((j:ℚ)-a*s) := by
      rw [←lh]; unfold liftLabel; rw [hj,QR]; ring
    exact_mod_cast aux
  obtain ⟨v,hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hr
  have dQ : (Q:ℤ) ∣ k-z-(q:ℤ)*h := ⟨v-j+a*s,by change k-z-r=(Q:ℤ)*v at hv; linear_combination hv-rl⟩
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp zi
  have dq : (q:ℤ) ∣ k-z-(q:ℤ)*h := ⟨i-h,by linear_combination hi⟩
  have C : IsCoprime (Q:ℤ) (q:ℤ) := ⟨-1,(q:ℤ),by rw [QZ]; ring⟩
  obtain ⟨n,hn⟩ := C.mul_dvd dQ dq
  obtain ⟨x,b,bp,xb,eq⟩ := realize_pair q t hq ht a s (u+(q:ℤ)*n) div cp si (cu.add_mul_left_left n)
  refine ⟨x,b,bp,xb,(eq_div_iff (show (q:ℚ)≠0 by positivity)).mpr ?_⟩
  rw [lh,delta_shift q (by omega),dz,←QR] at eq
  have hrn : (k:ℚ)-z-q*h=(Q:ℚ)*q*n := by exact_mod_cast hn
  push_cast at eq
  linear_combination eq-hrn

end FinalProof.NumeratorTransfer
