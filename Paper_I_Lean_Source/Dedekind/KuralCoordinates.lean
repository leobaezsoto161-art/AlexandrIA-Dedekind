import Dedekind.KuralSignedCocycle
import Dedekind.RademacherIntegrality35
import Dedekind.PaperI_Gluing59

namespace FinalProof.NumeratorTransfer
open Consolidation

/-- The exact integer refinement of b S(a,b) ≡ a+v mod b, for every inverse v. -/
theorem residue_numerator (b : ℕ) (hb : 0<b) (a v : ℤ) (inv : a*v ≡ 1 [ZMOD (b:ℤ)]) :
    ∃ k : ℤ, (b:ℚ)*(12*dedekindZ a b) = ((a+v+(b:ℤ)*k:ℤ):ℚ) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp inv
  let i := a^2+7
  let j := v^2+7
  let D := a+(b:ℤ)*i
  let A := v+(b:ℤ)*j
  let B := -k+v*i+a*j+(b:ℤ)*i*j
  have bp : (0:ℤ)<b := by exact_mod_cast hb
  have large (x:ℤ) : 1 < x+(b:ℤ)*(x^2+7) := by
    have := LogRademacher57B.raised_pos57 x b bp
    linarith
  have dpos : 1<D := large a
  have apos : 1<A := large v
  have det : A*D=B*(b:ℤ)+1 := by
    dsimp [A,D,B]; linear_combination -hk
  have Bpos : 0<B := by
    by_contra! h
    have prod := mul_nonpos_of_nonpos_of_nonneg h bp.le
    nlinarith [mul_pos (sub_pos.mpr apos) (sub_pos.mpr dpos)]
  have cA : (A.toNat:ℤ)=A := Int.toNat_of_nonneg (by omega)
  have cD : (D.toNat:ℤ)=D := Int.toNat_of_nonneg (by omega)
  have cB : (B.toNat:ℤ)=B := Int.toNat_of_nonneg Bpos.le
  have natdet : A.toNat*D.toNat = B.toNat*b+1 := by
    exact_mod_cast (show (A.toNat:ℤ)*(D.toNat:ℤ)=(B.toNat:ℤ)*(b:ℤ)+1 by simpa only [cA,cD,cB] using det)
  obtain ⟨z,hz⟩ := phi_integral_positive_35 A.toNat B.toNat b D.toNat (by omega) hb (by omega) natdet
  rw [← LogRademacher57B.phi_signed_nat57] at hz
  simp only [cA,cD,LogRademacher57B.phiSigned57,Int.toNat_natCast,Int.cast_natCast] at hz
  have period := paperI_theorem_1_2.2.1 b hb D a
    (Int.modEq_iff_dvd.mpr ⟨-i,by dsimp [D]; ring⟩)
  rw [period] at hz
  have nz : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  refine ⟨i+j-z,?_⟩
  dsimp only [A,D] at hz
  push_cast at hz ⊢
  linear_combination (norm := (field_simp [nz]; ring)) -(b:ℚ)*hz

def delta (q:ℕ) (u:ℤ) : ℚ := ((q:ℚ)^2-1)*u+(q:ℚ)*(12*dedekindZ u q)
def liftLabel (q t:ℕ) (a s:ℤ) : ℚ := Consolidation59.label59 q a t-((q:ℚ)^2-1)*a*s

/-- Kural 3.2: actual integer, actual inverse residue. -/
theorem delta_inverse (q : ℕ) (hq : 0<q) (u v : ℤ) (inv : u*v ≡ 1 [ZMOD (q:ℤ)]) :
    ∃ z : ℤ, delta q u=(z:ℚ) ∧ z ≡ v [ZMOD (q:ℤ)] := by
  obtain ⟨h,he⟩ := residue_numerator q hq u v inv
  refine ⟨((q:ℤ)^2-1)*u+(u+v+(q:ℤ)*h),?_,?_⟩
  · unfold delta; rw [he]; push_cast; ring
  · exact Int.modEq_iff_dvd.mpr ⟨-(q:ℤ)*u-h,by ring⟩

theorem delta_shift (q : ℕ) (hq : 0<q) (u n : ℤ) :
    delta q (u+(q:ℤ)*n)=delta q u+((q:ℚ)^2-1)*q*n := by
  unfold delta
  rw [paperI_theorem_1_2.2.1 q hq (u+(q:ℤ)*n) u (Int.modEq_iff_dvd.mpr ⟨-n,by ring⟩)]
  push_cast; ring

/-- Kural 3.3 and (1.4), including integrality and the stronger q-multiple lift. -/
theorem lift_multiple (q t : ℕ) (ht : 0<t) (a s : ℤ)
    (div : (t:ℤ) ∣ a^2+1) (cop : IsCoprime (a*(q:ℤ)) (t:ℤ))
    (inv : (t:ℤ)*s ≡ 1 [ZMOD (q:ℤ)]) :
    ∃ h : ℤ, liftLabel q t a s=((q:ℤ)*h:ℤ) := by
  obtain ⟨v,vi⟩ := (paperI_theorem_1_2.2.2.1 t ht (a*(q:ℤ))).1 cop
  obtain ⟨k,hk⟩ := residue_numerator t ht (a*(q:ℤ)) v vi
  obtain ⟨c,hc⟩ := div
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp vi
  obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp inv
  let H : ℤ := ((q:ℤ)^2-1)*a*n-(a*q+v+t*k)
  have eq : (t:ℚ)*liftLabel q t a s=(q:ℚ)*(H:ℚ) := by
    have nr : 1-(t:ℚ)*(s:ℚ)=(q:ℚ)*n := by exact_mod_cast hn
    have nz : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
    unfold liftLabel Consolidation59.label59
    dsimp [H]; push_cast at hk ⊢
    linear_combination (norm := (field_simp [nz]; ring))
      (-(q:ℚ))*hk + (((q:ℚ)^2-1)*(a:ℚ))*nr
  have full : (t:ℤ) ∣ (q:ℤ)*H := by
    refine ⟨-((q:ℤ)^2-1)*a*s - (q:ℤ)*k - a*w - (q:ℤ)*v*c,?_⟩
    dsimp [H]
    linear_combination -(((q:ℤ)^2-1)*a)*hn - a*hw - ((q:ℤ)*v)*hc
  have cqt := (IsCoprime.mul_left_iff.mp cop).2
  obtain ⟨h,hh⟩ := cqt.symm.dvd_mul_left_iff.mp full
  refine ⟨h,?_⟩
  have hr : (H:ℚ)=(t:ℚ)*h := by exact_mod_cast hh
  rw [hr] at eq
  push_cast
  apply mul_left_cancel₀ (show (t:ℚ)≠0 by exact_mod_cast ht.ne')
  linear_combination eq

end FinalProof.NumeratorTransfer
