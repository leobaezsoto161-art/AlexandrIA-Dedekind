import Dedekind.KuralSignedCocycle

namespace FinalProof.NumeratorTransfer
open Consolidation LogRademacher57B

abbrev S (a : ℤ) (b : ℕ) : ℚ := 12 * dedekindZ a b

private def mat (a b c d : ℤ) (h : a*d-b*c=1) : SL :=
  ⟨!![a,b;c,d],by simpa only [Matrix.det_fin_two_of] using h⟩

private theorem evaluation_pos (q t a b : ℕ) (hq : 0<q) (ht : 0<t)
    (ha : 0<a) (hb : 0<b) (cab : a.Coprime b) (cat : IsCoprime ((a:ℤ)*q) t)
    (det : (b:ℤ)*t = q*((a:ℤ)^2+1)) (s : ℤ) (inv : (t:ℤ)*s ≡ 1 [ZMOD (q:ℤ)]) :
    (q:ℚ)*S a b = ((q:ℚ)^2-1)*a/t-(q:ℚ)*S ((a:ℤ)*q) t+(q:ℚ)*S ((a:ℤ)*s) q := by
  obtain ⟨y,f,hy⟩ := cab.symm.isCoprime
  obtain ⟨s0,v,hs⟩ := cat
  let Z := mat b (-f) a y (by linear_combination hy)
  let X := mat ((a:ℤ)*q) (-v) t s0 (by linear_combination hs)
  let H := Z⁻¹*X
  let e : ℤ := y*(a:ℤ)*q+f*t
  let h : ℤ := (a:ℤ)*v+(b:ℤ)*s0
  have ZH : Z*H=X := by dsimp [H]; group
  have eH : H 0 0=e := by
    rw [show H=Z⁻¹*X from rfl,entry_mul,Matrix.SpecialLinearGroup.SL2_inv_expl]
    change y*((a:ℤ)*q) + -(-f)*(t:ℤ) = _
    dsimp [e]; ring
  have cH : H 1 0=(q:ℤ) := by
    rw [show H=Z⁻¹*X from rfl,entry_mul,Matrix.SpecialLinearGroup.SL2_inv_expl]
    change -(a:ℤ)*((a:ℤ)*q)+(b:ℤ)*t=q
    linear_combination det
  have hH : H 1 1=h := by
    rw [show H=Z⁻¹*X from rfl,entry_mul,Matrix.SpecialLinearGroup.SL2_inv_expl]
    change -(a:ℤ)*(-v)+(b:ℤ)*s0=_
    dsimp [h]; ring
  have coc := signed_cocycle Z H (show (0:ℤ)<a by exact_mod_cast ha)
    (by rw [cH]; exact_mod_cast hq) (by rw [ZH]; change (0:ℤ)<t; exact_mod_cast ht)
  rw [ZH] at coc
  unfold phi at coc
  rw [eH,cH,hH] at coc
  change phiSigned57 ((a:ℤ)*q) (-v) t s0 =
    phiSigned57 b (-f) a y + phiSigned57 e (H 0 1) q h - 3 at coc
  simp only [phiSigned57,Int.toNat_natCast,Int.cast_mul,Int.cast_natCast] at coc
  have sy : dedekindZ y a = dedekindZ b a :=
    (paperI_theorem_1_2.2.2.1 a ha b).2 y
      (Int.modEq_iff_dvd.mpr ⟨f,by linear_combination -hy⟩)
  have ss : dedekindZ s0 t = dedekindZ ((a:ℤ)*q) t :=
    (paperI_theorem_1_2.2.2.1 t ht _).2 s0
      (Int.modEq_iff_dvd.mpr ⟨v,by linear_combination -hs⟩)
  have hth : (t:ℤ)*h = (a:ℤ)+q*s0 := by
    dsimp [h]; linear_combination s0*det+(a:ℤ)*hs
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp inv
  have sh : dedekindZ h q = dedekindZ ((a:ℤ)*s) q := by
    apply paperI_theorem_1_2.2.1 q hq
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-s*s0-w*h,by linear_combination -s*hth-h*hw⟩
  rw [sy,ss,sh] at coc
  have ea : (a:ℤ)*e = (t:ℤ)-q*y := by
    dsimp [e]; linear_combination -y*det+(t:ℤ)*hy
  have eR : (a:ℚ)*e = (t:ℚ)-q*y := by exact_mod_cast ea
  have hR : (t:ℚ)*h=(a:ℚ)+q*s0 := by exact_mod_cast hth
  have dR : (b:ℚ)*t=q*((a:ℚ)^2+1) := by exact_mod_cast det
  have recipro :=  paperI_theorem_1_2.1 a b ha hb cab
  have a0 : (a:ℚ)≠0 := by exact_mod_cast ha.ne'
  have b0 : (b:ℚ)≠0 := by exact_mod_cast hb.ne'
  have q0 : (q:ℚ)≠0 := by exact_mod_cast hq.ne'
  have t0 : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  unfold S
  have alg : (q:ℚ)*((a:ℚ)/b + 1/((a:ℚ)*b) - (y:ℚ)/a) - e=0 := by
    field_simp [a0,b0]
    linear_combination -dR - (b:ℚ)*eR
  have alg2 : ((q:ℚ)*((a:ℚ)*q+s0)/t - h) = ((q:ℚ)^2-1)*a/t := by
    field_simp [t0]
    linear_combination -hR
  linear_combination (norm := (field_simp [a0,b0,q0,t0]; ring))
    (q:ℚ)*recipro-(q:ℚ)*coc+alg+alg2

/-- Girstmair, Theorem 4. The scalar equality b*t=q*(a²+1) also covers negative a. -/
theorem girstmair_evaluation (q t b : ℕ) (a s : ℤ) (hq : 2≤q) (ht : 0<t)
    (hb : 0<b) (cab : IsCoprime a (b:ℤ)) (cat : IsCoprime (a*(q:ℤ)) (t:ℤ))
    (det : (b:ℤ)*t = (q:ℤ)*(a^2+1)) (inv : (t:ℤ)*s ≡ 1 [ZMOD (q:ℤ)]) :
    (q:ℚ)*S a b = ((q:ℚ)^2-1)*(a:ℚ)/t-(q:ℚ)*S (a*q) t+(q:ℚ)*S (a*s) q := by
  have zero : a≠0 := by
    intro e; subst a
    obtain ⟨r,v,H⟩ := cab
    simp only [mul_zero,zero_add] at H
    have one : b=1 := Nat.dvd_one.mp (by exact_mod_cast (show (b:ℤ)∣1 from ⟨v,by simpa [mul_comm] using H.symm⟩))
    subst b
    simp at det
    obtain ⟨i,j,H'⟩ := cat
    simp only [zero_mul,mul_zero,zero_add] at H'
    have e : (t:ℤ)∣1 := ⟨j,by simpa [mul_comm] using H'.symm⟩
    have := Nat.dvd_one.mp (show t∣1 by exact_mod_cast e)
    omega
  rcases lt_or_gt_of_ne zero with neg | pos
  · let n := (-a).toNat
    have hn : (n:ℤ)=-a := Int.toNat_of_nonneg (by omega)
    have np : 0<n := by omega
    have cp : n.Coprime b := Nat.isCoprime_iff_coprime.mp (by rw [hn]; exact cab.neg_left)
    have eq := evaluation_pos q t n b (by omega) ht np hb cp
      (by rw [hn,neg_mul]; exact cat.neg_left)
      (by rw [hn,neg_sq]; exact det) s inv
    have nr : (n:ℚ)=-(a:ℚ) := by exact_mod_cast hn
    unfold S at eq ⊢
    rw [nr,hn,neg_mul,neg_mul,paperI_theorem_1_2.2.2.2 b hb a,
      paperI_theorem_1_2.2.2.2 t ht, paperI_theorem_1_2.2.2.2 q (by omega)] at eq
    linear_combination -eq
  · lift a to ℕ using pos.le
    exact evaluation_pos q t a b (by omega) ht (by exact_mod_cast pos) hb cab.natCoprime cat det s inv

end FinalProof.NumeratorTransfer
