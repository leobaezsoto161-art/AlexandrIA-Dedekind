import Dedekind.PaperI_Lemma51Invariance
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section
namespace FinalProof.DiscriminantIdentityR8
open Complex Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Real
open ModularForm SlashInvariantForm

private theorem delta_transform (C : SL(2,ℤ)) (z : ℍ) :
    discriminant (C • z) =
      ((C 1 0 : ℂ)*z + C 1 1)^12 * discriminant z := by
  have h := congrFun (slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant C) z
  rw [SL_slash_apply] at h
  have dn := denom_ne_zero (C : GL (Fin 2) ℝ) z
  change ((C 1 0 : ℂ)*z + C 1 1) ≠ 0 at dn
  change discriminant (C • z) * ((C 1 0 : ℂ)*z + C 1 1)^(-(12 : ℤ)) = discriminant z at h
  norm_num [_root_.zpow_neg] at h
  field_simp [dn] at h
  exact h

/-- Coordinates of diag(N,1) A = B [[delta,beta],[0,u]] with delta > 0 and u*delta=N. -/
private theorem triangular (N : ℕ) (hN : 0 < N) (A : SL(2,ℤ)) :
    let D : ℤ := Int.gcd N (A 1 0)
    ∃ (B : SL(2,ℤ)) (u β : ℤ), 0 < D ∧ 0 < u ∧ (N : ℤ) = u * D ∧
      B 0 0 * D = (N : ℤ)*A 0 0 ∧ B 1 0 * D = A 1 0 ∧
      B 0 0 * β + B 0 1 * u = (N : ℤ)*A 0 1 ∧ B 1 0 * β + B 1 1 * u = A 1 1 := by
  let D : ℤ := Int.gcd N (A 1 0)
  have hd := Int.gcd_pos_of_ne_zero_left (A 1 0) (show (N : ℤ) ≠ 0 by exact_mod_cast hN.ne')
  have dp : 0 < D := by dsimp [D]; exact_mod_cast hd
  obtain ⟨u,v,huv,hn,hc⟩ := Int.exists_gcd_one hd
  change (N : ℤ) = u*D at hn
  change A 1 0 = v*D at hc
  have up : 0 < u := pos_of_mul_pos_left (hn ▸ (by exact_mod_cast hN : (0:ℤ) < N)) dp.le
  have det := A.det_coe
  rw [det_fin_two] at det
  have prim : IsCoprime (A 0 0) v := by
    refine ⟨A 1 1, -(A 0 1)*D, ?_⟩
    rw [hc] at det
    linear_combination det
  obtain ⟨B,hb,hr⟩ := ((Int.isCoprime_iff_gcd_eq_one.mpr huv).mul_left prim).exists_SL2_col 0
  have db := B.det_coe
  rw [det_fin_two] at db
  let β := B 1 1 * ((N : ℤ)*A 0 1) - B 0 1 * A 1 1
  have hu : B 0 0 * A 1 1 - B 1 0 * ((N : ℤ)*A 0 1) = u := by
    rw [hb,hr,hn]
    rw [hc] at det
    linear_combination u * det
  refine ⟨B,u,β,dp,up,hn,?_,?_,?_,?_⟩
  · change B 0 0 * D = (N : ℤ)*A 0 0
    calc
      _ = (u*D) * A 0 0 := by rw [hb]; ring
      _ = _ := congrArg (· * A 0 0) hn.symm
  · exact (congrArg (· * D) hr).trans hc.symm
  · change B 0 0 * (B 1 1 * _ - B 0 1 * _) + B 0 1*u = _
    rw [← hu]
    linear_combination ((N : ℤ) * A 0 1) * db
  · change B 1 0 * (B 1 1 * _ - B 0 1 * _) + B 1 1*u = _
    rw [← hu]
    linear_combination A 1 1 * db

/-- The exact weight-twelve transformation, with the positive gcd and no sign
restriction on the lower-left entry. The same B and beta work for every z. -/
theorem discriminant_scaling_identity (N : ℕ) (hN : 0 < N) (A : SL(2,ℤ)) :
    let δ := Int.gcd (N : ℤ) (A 1 0)
    ∃ (B : SL(2,ℤ)) (u β : ℤ), (N : ℤ) = u * δ ∧
      !![(N : ℤ),0;0,1] * A.val = B.val * !![(δ : ℤ),β;0,u] ∧
      ∀ z : ℍ,
        let v : ℂ := (δ : ℂ)^2 / N * z + (δ : ℂ) * β / N
        0 < v.im ∧ actualEtaQuotient33 N ((A • z : ℍ) : ℂ)^24 =
          ((δ : ℂ)/N)^12 * discriminant (ofComplex v) / discriminant z := by
  let δ := Int.gcd (N : ℤ) (A 1 0)
  obtain ⟨B,u,β,hd,hu,hn,h00,h10,h01,h11⟩ := triangular N hN A
  change 0 < (δ : ℤ) at hd
  change (N : ℤ) = u*δ at hn
  change B 0 0 * δ = (N : ℤ)*A 0 0 at h00
  change B 1 0 * δ = A 1 0 at h10
  refine ⟨B,u,β,hn,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,h01,h11] <;> first | exact h00.symm | exact h10.symm
  intro z
  let v : ℂ := (δ : ℂ)^2 / N * z + (δ : ℂ)*β/N
  have vpos : 0 < v.im := by
    have hd' : 0 < (δ : ℝ) := by exact_mod_cast hd
    have hn' : 0 < (N : ℝ) := by exact_mod_cast hN
    have ev : v = (((δ : ℝ)^2 / N : ℝ) : ℂ) * z + (((δ : ℝ)*β/N : ℝ) : ℂ) := by simp [v]
    rw [ev]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,add_zero]
    exact mul_pos (div_pos (sq_pos_of_pos hd') hn') z.im_pos
  refine ⟨vpos,?_⟩
  let V : ℍ := ⟨v,vpos⟩
  have nv : (ofComplex v : ℍ) = V := ofComplex_apply_of_im_pos vpos
  have nz : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have uz : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have dn : (δ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have n : (N : ℂ) = u * (δ : ℂ) := by exact_mod_cast hn
  have vv : (V : ℂ) * u = (δ : ℂ)*z + β := by
    change ((δ : ℂ)^2 / N * z + (δ : ℂ)*β/N)*u = _
    rw [n]; field_simp
  have b00 : (B 0 0 : ℂ)*δ = N*(A 0 0 : ℂ) := by exact_mod_cast h00
  have b10 : (B 1 0 : ℂ)*δ = A 1 0 := by exact_mod_cast h10
  have b01 : (B 0 0 : ℂ)*β + (B 0 1 : ℂ)*u = N*(A 0 1 : ℂ) := by exact_mod_cast h01
  have b11 : (B 1 0 : ℂ)*β + (B 1 1 : ℂ)*u = A 1 1 := by exact_mod_cast h11
  have top : ((B 0 0 : ℂ)*V + B 0 1)*u = N*((A 0 0 : ℂ)*z + A 0 1) := by
    linear_combination (B 0 0 : ℂ)*vv + (z : ℂ)*b00 + b01
  have bot : ((B 1 0 : ℂ)*V + B 1 1)*u = (A 1 0 : ℂ)*z + A 1 1 := by
    linear_combination (B 1 0 : ℂ)*vv + (z : ℂ)*b10 + b11
  have da := denom_ne_zero (A : GL (Fin 2) ℝ) z
  have db := denom_ne_zero (B : GL (Fin 2) ℝ) V
  change ((A 1 0 : ℂ)*z + A 1 1) ≠ 0 at da
  change ((B 1 0 : ℂ)*V + B 1 1) ≠ 0 at db
  have ab : ((B • V : ℍ) : ℂ) = (N : ℂ)*(A • z : ℍ) := by
    rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
    change ((B 0 0 : ℂ)*V + B 0 1) / ((B 1 0 : ℂ)*V + B 1 1) =
      (N : ℂ) * (((A 0 0 : ℂ)*z + A 0 1) / ((A 1 0 : ℂ)*z + A 1 1))
    rw [← mul_div_assoc,← top,← bot]
    field_simp
  change actualEtaQuotient33 N (A • z : ℍ)^24 = ((δ : ℂ)/N)^12 * discriminant (ofComplex v) / discriminant z
  rw [nv,actualEtaQuotient33,div_pow,← ab]
  change discriminant (B • V) / discriminant (A • z) = _
  rw [delta_transform B,delta_transform A,← bot,n]
  field_simp [discriminant_ne_zero z]

end FinalProof.DiscriminantIdentityR8
