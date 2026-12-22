import Newman.CuspGrowth
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Tactic

open Filter Complex Function
open scoped Topology BigOperators
open FinalProof.Newman76H FinalProof.Newman76L
namespace FinalProof.Newman76S
set_option maxHeartbeats 8000000

noncomputable def slash (N : ℕ) (r : ℕ → ℤ) (k a b c d : ℤ) (z : ℂ) : ℂ :=
  ((c : ℂ)*z+(d : ℂ))^(-k) * etaQuotient N r
    (((a : ℂ)*z+(b : ℂ))/((c : ℂ)*z+(d : ℂ)))

theorem cusp_period (N : ℕ) [NeZero N] (r : ℕ → ℤ) (k a b c d : ℤ)
    (hN : 0 < N) (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r)
    (hR : exponentSum N r = 2*k) (hdet : a*d-b*c=1) :
    ∀ z : ℂ, 0 < z.im → slash N r k a b c d (z+(N : ℂ)) = slash N r k a b c d z := by
  intro z hz
  let n : ℤ := N
  let A : ℤ := 1-a*c*n
  let B : ℤ := a*a*n
  let C : ℤ := -c*c*n
  let D : ℤ := 1+a*c*n
  have hd' : A*D-B*C=1 := by dsimp [A,B,C,D]; ring
  have hc' : (N : ℤ) ∣ C := ⟨-c*c, by dsimp [C,n]; ring⟩
  have hD : (D : ZMod N) = 1 := by simp [D,n]
  let J : ℂ := (c : ℂ)*z+(d : ℂ)
  let J' : ℂ := (c : ℂ)*(z+(N : ℂ))+(d : ℂ)
  let V : ℂ := (a : ℂ)*z+(b : ℂ)
  let V' : ℂ := (a : ℂ)*(z+(N : ℂ))+(b : ℂ)
  have hz' : 0 < (z+(N : ℂ)).im := by simpa using hz
  have hne : ∀ w : ℂ, 0 < w.im → (c : ℂ)*w+(d : ℂ) ≠ 0 := by
    intro w hw h
    have hi := congrArg Complex.im h
    have hc : c = 0 := by
      simp [Complex.mul_im] at hi
      exact hi.resolve_right (ne_of_gt hw)
    have hd : d = 0 := by
      have hdC : (d : ℂ) = 0 := by simpa [hc] using h
      exact_mod_cast hdC
    simp [hc,hd] at hdet
  have hJ : J ≠ 0 := hne z hz
  have hJ' : J' ≠ 0 := hne _ hz'
  have hdetC : (a : ℂ)*(d : ℂ)-(b : ℂ)*(c : ℂ)=1 := by exact_mod_cast hdet
  have hnum : (A : ℂ)*V+(B : ℂ)*J=V' := by
    dsimp [A,B,V,J,V',n]; push_cast
    linear_combination ((a : ℂ)*(N : ℂ))*hdetC
  have hden : (C : ℂ)*V+(D : ℂ)*J=J' := by
    dsimp [C,D,V,J,J',n]; push_cast
    linear_combination ((c : ℂ)*(N : ℂ))*hdetC
  have h1 : (A : ℂ)*(V/J)+(B : ℂ)=V'/J := by
    calc
      _ = ((A : ℂ)*V+(B : ℂ)*J)/J := by field_simp
      _ = _ := by rw [hnum]
  have h2 : (C : ℂ)*(V/J)+(D : ℂ)=J'/J := by
    calc
      _ = ((C : ℂ)*V+(D : ℂ)*J)/J := by field_simp
      _ = _ := by rw [hden]
  have hact : ((A : ℂ)*(V/J)+(B : ℂ))/((C : ℂ)*(V/J)+(D : ℂ))=V'/J' := by
    rw [h1,h2]; field_simp
  have hw : 0 < (V/J).im := (FinalProof.Newman76N.delta_matrix_transform a b c d hdet z hz).1
  have hf := (bundled_transform N r k hN hA hB hR A B C D hc' hd' (V/J) hw).2
  rw [hact,h2,hD,map_one,Int.cast_one,one_mul] at hf
  change J'^(-k)*etaQuotient N r (V'/J')=J^(-k)*etaQuotient N r (V/J)
  rw [hf,div_zpow]
  calc
    _ = (J'^(-k)*J'^k)*(J^k)⁻¹*etaQuotient N r (V/J) := by ring
    _ = _ := by rw [← zpow_add₀ hJ', neg_add_cancel,zpow_zero,one_mul,zpow_neg]

-- Local finite-pole extension, using the actual certified growth bound.
theorem cusp_finite_pole (N : ℕ) [NeZero N] (r : ℕ → ℤ) (k a b c d : ℤ)
    (hN : 0 < N) (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r)
    (hR : exponentSum N r = 2*k) (hdet : a*d-b*c=1) :
    ∃ m : ℕ, ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      ∀ z : ℂ, 0 < z.im →
        H (Function.Periodic.qParam (N : ℝ) z) =
          Function.Periodic.qParam (N : ℝ) z ^ m * slash N r k a b c d z := by
  let h : ℝ := N
  have hh : 0 < h := by
    change 0 < (N : ℝ)
    exact_mod_cast hN
  obtain ⟨K,L,Y,hK,hL,hgrowth⟩ := FinalProof.Newman76R.cusp_slash_exponential_growth N r k a b c d hR hdet
  obtain ⟨m,hm⟩ := exists_nat_gt (L*h/(2*Real.pi))
  have hm' : L*h < (m : ℝ)*(2*Real.pi) := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hm
  let f : ℂ → ℂ := fun z => if 0 < z.im then Function.Periodic.qParam h z ^ m * slash N r k a b c d z else 0
  have hqper : Function.Periodic (Function.Periodic.qParam h) (h : ℂ) := by
    intro z
    unfold Function.Periodic.qParam
    have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [show (2:ℂ)*Real.pi*I*(z+(h:ℂ))/(h:ℂ) = 2*Real.pi*I*z/(h:ℂ)+2*Real.pi*I by field_simp,
      Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  have hp : Function.Periodic f (h : ℂ) := by
    intro z
    have hi : (z+(h:ℂ)).im=z.im := by simp
    change (if 0 < (z+(h:ℂ)).im then _ else 0) = (if 0 < z.im then _ else 0)
    simp only [hi]
    split_ifs with hz
    · rw [hqper z]
      have hs := cusp_period N r k a b c d hN hA hB hR hdet z hz
      simpa [h] using congrArg (fun x : ℂ => Function.Periodic.qParam h z ^ m*x) hs
    · rfl
  have hdif : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (slash N r k a b c d) z := by
    intro z hz
    let J : ℂ → ℂ := fun w => (c : ℂ)*w+(d : ℂ)
    let V : ℂ → ℂ := fun w => (a : ℂ)*w+(b : ℂ)
    have hj : J z ≠ 0 := by
      intro he
      have hi := congrArg Complex.im he
      have hc : c = 0 := by
        simp [J,Complex.mul_im] at hi
        exact hi.resolve_right (ne_of_gt hz)
      have hd : d=0 := by
        have hdC : (d : ℂ) = 0 := by simpa [J,hc] using he
        exact_mod_cast hdC
      simp [hc,hd] at hdet
    have hJ : DifferentiableAt ℂ J z := by dsimp [J]; fun_prop
    have hV : DifferentiableAt ℂ V z := by dsimp [V]; fun_prop
    have hw : V z / J z ∈ UpperHalfPlane.upperHalfPlaneSet :=
      (FinalProof.Newman76N.delta_matrix_transform a b c d hdet z hz).1
    have he := (FinalProof.Newman76M.eta_quotient_holomorphic N r).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)
    have hcomp := he.comp z (hV.div hJ hj)
    exact (hJ.zpow (Or.inl hj)).mul hcomp
  have hfhol : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z := by
    intro z hz
    have he : ∀ᶠ w in 𝓝 z, 0 < w.im :=
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
    have hEq : f =ᶠ[𝓝 z] (fun w => Function.Periodic.qParam h w ^ m * slash N r k a b c d w) := by
      filter_upwards [he] with w hw; simp [f,hw]
    have hq : DifferentiableAt ℂ (Function.Periodic.qParam h) z :=
      Function.Periodic.differentiable_qParam z
    exact ((hq.pow m).mul (hdif z hz)).congr_of_eventuallyEq hEq
  have hhol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ f z := by
    exact eventually_of_mem (preimage_mem_comap (Ioi_mem_atTop 0)) hfhol
  have hbd : BoundedAtFilter (comap Complex.im atTop) f := by
    apply Asymptotics.IsBigO.of_bound K
    refine eventually_of_mem (preimage_mem_comap (Ici_mem_atTop (max 1 Y))) ?_
    intro z hz
    change max 1 Y ≤ z.im at hz
    have hzpos : 0 < z.im := by linarith [le_max_left (1:ℝ) Y]
    have hy : Y ≤ z.im := le_trans (le_max_right _ _) hz
    have hg := hgrowth z hzpos hy
    have hex : (m:ℝ)*(-2*Real.pi*z.im/h)+L*z.im ≤ 0 := by
      have hh' : 0 ≤ ((m:ℝ)*(2*Real.pi)-L*h)*z.im :=
        mul_nonneg (sub_nonneg.mpr hm'.le) hzpos.le
      apply nonpos_of_mul_nonpos_right _ hh
      calc
        _ = -(((m:ℝ)*(2*Real.pi)-L*h)*z.im) := by field_simp ; ring
        _ ≤ 0 := neg_nonpos.mpr hh'
    have hnorm : ‖f z‖ ≤ K := by
      rw [show f z = Function.Periodic.qParam h z ^ m * slash N r k a b c d z by simp [f,hzpos], norm_mul,norm_pow,Function.Periodic.norm_qParam]
      calc
        _ ≤ Real.exp (-2*Real.pi*z.im/h)^m * (K*Real.exp (L*z.im)) := by
          apply mul_le_mul_of_nonneg_left hg; positivity
        _ = K*Real.exp ((m:ℝ)*(-2*Real.pi*z.im/h)+L*z.im) := by
          rw [← Real.exp_nat_mul,Real.exp_add]; ring
        _ ≤ K := by
          have hle : Real.exp ((m:ℝ)*(-2*Real.pi*z.im/h)+L*z.im) ≤ 1 := by
            simpa using Real.exp_le_exp.mpr hex
          simpa using mul_le_mul_of_nonneg_left hle hK.le
    simpa using hnorm
  have hzero := Function.Periodic.differentiableAt_cuspFunction_zero hh hp hhol hbd
  have hball : DifferentiableOn ℂ (Function.Periodic.cuspFunction h f) (Metric.ball 0 1) := by
    intro q hq
    apply DifferentiableAt.differentiableWithinAt
    by_cases hq0 : q = 0
    · simpa [hq0] using hzero
    · have hqn : ‖q‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hq
      have hqi : 0 < (Function.Periodic.invQParam h q).im := by
        rw [Function.Periodic.im_invQParam]
        exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr hh) (by positivity))
          (Real.log_neg (norm_pos_iff.mpr hq0) hqn)
      rw [← Function.Periodic.qParam_right_inv hh.ne' hq0]
      exact Function.Periodic.differentiableAt_cuspFunction hh.ne' hp (hfhol _ hqi)
  have ha : AnalyticAt ℂ (Function.Periodic.cuspFunction h f) 0 :=
    hball.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)
  refine ⟨m,Function.Periodic.cuspFunction h f,ha, ?_⟩
  intro z hz
  rw [Function.Periodic.eq_cuspFunction hh.ne' hp]
  simp [f,hz,h]
end FinalProof.Newman76S
