import Newman.Lemma51Assembly
import Mathlib.Tactic
open Filter Complex Function
open scoped Topology BigOperators
open FinalProof.Newman76H FinalProof.Newman76S
namespace FinalProof.Test77B
set_option maxHeartbeats 8000000

theorem principal_cusp_period (N : ℕ) (r : ℕ → ℤ) (a b c d : ℤ) (w : ℕ)
    (hdet : a*d-b*c=1) (hdiv : (N : ℤ) ∣ c*c*(w : ℤ))
    (hinv : ∀ (A B C D : ℤ), (N : ℤ) ∣ C → A*D-B*C=1 → ∀ z : ℂ, 0 < z.im →
      etaQuotient N r (((A : ℂ)*z+B)/((C : ℂ)*z+D)) = etaQuotient N r z) :
    ∀ z : ℂ, 0 < z.im → slash N r 0 a b c d (z+(w : ℂ)) = slash N r 0 a b c d z := by
  intro z hz
  let n : ℤ := w
  let A : ℤ := 1-a*c*n
  let B : ℤ := a*a*n
  let C : ℤ := -c*c*n
  let D : ℤ := 1+a*c*n
  have hd' : A*D-B*C=1 := by dsimp [A,B,C,D]; ring
  have hc' : (N : ℤ) ∣ C := by
    obtain ⟨v,hv⟩ := hdiv
    refine ⟨-v, ?_⟩
    dsimp [C,n]
    linear_combination -hv
  let J : ℂ := (c : ℂ)*z+(d : ℂ)
  let J' : ℂ := (c : ℂ)*(z+(w : ℂ))+(d : ℂ)
  let V : ℂ := (a : ℂ)*z+(b : ℂ)
  let V' : ℂ := (a : ℂ)*(z+(w : ℂ))+(b : ℂ)
  have hz' : 0 < (z+(w : ℂ)).im := by simpa using hz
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
    linear_combination ((a : ℂ)*(w : ℂ))*hdetC
  have hden : (C : ℂ)*V+(D : ℂ)*J=J' := by
    dsimp [C,D,V,J,J',n]; push_cast
    linear_combination ((c : ℂ)*(w : ℂ))*hdetC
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
  have hf := hinv A B C D hc' hd' (V/J) hw
  rw [hact] at hf
  change J'^(-(0 : ℤ))*etaQuotient N r (V'/J')=J^(-(0 : ℤ))*etaQuotient N r (V/J)
  rw [neg_zero, zpow_zero, zpow_zero, one_mul, one_mul]
  exact hf

theorem cusp_finite_pole_at_period (N : ℕ) (r : ℕ → ℤ) (k a b c d : ℤ)
    (w : ℕ) (hw : 0 < w) (hR : exponentSum N r = 2*k) (hdet : a*d-b*c=1)
    (hperiod : ∀ z : ℂ, 0 < z.im → slash N r k a b c d (z+(w : ℂ)) = slash N r k a b c d z) :
    ∃ m : ℕ, ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      ∀ z : ℂ, 0 < z.im →
        H (Function.Periodic.qParam (w : ℝ) z) =
          Function.Periodic.qParam (w : ℝ) z ^ m * slash N r k a b c d z := by
  let h : ℝ := w
  have hh : 0 < h := by
    change 0 < (w : ℝ)
    exact_mod_cast hw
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
      have hs := hperiod z hz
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

/-- Explicit invariant, holomorphic, nonvanishing eta ratio with finite cusp poles. -/
theorem paperI_lemma_5_1_actual_width (m : ℕ) (hm : 1 < m) (ho : Odd m)
    (hc6 : Nat.Coprime m 6) :
    let N := m^4
    let f : ℂ → ℂ := fun z => ModularForm.eta ((N : ℂ)*z) / ModularForm.eta z
    AnalyticOnNhd ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
    (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, f z ≠ 0) ∧
    (∀ (a b c d : ℤ), (N : ℤ) ∣ c → a*d-b*c=1 → ∀ z : ℂ, 0 < z.im →
      f (((a : ℂ)*z+b)/((c : ℂ)*z+d)) = f z) ∧
    (∀ (a b c d : ℤ), a*d-b*c=1 →
      let w := N / Nat.gcd N (c*c).natAbs
      0 < w ∧ (N : ℤ) ∣ c*c*(w : ℤ) ∧ ∃ j : ℕ, ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H 0 ∧ ∀ z : ℂ, 0 < z.im →
        H (Function.Periodic.qParam (w : ℝ) z) =
          Function.Periodic.qParam (w : ℝ) z ^ j * f (((a : ℂ)*z+b)/((c : ℂ)*z+d))) := by
  classical
  dsimp only
  let N : ℕ := m^4
  change AnalyticOnNhd ℂ (fun z => ModularForm.eta ((N : ℂ)*z) / ModularForm.eta z) _ ∧ _
  have hN : 1 < N := by
    change 1 < m^4
    first
    | exact Nat.one_lt_pow (by decide) hm
  have hn0 : N ≠ 0 := by omega
  have hn1 : N ≠ 1 := by omega
  have h3 : m % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ m := Nat.dvd_of_mod_eq_zero h
    have hd' : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd hd (by norm_num)
    rw [hc6.gcd_eq_one] at hd'
    norm_num at hd'
  have h2 : m % 2 = 1 := by
    obtain ⟨v,hv⟩ := ho
    omega
  have hmod : N % 24 = 1 := by
    change m^4 % 24 = 1
    rw [Nat.pow_mod]
    have hb : m % 24 < 24 := Nat.mod_lt _ (by norm_num)
    have hh2 : (m % 24) % 2 = 1 := by omega
    have hh3 : (m % 24) % 3 ≠ 0 := by omega
    generalize he : m % 24 = t at hb hh2 hh3 ⊢
    interval_cases t <;> norm_num at *
  have hcong : (24 : ℤ) ∣ (N : ℤ)-1 := by
    refine ⟨(N / 24 : ℕ), ?_⟩
    have hd := Nat.mod_add_div N 24
    omega
  let r : ℕ → ℤ := fun δ => if δ = 1 then -1 else if δ = N then 1 else 0
  let S : Finset ℕ := {1,N}
  have hsub : S ⊆ N.divisors := by
    intro δ hδ
    simp [S] at hδ
    rcases hδ with h | h
    · subst δ; exact Nat.mem_divisors.mpr ⟨one_dvd N, hn0⟩
    · subst δ; exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
  have hout : ∀ δ ∈ N.divisors, δ ∉ S → r δ = 0 := by
    intro δ hδ hnot
    have hh : δ ≠ 1 ∧ δ ≠ N := by simpa [S] using hnot
    simp [r,hh.1,hh.2]
  have hsum (v : ℕ → ℤ) : (∑ δ ∈ N.divisors, v δ * r δ) = -v 1 + v N := by
    calc
      _ = ∑ δ ∈ S, v δ * r δ := (Finset.sum_subset hsub (by intro δ hδ hh; rw [hout δ hδ hh, mul_zero])).symm
      _ = _ := by simp [S,r,hn1,Ne.symm hn1]
  have hR : exponentSum N r = 2*(0 : ℤ) := by
    have h := hsum (fun _ => 1)
    simpa [exponentSum] using h
  have hA : 24 ∣ firstSum N r := by
    have h := hsum (fun δ => (δ : ℤ))
    have he : firstSum N r = (N : ℤ)-1 := by
      simpa [firstSum, mul_comm, sub_eq_add_neg, add_comm] using h
    rw [he]; exact hcong
  have hB : 24 ∣ secondSum N r := by
    have h := hsum (fun δ => ((N / δ : ℕ) : ℤ))
    have he : secondSum N r = 1-(N : ℤ) := by
      first
      | simpa [secondSum, hn0, Nat.div_self (Nat.pos_of_ne_zero hn0), mul_comm, sub_eq_add_neg, add_comm] using h
    rw [he]
    obtain ⟨v,hv⟩ := hcong
    exact ⟨-v, by linarith⟩
  have hprod {K : Type} [CommGroupWithZero K] (v : ℕ → K) :
      (∏ δ ∈ N.divisors, v δ ^ r δ) = (v 1)⁻¹ * v N := by
    calc
      _ = ∏ δ ∈ S, v δ ^ r δ := (Finset.prod_subset hsub (by intro δ hδ hh; rw [hout δ hδ hh,zpow_zero])).symm
      _ = _ := by simp [S,r,hn1,Ne.symm hn1]
  have hs : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ)^r δ) := by
    rw [hprod (fun δ => (δ : ℚ))]
    refine ⟨(m : ℚ)^2, ?_⟩
    norm_num [N, Nat.cast_pow] ; ring
  have hf : etaQuotient N r = fun z => ModularForm.eta ((N : ℂ)*z) / ModularForm.eta z := by
    funext z
    unfold etaQuotient
    rw [hprod (fun δ => ModularForm.eta ((δ : ℂ)*z))]
    simp [div_eq_mul_inv, mul_comm]
  obtain ⟨χ,ha,hne,hΓ0,hΓ1,hchar,hclass,hcusp,hprincipal,hinv⟩ :=
    FinalProof.Newman76T.paperI_theorem_1_8 N r 0 hN hA hB hR
  rw [hf] at ha hne
  refine ⟨ha,hne,?_,?_⟩
  · intro a b c d hc hd z hz
    have h := hinv rfl hs a b c d hc hd z hz
    rw [hf] at h
    exact h
  · intro a b c d hd
    let g := Nat.gcd N (c*c).natAbs
    let w := N / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega : 0 < N)
    have hgN : g ∣ N := Nat.gcd_dvd_left _ _
    have hgc : g ∣ (c*c).natAbs := Nat.gcd_dvd_right _ _
    have hgw : w*g = N := Nat.div_mul_cancel hgN
    have hw : 0 < w := by
      apply Nat.pos_of_ne_zero
      intro he
      have hzN : 0 = N := by simpa only [he, zero_mul] using hgw
      exact hn0 hzN.symm
    obtain ⟨v,hv⟩ := hgc
    have habs : ((c*c).natAbs : ℤ) = c*c := Int.natAbs_of_nonneg (mul_self_nonneg c)
    have hvZ : c*c = (g : ℤ)*(v : ℤ) := by
      rw [← habs, hv, Nat.cast_mul]
    have hgwZ : (w : ℤ)*(g : ℤ) = (N : ℤ) := by exact_mod_cast hgw
    have hdiv : (N : ℤ) ∣ c*c*(w : ℤ) := by
      refine ⟨(v : ℤ), ?_⟩
      rw [hvZ, ← hgwZ]
      ring
    have hp := principal_cusp_period N r a b c d w hd hdiv (hinv rfl hs)
    obtain ⟨j,H,hH,hj⟩ := cusp_finite_pole_at_period N r 0 a b c d w hw hR hd hp
    refine ⟨hw,hdiv,j,H,hH,?_⟩
    intro z hz
    change H (Function.Periodic.qParam (w : ℝ) z) =
      Function.Periodic.qParam (w : ℝ) z ^ j *
        (ModularForm.eta ((N : ℂ) * (((a : ℂ)*z+b)/((c : ℂ)*z+d))) /
          ModularForm.eta (((a : ℂ)*z+b)/((c : ℂ)*z+d)))
    rw [hj z hz]
    unfold slash
    rw [neg_zero, zpow_zero, one_mul, hf]

end FinalProof.Test77B
