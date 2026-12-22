import Newman.DiscriminantBounds

open scoped BigOperators
open FinalProof.Newman76H FinalProof.Newman76P FinalProof.Newman76Q
namespace FinalProof.Newman76R
set_option maxHeartbeats 8000000

theorem cusp_slash_exponential_growth (N : ℕ) (r : ℕ → ℤ) (k a b c d : ℤ)
    (hR : exponentSum N r = 2*k) (hdet : a*d-b*c=1) :
    ∃ C B Y : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ z : ℂ, 0 < z.im → Y ≤ z.im →
      ‖((c : ℂ)*z+d)^(-k) * etaQuotient N r (((a : ℂ)*z+b)/((c : ℂ)*z+d))‖ ≤ C * Real.exp (B*z.im) := by
  classical
  obtain ⟨g,e,u,hpos,hprod⟩ := cusp_slash_product N r k a b c d hR hdet
  obtain ⟨Y,hY⟩ := discriminant_two_sided
  let f : ℕ → ℂ → ℂ := fun δ z => ((e δ : ℂ)⁻¹)^(12 : ℕ) *
    ModularForm.eta (((g δ : ℂ)*z+u δ)/(e δ : ℂ))^(24 : ℕ)
  have hf : ∀ δ ∈ N.divisors, ∃ C B T : ℝ, 0 < C ∧ 0 ≤ B ∧
      ∀ z : ℂ, 0 < z.im → T ≤ z.im → ‖f δ z ^ r δ‖ ≤ C * Real.exp (B*z.im) := by
    intro δ hδ
    obtain ⟨hg,he,_⟩ := hpos δ hδ
    have hgR : (0 : ℝ) < g δ := by exact_mod_cast hg
    have heR : (0 : ℝ) < e δ := by exact_mod_cast he
    let t : ℝ := (g δ : ℝ)/(e δ : ℝ)
    let A : ℝ := ((e δ : ℝ)⁻¹)^12
    let B : ℝ := 2*Real.pi*t
    have ht : 0 < t := by dsimp [t]; positivity
    have hA : 0 < A := by dsimp [A]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    let T : ℝ := max 0 (Y/t)
    have hb : ∀ z : ℂ, 0 < z.im → T ≤ z.im →
        (A/2)*Real.exp (-B*z.im) ≤ ‖f δ z‖ ∧
        ‖f δ z‖ ≤ (A*3/2)*Real.exp (-B*z.im) := by
      intro z hz hT
      let w : ℂ := ((g δ : ℂ)*z+u δ)/(e δ : ℂ)
      have hwim : w.im = t*z.im := by
        dsimp [w,t]
        rw [Complex.div_im]
        simp [Complex.mul_im, Complex.normSq_apply]
        field_simp [ne_of_gt heR]
      have hw : 0 < w.im := by rw [hwim]; positivity
      have hth : Y ≤ w.im := by
        rw [hwim, mul_comm t]
        exact (div_le_iff₀ ht).mp (le_trans (le_max_right 0 (Y/t)) hT)
      obtain ⟨hl,hu⟩ := hY ⟨w,hw⟩ hth
      change (1/2 : ℝ)*Real.exp (-2*Real.pi*w.im) ≤ ‖ModularForm.eta w ^ (24 : ℕ)‖ at hl
      change ‖ModularForm.eta w ^ (24 : ℕ)‖ ≤ (3/2 : ℝ)*Real.exp (-2*Real.pi*w.im) at hu
      rw [hwim] at hl hu
      have harg : -2*Real.pi*(t*z.im) = -B*z.im := by dsimp [B]; ring
      rw [harg] at hl hu
      have hn : ‖f δ z‖ = A*‖ModularForm.eta w ^ (24 : ℕ)‖ := by
        dsimp [f,A,w]
        rw [norm_mul, norm_pow, norm_inv]
        simp [Complex.norm_intCast, abs_of_pos heR]
      rw [hn]
      constructor
      · calc
          A/2*Real.exp (-B*z.im) = A*((1/2)*Real.exp (-B*z.im)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hl hA.le
      · calc
          _ ≤ A*((3/2)*Real.exp (-B*z.im)) := mul_le_mul_of_nonneg_left hu hA.le
          _ = _ := by ring
    have hbase : ∀ z : ℂ, 0 < z.im → T ≤ z.im →
        ‖f δ z‖ ≤ A*3/2 ∧ ‖(f δ z)⁻¹‖ ≤ (A/2)⁻¹*Real.exp (B*z.im) := by
      intro z hz hT
      obtain ⟨hl,hu⟩ := hb z hz hT
      have hp : 0 < (A/2)*Real.exp (-B*z.im) := by positivity
      constructor
      · have hx : Real.exp (-B*z.im) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hB hz])
        exact hu.trans (by nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ A*3/2)])
      · rw [norm_inv]
        calc
          ‖f δ z‖⁻¹ ≤ ((A/2)*Real.exp (-B*z.im))⁻¹ := by
            exact (inv_le_inv₀ (lt_of_lt_of_le hp hl) hp).2 hl
          _ = _ := by
            rw [mul_inv_rev, ← Real.exp_neg]
            rw [show -(-B*z.im) = B*z.im by ring]
            exact mul_comm _ _
    cases hr : r δ with
    | ofNat n =>
      refine ⟨(A*3/2)^n,0,T,by positivity,le_rfl,?_⟩
      intro z hz hT
      change ‖f δ z ^ n‖ ≤ _
      rw [norm_pow, zero_mul, Real.exp_zero, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbase z hz hT).1 n
    | negSucc n =>
      refine ⟨((A/2)⁻¹)^(n+1),(n+1:ℕ)*B,T,by positivity,by positivity,?_⟩
      intro z hz hT
      rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow, norm_pow]
      calc
        _ ≤ ((A/2)⁻¹*Real.exp (B*z.im))^(n+1) := pow_le_pow_left₀ (norm_nonneg _) (hbase z hz hT).2 _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 1 ; push_cast ; ring
  have hall : ∀ s : Finset ℕ, s ⊆ N.divisors → ∃ C B T : ℝ, 0 < C ∧ 0 ≤ B ∧
      ∀ z : ℂ, 0 < z.im → T ≤ z.im → ‖∏ δ ∈ s, f δ z ^ r δ‖ ≤ C*Real.exp (B*z.im) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1,0,0,by norm_num,le_rfl,?_⟩
      intro z hz hT
      simp
    | insert x s hx ih =>
      intro hs
      obtain ⟨C₁,B₁,T₁,hC₁,hB₁,h₁⟩ := hf x (hs (Finset.mem_insert_self x s))
      obtain ⟨C₂,B₂,T₂,hC₂,hB₂,h₂⟩ := ih (fun j hj => hs (Finset.mem_insert_of_mem hj))
      refine ⟨C₁*C₂,B₁+B₂,max T₁ T₂,by positivity,by positivity,?_⟩
      intro z hz hT
      rw [Finset.prod_insert hx,norm_mul]
      calc
        _ ≤ (C₁*Real.exp (B₁*z.im))*(C₂*Real.exp (B₂*z.im)) :=
          mul_le_mul (h₁ z hz (le_trans (le_max_left _ _) hT)) (h₂ z hz (le_trans (le_max_right _ _) hT)) (norm_nonneg _) (by positivity)
        _ = _ := by rw [add_mul, Real.exp_add]; ring
  obtain ⟨C,B,T,hC,hB,h⟩ := hall N.divisors (Finset.Subset.refl _)
  refine ⟨1+C,B,T,by positivity,hB,?_⟩
  intro z hz hT
  let G : ℂ := ((c : ℂ)*z+d)^(-k) * etaQuotient N r (((a : ℂ)*z+b)/((c : ℂ)*z+d))
  have hp : ‖G‖^24 ≤ C*Real.exp (B*z.im) := by
    rw [← norm_pow]
    change ‖G^(24:ℕ)‖ ≤ _
    rw [show G^(24:ℕ) = ∏ δ ∈ N.divisors, f δ z ^ r δ from hprod z hz]
    exact h z hz hT
  have hlin : ‖G‖ ≤ 1+‖G‖^24 := by
    by_cases hsmall : ‖G‖ ≤ 1
    · linarith [pow_nonneg (norm_nonneg G) 24]
    · have hh : (1:ℝ) ≤ ‖G‖ := le_of_lt (lt_of_not_ge hsmall)
      have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hh 23
      rw [one_pow] at hh'
      rw [show (24:ℕ)=23+1 by decide, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hh' (norm_nonneg G)]
  have hexp : 1 ≤ Real.exp (B*z.im) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hB hz.le)
  change ‖G‖ ≤ _
  nlinarith [hlin, hp, hexp]

end FinalProof.Newman76R
