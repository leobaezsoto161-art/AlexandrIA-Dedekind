import Newman.CuspSlash

open scoped BigOperators
open FinalProof.Newman76H FinalProof.Newman76N FinalProof.Newman76O
namespace FinalProof.Newman76P
set_option maxHeartbeats 6000000

theorem cusp_slash_product (N : ℕ) (r : ℕ → ℤ) (k a b c d : ℤ)
    (hR : exponentSum N r = 2*k) (hdet : a*d-b*c=1) :
    ∃ g e u : ℕ → ℤ,
      (∀ δ ∈ N.divisors, 0 < g δ ∧ 0 < e δ ∧ g δ * e δ = (δ : ℤ)) ∧
      ∀ z : ℂ, 0 < z.im →
      ((((c : ℂ)*z+d)^(-k)) * etaQuotient N r (((a : ℂ)*z+b)/((c : ℂ)*z+d)))^(24 : ℕ) =
        ∏ δ ∈ N.divisors, (((e δ : ℂ)⁻¹)^(12 : ℕ) *
          ModularForm.eta (((g δ : ℂ)*z+u δ)/(e δ : ℂ))^(24 : ℕ)) ^ r δ := by
  classical
  have hwit : ∀ δ : ℕ, ∃ g e u : ℤ, δ ∈ N.divisors →
      0 < g ∧ 0 < e ∧ g*e=(δ : ℤ) ∧ ∀ z : ℂ, 0 < z.im →
      ModularForm.eta ((δ : ℂ)*(((a : ℂ)*z+b)/((c : ℂ)*z+d)))^(24 : ℕ) =
        (((c : ℂ)*z+d)/(e : ℂ))^(12 : ℕ) *
          ModularForm.eta (((g : ℂ)*z+u)/(e : ℂ))^(24 : ℕ) := by
    intro δ
    by_cases hδ : δ ∈ N.divisors
    · have hp : 0 < δ := Nat.pos_of_ne_zero (by
        intro hh
        subst δ
        simp at hδ)
      obtain ⟨g,e,u,hg,he,hge,h⟩ := scaled_delta_normalized (δ : ℤ) a b c d (by exact_mod_cast hp) hdet
      exact ⟨g,e,u,fun _ => ⟨hg,he,hge,h⟩⟩
    · exact ⟨1,1,0,fun hh => (hδ hh).elim⟩
  choose g e u h using hwit
  refine ⟨g,e,u,?_,?_⟩
  · intro δ hδ
    exact ⟨(h δ hδ).1,(h δ hδ).2.1,(h δ hδ).2.2.1⟩
  intro z hz
  let J : ℂ := (c : ℂ)*z+d
  let w : ℂ := ((a : ℂ)*z+b)/J
  have hJ : J ≠ 0 := by
    intro hzero
    have hi := congrArg Complex.im hzero
    have hr := congrArg Complex.re hzero
    have hc : c = 0 := by
      simp [J, Complex.mul_im] at hi
      exact hi.resolve_right (ne_of_gt hz)
    have hdR : (d : ℝ) = 0 := by simpa [J,hc] using hr
    have hd : d = 0 := by exact_mod_cast hdR
    simp [hc,hd] at hdet
  let B : ℕ → ℂ := fun δ => ((e δ : ℂ)⁻¹)^(12 : ℕ) * ModularForm.eta (((g δ : ℂ)*z+u δ)/(e δ : ℂ))^(24 : ℕ)
  have hf : ∀ δ ∈ N.divisors,
      (ModularForm.eta ((δ : ℂ)*w)^(24 : ℕ))^r δ = (J^(12 : ℕ))^r δ * (B δ)^r δ := by
    intro δ hδ
    have hh := (h δ hδ).2.2.2 z hz
    change ModularForm.eta ((δ : ℂ)*w)^(24 : ℕ) = (J/(e δ : ℂ))^(12 : ℕ) * ModularForm.eta (((g δ : ℂ)*z+u δ)/(e δ : ℂ))^(24 : ℕ) at hh
    rw [hh, div_eq_mul_inv, mul_pow, mul_assoc, mul_zpow]
  have hp : ∀ s : Finset ℕ, (∏ δ ∈ s, (J^(12 : ℕ))^r δ) = (J^(12 : ℕ))^(∑ δ ∈ s, r δ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ (pow_ne_zero _ hJ)]
  have hsum : (∑ δ ∈ N.divisors, r δ) = 2*k := hR
  change (J^(-k) * etaQuotient N r w)^(24 : ℕ) = ∏ δ ∈ N.divisors, B δ ^ r δ
  rw [mul_pow, eta_quotient_pow24, Finset.prod_congr rfl hf, Finset.prod_mul_distrib, hp, hsum]
  have hcancel : (J^(-k))^(24 : ℕ) * (J^(12 : ℕ))^(2*k) = 1 := by
    change (J^(-k))^(24 : ℤ) * (J^(12 : ℤ))^(2*k) = 1
    rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ hJ]
    have hzero : -k * 24 + 12 * (2*k) = 0 := by ring
    rw [hzero, zpow_zero]
  rw [← mul_assoc, hcancel, one_mul]

end FinalProof.Newman76P
