import Newman.CuspReduction

open scoped BigOperators
open FinalProof.Newman76H FinalProof.Newman76N
namespace FinalProof.Newman76O
set_option maxHeartbeats 4000000

/-- One scaled factor after cancellation of the original automorphy factor. -/
theorem scaled_delta_normalized (δ a b c d : ℤ)
    (hδ : 0 < δ) (hdet : a*d-b*c=1) :
    ∃ g e u : ℤ, 0 < g ∧ 0 < e ∧ g*e=δ ∧
      ∀ z : ℂ, 0 < z.im →
      ModularForm.eta ((δ : ℂ)*(((a : ℂ)*z+b)/((c : ℂ)*z+d)))^(24 : ℕ) =
        (((c : ℂ)*z+d)/(e : ℂ))^(12 : ℕ) *
          ModularForm.eta (((g : ℂ)*z+u)/(e : ℂ))^(24 : ℕ) := by
  obtain ⟨g,e,u,A,B,C,D,hg,he,hge,hS,ha,hc,hb,hd⟩ :=
    scaled_cusp_factorization δ a b c d hδ hdet
  refine ⟨g,e,u,hg,he,hge,?_⟩
  intro z hz
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt he)
  let w : ℂ := ((g : ℂ)*z+u)/(e : ℂ)
  have hw : 0 < w.im := by
    have hgR : (0 : ℝ) < g := by exact_mod_cast hg
    have heR : (0 : ℝ) < e := by exact_mod_cast he
    dsimp [w]
    rw [Complex.div_im]
    simp [Complex.mul_im, Complex.normSq_apply]
    positivity
  have haC : (δ : ℂ)*a = (A : ℂ)*g := by exact_mod_cast ha
  have hbC : (δ : ℂ)*b = (A : ℂ)*u+(B : ℂ)*e := by exact_mod_cast hb
  have hcC : (c : ℂ) = (C : ℂ)*g := by exact_mod_cast hc
  have hdC : (d : ℂ) = (C : ℂ)*u+(D : ℂ)*e := by exact_mod_cast hd
  have hden : (C : ℂ)*w+D = ((c : ℂ)*z+d)/(e : ℂ) := by
    dsimp [w]
    field_simp [heC]
    rw [hcC,hdC]
    ring
  have hnum : (A : ℂ)*w+B = ((δ : ℂ)*((a : ℂ)*z+b))/(e : ℂ) := by
    dsimp [w]
    field_simp [heC]
    linear_combination -z*haC-hbC
  have harg : ((A : ℂ)*w+B)/((C : ℂ)*w+D) =
      (δ : ℂ)*(((a : ℂ)*z+b)/((c : ℂ)*z+d)) := by
    rw [hnum,hden,div_div_div_cancel_right₀ heC, mul_div_assoc]
  have ht := (delta_matrix_transform A B C D hS w hw).2
  rw [harg,hden] at ht
  exact ht

end FinalProof.Newman76O
