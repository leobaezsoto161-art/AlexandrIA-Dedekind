import Newman.Holomorphy
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

open scoped BigOperators
open FinalProof.Newman76H FinalProof.Newman76K
namespace FinalProof.Newman76N
set_option maxHeartbeats 4000000

/-- Integral triangular reduction of a scaled cusp matrix, including c=0
    and arbitrary signs. The two diagonal entries are strictly positive. -/
theorem scaled_cusp_factorization (δ a b c d : ℤ)
    (hδ : 0 < δ) (hdet : a*d-b*c=1) :
    ∃ g e u A B C D : ℤ, 0 < g ∧ 0 < e ∧ g*e=δ ∧
      A*D-B*C=1 ∧ δ*a=A*g ∧ c=C*g ∧
      δ*b=A*u+B*e ∧ d=C*u+D*e := by
  let x : ℤ := δ*a
  let y : ℤ := δ*b
  let g : ℤ := (x.gcd c : ℤ)
  have hM : x*d-y*c=δ := by
    dsimp [x,y]
    linear_combination δ*hdet
  obtain ⟨A,hA⟩ := Int.gcd_dvd_left x c
  obtain ⟨C,hC⟩ := Int.gcd_dvd_right x c
  change x=g*A at hA
  change c=g*C at hC
  have hg0 : 0 ≤ g := by dsimp [g]; positivity
  have hg : 0 < g := by
    by_contra h
    have hz : g=0 := by omega
    rw [hz,zero_mul] at hA hC
    rw [hA,hC] at hM
    simp at hM
    omega
  let D : ℤ := x.gcdA c
  let B : ℤ := -(x.gcdB c)
  have hBez : g=x*D-c*B := by
    calc
      g = x*x.gcdA c+c*x.gcdB c := Int.gcd_eq_gcd_ab x c
      _ = x*D-c*B := by dsimp [D,B]; ring
  have hS : A*D-B*C=1 := by
    apply mul_left_cancel₀ (ne_of_gt hg)
    calc
      g*(A*D-B*C) = (g*A)*D-(g*C)*B := by ring
      _ = x*D-c*B := by rw [← hA,← hC]
      _ = g := hBez.symm
      _ = g*1 := by ring
  let e : ℤ := A*d-C*y
  let u : ℤ := D*y-B*d
  have hge : g*e=δ := by
    calc
      g*e = (g*A)*d-y*(g*C) := by dsimp [e]; ring
      _ = x*d-y*c := by rw [← hA,← hC]
      _ = δ := hM
  have he : 0 < e := by
    by_contra h
    have hle : e ≤ 0 := le_of_not_gt h
    have hn := mul_nonpos_of_nonneg_of_nonpos hg.le hle
    omega
  refine ⟨g,e,u,A,B,C,D,hg,he,hge,hS,?_,?_,?_,?_⟩
  · calc
      δ*a = g*A := hA
      _ = A*g := by ring
  · rw [hC]; ring
  · change y=A*u+B*e
    calc
      y = (A*D-B*C)*y := by rw [hS,one_mul]
      _ = A*u+B*e := by dsimp [u,e]; ring
  · calc
      d = (A*D-B*C)*d := by rw [hS,one_mul]
      _ = C*u+D*e := by dsimp [u,e]; ring

/-- Exact 24th-power identity, using the same eta quotient as 76-M. -/
theorem eta_quotient_pow24 (N : ℕ) (r : ℕ → ℤ) (z : ℂ) :
    (etaQuotient N r z)^ (24 : ℕ) =
      ∏ δ ∈ N.divisors, (ModularForm.eta ((δ : ℂ)*z)^(24 : ℕ))^r δ := by
  classical
  unfold etaQuotient
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro δ hδ
  let v := ModularForm.eta ((δ : ℂ)*z)
  change (v^r δ)^(24 : ℕ)=(v^(24 : ℕ))^r δ
  calc
    (v^r δ)^(24 : ℕ) = (v^r δ)^(24 : ℤ) := by rfl
    _ = v^(r δ * (24 : ℤ)) := by rw [zpow_mul]
    _ = v^((24 : ℤ)*r δ) := by rw [mul_comm (r δ) (24 : ℤ)]
    _ = (v^(24 : ℤ))^r δ := by rw [zpow_mul]
    _ = (v^(24 : ℕ))^r δ := by rfl

/-- The power of eta is the genuine discriminant, so the arbitrary SL2
    transformation is obtained from the certified level-one eta quotient. -/
theorem delta_matrix_transform (a b c d : ℤ) (hdet : a*d-b*c=1)
    (z : ℂ) (hz : 0 < z.im) :
    0 < (((a : ℂ)*z+(b : ℂ))/((c : ℂ)*z+(d : ℂ))).im ∧
    ModularForm.eta (((a : ℂ)*z+(b : ℂ))/((c : ℂ)*z+(d : ℂ)))^(24 : ℕ) =
      ((c : ℂ)*z+(d : ℂ))^(12 : ℕ)*ModularForm.eta z^(24 : ℕ) := by
  let r : ℕ → ℤ := fun _ => 24
  have hA : 24 ∣ firstSum 1 r := by norm_num [firstSum,r]
  have hB : 24 ∣ secondSum 1 r := by norm_num [secondSum,r]
  have hR : exponentSum 1 r = 2*(12 : ℤ) := by norm_num [exponentSum,r]
  have hχ : signedCharacter 1 r 12 d = 1 := by
    calc
      signedCharacter 1 r 12 d = signedCharacter 1 r 12 1 := by
        simp [signedCharacter,residue]
      _ = 1 := signed_character_one 1 r 12 (by decide) hA hB hR
  have hf := fractional_linear_transform 1 a b c d 12 r (by decide)
    (by simp) hA hB hR hdet z hz
  refine ⟨hf.1,?_⟩
  simpa [etaQuotient,r,hχ] using hf.2

end FinalProof.Newman76N
