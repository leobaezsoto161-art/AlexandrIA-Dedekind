import Citadel73.ManuscriptReconciliation

namespace FinalProof.Citadel73R2

open FinalProof
open FinalProof.Consolidation59
open FinalProof.Citadel
open FinalProof.Citadel73

/-- Every admissible denominator has the inverse required
by the manuscript's equation (1.4).

The inverse is obtained from Bezout's identity,
not from an additional assumption. -/
theorem paperI_lift_inverse_exists
    (q t : ℕ) (a : ℤ)
    (hc : IsCoprime (a * (q : ℤ)) (t : ℤ)) :
    ∃ s : ℤ,
      (t : ℤ)*s ≡ 1 [ZMOD (q : ℤ)] := by
  have cqt :
      IsCoprime (q : ℤ) (t : ℤ) :=
    (IsCoprime.mul_left_iff.mp hc).2
  obtain ⟨x,y,hxy⟩ := cqt
  refine ⟨y,?_⟩
  apply Int.modEq_iff_dvd.mpr
  exact ⟨x,by linear_combination -hxy⟩

/-- The original rational label and the integer lift
differ by an explicit integral multiple of Q=q²-1.

This is the literal correspondence between
equations (1.3) and (1.4). -/
theorem paperI_lift_residue_exact
    (q t : ℕ) (hq : 2 ≤ q)
    (ht : 0 < t) (a s : ℤ)
    (hd : (t : ℤ) ∣ a^2+1)
    (hc : IsCoprime (a*(q : ℤ)) (t : ℤ))
    (hi : (t : ℤ)*s ≡ 1 [ZMOD (q : ℤ)]) :
    ∃ h : ℤ,
      (((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
        -((q : ℚ)^2-1)*(a : ℚ)*(s : ℚ)
        -(q : ℚ)*12*
          classicalDedekind (a*(q : ℤ)) t
        = (((q : ℤ)*h : ℤ) : ℚ)) ∧
      (((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
        -(q : ℚ)*12*
          classicalDedekind (a*(q : ℤ)) t
        = (((q : ℤ)*h : ℤ) : ℚ)
          +((q : ℚ)^2-1)*
            ((a*s : ℤ) : ℚ)) := by
  obtain ⟨h,hh⟩ :=
    paperI_integer_lift_exact
      q t hq ht a s hd hc hi
  refine ⟨h,hh,?_⟩
  push_cast at hh ⊢
  linear_combination hh

/-- Every admissible pair possesses an actual integer lift
representing its rational label modulo Q.

No modular inverse hypothesis remains in this endpoint. -/
theorem paperI_every_label_has_lift
    (q t : ℕ) (hq : 2 ≤ q)
    (ht : 0 < t) (a : ℤ)
    (hd : (t : ℤ) ∣ a^2+1)
    (hc : IsCoprime (a*(q : ℤ)) (t : ℤ)) :
    ∃ s h : ℤ,
      ((t : ℤ)*s ≡ 1 [ZMOD (q : ℤ)]) ∧
      (((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
        -((q : ℚ)^2-1)*(a : ℚ)*(s : ℚ)
        -(q : ℚ)*12*
          classicalDedekind (a*(q : ℤ)) t
        = (((q : ℤ)*h : ℤ) : ℚ)) ∧
      (((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
        -(q : ℚ)*12*
          classicalDedekind (a*(q : ℤ)) t
        = (((q : ℤ)*h : ℤ) : ℚ)
          +((q : ℚ)^2-1)*
            ((a*s : ℤ) : ℚ)) := by
  obtain ⟨s,hs⟩ :=
    paperI_lift_inverse_exists q t a hc
  obtain ⟨h,hl,hr⟩ :=
    paperI_lift_residue_exact
      q t hq ht a s hd hc hs
  exact ⟨s,h,hs,hl,hr⟩

/-- Direct lift membership in the classical auxiliary set.

The natural-number coprimality formulation is retained
exactly as in the certified definition of classicalLambda. -/
theorem paperI_lift_mem_classicalLambda
    (q t : ℕ) (hq : 2 ≤ q)
    (ht : 0 < t) (a s : ℤ)
    (hd : (t : ℤ) ∣ a^2+1)
    (hc : (a.natAbs*q).Coprime t)
    (hcZ : IsCoprime (a*(q : ℤ)) (t : ℤ))
    (hi : (t : ℤ)*s ≡ 1 [ZMOD (q : ℤ)]) :
    ∃ h : ℤ,
      (((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
        -((q : ℚ)^2-1)*(a : ℚ)*(s : ℚ)
        -(q : ℚ)*12*
          classicalDedekind (a*(q : ℤ)) t
        = (((q : ℤ)*h : ℤ) : ℚ)) ∧
      ((((q : ℤ)*h : ℤ) : ZMod (q*q-1))
        ∈ classicalLambda q) := by
  obtain ⟨h,hl,hr⟩ :=
    paperI_lift_residue_exact
      q t hq ht a s hd hcZ hi
  refine ⟨h,hl,?_⟩
  exact ⟨(q : ℤ)*h,rfl,a,t,ht,hd,hc,a*s,hr⟩

/-- Independence of the choice of modular inverse.

Any two integer lifts of the same admissible pair
represent the same residue modulo Q. -/
theorem paperI_lift_choice_independent
    (q t : ℕ) (hq : 2 ≤ q)
    (ht : 0 < t) (a s₁ s₂ : ℤ)
    (hd : (t : ℤ) ∣ a^2+1)
    (hc : IsCoprime (a*(q : ℤ)) (t : ℤ))
    (hi₁ : (t : ℤ)*s₁ ≡ 1 [ZMOD (q : ℤ)])
    (hi₂ : (t : ℤ)*s₂ ≡ 1 [ZMOD (q : ℤ)]) :
    ∃ h₁ h₂ : ℤ,
      (((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
        -((q : ℚ)^2-1)*(a : ℚ)*(s₁ : ℚ)
        -(q : ℚ)*12*
          classicalDedekind (a*(q : ℤ)) t
        = (((q : ℤ)*h₁ : ℤ) : ℚ)) ∧
      (((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
        -((q : ℚ)^2-1)*(a : ℚ)*(s₂ : ℚ)
        -(q : ℚ)*12*
          classicalDedekind (a*(q : ℤ)) t
        = (((q : ℤ)*h₂ : ℤ) : ℚ)) ∧
      (((q : ℤ)*h₁) ≡ ((q : ℤ)*h₂)
        [ZMOD ((q : ℤ)^2-1)]) := by
  obtain ⟨h₁,l₁,r₁⟩ :=
    paperI_lift_residue_exact
      q t hq ht a s₁ hd hc hi₁
  obtain ⟨h₂,l₂,r₂⟩ :=
    paperI_lift_residue_exact
      q t hq ht a s₂ hd hc hi₂
  refine ⟨h₁,h₂,l₁,l₂,?_⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨a*s₁-a*s₂,?_⟩
  have H :
      (((q : ℤ)*h₂ -
        (q : ℤ)*h₁ : ℤ) : ℚ)
      =
      ((((q : ℤ)^2-1)*
        (a*s₁-a*s₂) : ℤ) : ℚ) := by
    push_cast at r₁ r₂ ⊢
    linear_combination r₁-r₂
  exact_mod_cast H

/-- Combined manuscript endpoint.

Contains:
  - reverse containment;
  - existence of an integer lift for every admissible pair;
  - the exact residue correspondence;
  - the levelwise numerator transfer.

The universal equality is not assumed for containment
or for existence of the lift. -/
theorem paperI_theorem_1_3_complete
    (q : ℕ) (hq : 2 ≤ q) :
    classicalLambda q ⊆ Gamma q ∧
    (∀ (a : ℤ) (t : ℕ),
      0 < t →
      (t : ℤ) ∣ a^2+1 →
      IsCoprime (a*(q : ℤ)) (t : ℤ) →
      ∃ s h : ℤ,
        ((t : ℤ)*s ≡ 1 [ZMOD (q : ℤ)]) ∧
        (((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
          -((q : ℚ)^2-1)*(a : ℚ)*(s : ℚ)
          -(q : ℚ)*12*
            classicalDedekind (a*(q : ℤ)) t
          = (((q : ℤ)*h : ℤ) : ℚ)) ∧
        (((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
          -(q : ℚ)*12*
            classicalDedekind (a*(q : ℤ)) t
          = (((q : ℤ)*h : ℤ) : ℚ)
            +((q : ℚ)^2-1)*
              ((a*s : ℤ) : ℚ))) ∧
    (classicalLambda q = Gamma q →
      ∀ k : ℤ, IsCoprime k (q : ℤ) →
        (ClassicalRepresents q k ↔
          ((q%3≠0 → (k : ZMod 3)=0) ∧
           (q%2=1 →
             (k : ZMod 4)=(q : ZMod 4)-1) ∧
           (q%2=1 → (∃ m : ℕ, q=m^2) →
             (k : ZMod 8)=0)))) := by
  have H := paperI_theorem_1_3_exact q hq
  refine ⟨H.1,?_,H.2.2⟩
  intro a t ht hd hc
  exact paperI_every_label_has_lift
    q t hq ht a hd hc

end FinalProof.Citadel73R2
