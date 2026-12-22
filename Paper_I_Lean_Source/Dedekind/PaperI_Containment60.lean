
import Dedekind.PaperI_Parity60

set_option maxHeartbeats 4000000

namespace FinalProof.Consolidation60

open FinalProof.Consolidation
open FinalProof.Consolidation59
open FinalProof.Lemma53CuspR6

-- Normalize any signed admissible numerator
-- to the family representation q*u.

theorem label_normalize_60
    (q t : ℕ)
    (a : ℤ)
    (ht : 0 < t)
    (ha : (t:ℤ) ∣ a^2+1)
    (hc : (a.natAbs*q).Coprime t) :
    ∃ D u : ℕ,
      0 < D ∧ 0 < u ∧ D*t=q*q*u*u+1 ∧
      ∃ j : ℤ,
        originalKuralLabel23 q u t =
          label59 q a t + ((q:ℚ)^2-1)*(j:ℚ) := by

  obtain ⟨_,hqt⟩ := Nat.coprime_mul_iff_left.mp hc

  have cop : IsCoprime (q:ℤ) (t:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    first
    | exact hqt
  obtain ⟨x,y,hxy⟩ := cop

  let U : ℤ := a*x+(|a*x|+1)*(t:ℤ)

  have ht1 : (1:ℤ) ≤ t := by
    exact_mod_cast ht

  have Upos : 0 < U := by
    have H :=
      mul_le_mul_of_nonneg_left ht1
        (show 0 ≤ |a*x|+1 by positivity)
    dsimp [U]
    nlinarith only [neg_abs_le (a*x),H]

  let u := U.toNat

  have uc : (u:ℤ)=U :=
    Int.toNat_of_nonneg Upos.le

  have up : 0 < u := by omega

  let j : ℤ := (q:ℤ)*(|a*x|+1)-a*y

  have shift : (q:ℤ)*(u:ℤ)=a+(t:ℤ)*j := by
    rw [uc]
    dsimp [U,j]
    linear_combination a*hxy

  obtain ⟨v,hv⟩ := ha

  have HZ :
      ((q*q*u*u+1:ℕ):ℤ) =
        (t:ℤ)*(v+2*a*j+(t:ℤ)*j^2) := by

    push_cast

    calc
      (q:ℤ)*q*u*u+1 =
        ((q:ℤ)*(u:ℤ))^2+1 := by ring

      _ = (a+(t:ℤ)*j)^2+1 := by rw [shift]

      _ = (t:ℤ)*(v+2*a*j+(t:ℤ)*j^2) := by
        linear_combination hv

  have hdiv : t ∣ q*q*u*u+1 := by

    refine ⟨(v+2*a*j+(t:ℤ)*j^2).natAbs,?_⟩

    have hAbs := congrArg Int.natAbs HZ
    rw [Int.natAbs_mul] at hAbs
    change q*q*u*u+1 =
      t*(v+2*a*j+(t:ℤ)*j^2).natAbs at hAbs
    exact hAbs

  obtain ⟨D,hD⟩ := hdiv

  have det : D*t=q*q*u*u+1 := by
    rw [mul_comm D t]
    exact hD.symm

  have Dpos : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,zero_mul] at det
    omega

  have modEq :
      a*(q:ℤ) ≡ ((q*q*u:ℕ):ℤ) [ZMOD (t:ℤ)] := by

    apply Int.modEq_iff_dvd.mpr
    refine ⟨j*(q:ℤ),?_⟩
    push_cast
    linear_combination (q:ℤ)*shift

  have per :=
    paperI_theorem_1_2.2.1 t ht _ _ modEq

  have shiftQ :
      (q:ℚ)*(u:ℚ)=(a:ℚ)+(t:ℚ)*(j:ℚ) := by
    exact_mod_cast shift

  have ht0 : (t:ℚ) ≠ 0 := by
    exact_mod_cast ht.ne'

  refine ⟨D,u,Dpos,up,det,j,?_⟩

  unfold originalKuralLabel23 label59

  rw [per,dedekindZ_nat_agrees]

  have hnum :
      ((q:ℚ)^2-1)*(q:ℚ)*(u:ℚ) =
        ((q:ℚ)^2-1)*((a:ℚ)+(t:ℚ)*(j:ℚ)) := by
    linear_combination ((q:ℚ)^2-1)*shiftQ

  rw [hnum]
  field_simp [ht0] ; ring

-- Reverse containment for ALL signed admissible labels.
-- Not restricted to family-generated labels.

theorem square_containment_60
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6) :
    Lambda59 (m^2) ⊆ Gamma24_59 (m^2) := by

  let q := m^2

  have qp : 0 < q := by
    dsimp [q]
    positivity

  obtain ⟨H,hH⟩ := level24_60 m hc

  have Q : (q:ℚ)^2-1=24*(H:ℚ) := by
    have e :
        (q:ℚ)*(q:ℚ)=24*(H:ℚ)+1 := by
      exact_mod_cast hH
    linear_combination e

  intro x hx

  obtain ⟨r,hr,a,t,ht,ha,hab,k,hlabel⟩ := hx

  obtain ⟨D,u,hD,hu,det,j,hshift⟩ :=
    label_normalize_60 q t a ht ha hab

  obtain ⟨z,hz⟩ :=
    square_family_psi24_60 m D u t hm hc hD hu ht det

  have hw :
      paperWeight23 q u t = -2*(z:ℚ) := by

    rw [
      matrix_weight_paper_weight_24
        q D u t qp hu ht det,
      hz
    ]

    ring

  have hL :=
    original_kural_label_bridge_23 q D u t ht det

  rw [hw] at hL
  rw [hlabel,Q] at hshift

  let s : ℤ := -(q:ℤ)*z-(H:ℤ)*(k+j)

  have R : (r:ℚ)=24*(s:ℚ) := by
    dsimp [s]
    push_cast
    linear_combination hL-hshift

  have rEq : r=24*s := by exact_mod_cast R

  refine ⟨s,?_⟩
  rw [← rEq]
  exact hr

-- Complete manuscript endpoint:
-- reverse containment is no longer assumed.

theorem paperI_lemma_4_1_60
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6)
    (hB :
      ∃ B : SL,
        B∈family (m^2) ∧
        ∃ w : ℤ,
          weight 1 B=(w:ℚ) ∧ w ≡ 2 [ZMOD 4]) :
    Lambda59 (m^2)=Gamma24_59 (m^2) :=

  paperI_lemma_4_1_given_containment_59
    m hm hc
    (square_containment_60 m hm hc)
    hB

-- Character nontriviality becomes the only
-- remaining mathematical hypothesis in this chain.

theorem character_to_coverage_60
    (m : ℕ)
    (hm : 1 < m)
    (hc : m.Coprime 6)
    (hnt : actualFixedChi55R6 m hm hc ≠ 1) :
    Lambda59 (m^2)=Gamma24_59 (m^2) :=

  character_to_coverage_59
    m hm hc
    (square_containment_60 m hm hc)
    hnt

end FinalProof.Consolidation60
