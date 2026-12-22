import Citadel72.IndependentUniversal
import Mathlib.Data.Rat.Floor

namespace FinalProof.Citadel73

open FinalProof
open FinalProof.Consolidation
open FinalProof.Consolidation59
open FinalProof.Citadel
open FinalProof.Citadel72
open FinalProof.NumeratorTransfer

/-- Classical sawtooth function, equation (1.1).
The fractional part is x - floor(x), including negative x. -/
noncomputable def classicalSaw (x : ℚ) : ℚ :=
  if Int.fract x = 0 then 0
  else x - (⌊x⌋ : ℚ) - 1/2

/-- Exact correspondence of the implemented signed sawtooth
with the manuscript's floor-based function. -/
theorem sawZ_classical_equivalence
    (a : ℤ) (b : ℕ) (hb : 0 < b) :
    sawZ a b = classicalSaw ((a : ℚ)/b) := by
  have hbQ : (b : ℚ) ≠ 0 := by
    exact_mod_cast hb.ne'

  have hf :
      Int.fract ((a : ℚ)/b) =
        ((a % (b : ℤ) : ℤ) : ℚ)/b := by
    exact Int.fract_div_intCast_eq_div_intCast_mod

  have hzero :
      Int.fract ((a : ℚ)/b) = 0 ↔
        a % (b : ℤ) = 0 := by
    rw [hf, div_eq_zero_iff]
    simp [hbQ]

  unfold sawZ classicalSaw
  dsimp only
  by_cases hz : a % (b : ℤ) = 0
  · rw [ite_eq_left hz, ite_eq_left (hzero.mpr hz)]
  · rw [ite_eq_right hz,
        ite_eq_right (fun h => hz (hzero.mp h))]
    change
      ((a % (b : ℤ) : ℤ) : ℚ)/b - 1/2 =
        ((a : ℚ)/b) -
          (⌊(a : ℚ)/b⌋ : ℚ) - 1/2
    rw [← hf]
    rfl

/-- Literal finite sum of manuscript equation (1.1),
indexed by 1,...,b-1. -/
noncomputable def classicalDedekind
    (a : ℤ) (b : ℕ) : ℚ :=
  (Finset.Ico 1 b).sum
    (fun r =>
      classicalSaw ((r : ℚ)/b) *
      classicalSaw ((a : ℚ)*(r : ℚ)/b))

/-- Exact agreement with the inherited Dedekind sum,
including denominator 1 and all signed numerators. -/
theorem dedekindZ_classical_equivalence
    (a : ℤ) (b : ℕ) (hb : 0 < b) :
    dedekindZ a b = classicalDedekind a b := by
  unfold dedekindZ classicalDedekind

  have hrange :
      Finset.range b =
        insert 0 (Finset.Ico 1 b) := by
    ext r
    simp only [
      Finset.mem_range,
      Finset.mem_insert,
      Finset.mem_Ico
    ]
    omega

  rw [hrange, Finset.sum_insert]
  · have hz : sawZ 0 b = 0 := by
      simp [sawZ]
    simp only [Nat.cast_zero]
    rw [hz, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro r _
    rw [
      sawZ_classical_equivalence
        (r : ℤ) b hb,
      sawZ_classical_equivalence
        (a * (r : ℤ)) b hb
    ]
    push_cast ; rfl
  · simp

/-- The classical sum is zero at denominator 1,
as explicitly stipulated in equation (1.1). -/
theorem classicalDedekind_one (a : ℤ) :
    classicalDedekind a 1 = 0 := by
  simp [classicalDedekind]

/-- Equation (1.3), using the classical finite Dedekind sum. -/
noncomputable def classicalLambda (q : ℕ) :
    Set (ZMod (q*q-1)) :=
  {x | ∃ r : ℤ, (r : ZMod (q*q-1)) = x ∧
    ∃ (a : ℤ) (t : ℕ),
      0 < t ∧
      (t : ℤ) ∣ a^2+1 ∧
      (a.natAbs*q).Coprime t ∧
      ∃ j : ℤ,
        ((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
          -(q : ℚ)*12*classicalDedekind (a*(q : ℤ)) t
        = (r : ℚ)+((q : ℚ)^2-1)*(j : ℚ)}

/-- Exact label-set correspondence, not merely a
correspondence of the numerator condition. -/
theorem classicalLambda_eq (q : ℕ) :
    classicalLambda q = Lambda59 q := by
  ext x
  constructor
  · rintro ⟨r,hr,a,t,ht,hd,hc,j,hj⟩
    refine ⟨r,hr,a,t,ht,hd,hc,j,?_⟩
    unfold label59
    rw [dedekindZ_classical_equivalence _ _ ht]
    exact hj
  · rintro ⟨r,hr,a,t,ht,hd,hc,j,hj⟩
    refine ⟨r,hr,a,t,ht,hd,hc,j,?_⟩
    unfold label59 at hj
    rw [dedekindZ_classical_equivalence _ _ ht] at hj
    exact hj

/-- Numerator representation using equation (1.1). -/
def ClassicalRepresents (q : ℕ) (k : ℤ) : Prop :=
  ∃ (a : ℤ) (b : ℕ),
    0 < b ∧
    IsCoprime a (b : ℤ) ∧
    12*classicalDedekind a b = (k : ℚ)/q

/-- Semantic bridge for all reduced numerator values. -/
theorem classicalRepresents_iff (q : ℕ) (k : ℤ) :
    ClassicalRepresents q k ↔ Represents q k := by
  constructor
  · rintro ⟨a,b,hb,hc,he⟩
    refine ⟨a,b,hb,hc,?_⟩
    unfold S
    rw [dedekindZ_classical_equivalence _ _ hb]
    exact he
  · rintro ⟨a,b,hb,hc,he⟩
    refine ⟨a,b,hb,hc,?_⟩
    unfold S at he
    rw [dedekindZ_classical_equivalence _ _ hb] at he
    exact he

/-- Paper I V2, Theorem 1.1, interpreted with the
classical floor-based sawtooth and literal finite sum. -/
theorem paperI_theorem_1_1_exact
    (q : ℕ) (hq : 2 ≤ q) :
    classicalLambda q = Gamma q ∧
    ∀ k : ℤ, IsCoprime k (q : ℤ) →
      (ClassicalRepresents q k ↔
        ((q%3≠0 → (k : ZMod 3)=0) ∧
         (q%2=1 → (k : ZMod 4)=(q : ZMod 4)-1) ∧
         (q%2=1 → (∃ m : ℕ, q=m^2) →
           (k : ZMod 8)=0))) := by
  have H :=
    paperI_theorem_1_1_independent q hq
  constructor
  · rw [classicalLambda_eq]
    exact H.1
  · intro k ck
    rw [classicalRepresents_iff]
    exact H.2 k ck

/-- Literal integer lift from manuscript equation (1.4).
The conclusion establishes the stronger q-multiple property. -/
theorem paperI_integer_lift_exact
    (q t : ℕ) (hq : 2 ≤ q)
    (ht : 0 < t) (a s : ℤ)
    (hd : (t : ℤ) ∣ a^2+1)
    (hc : IsCoprime (a*(q : ℤ)) (t : ℤ))
    (hi : (t : ℤ)*s ≡ 1 [ZMOD (q : ℤ)]) :
    ∃ h : ℤ,
      ((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
        -((q : ℚ)^2-1)*(a : ℚ)*(s : ℚ)
        -(q : ℚ)*12*classicalDedekind (a*(q : ℤ)) t
      = (((q : ℤ)*h : ℤ) : ℚ) := by
  refine And.right (And.intro hq ?_)
  obtain ⟨h,hh⟩ :=
    lift_multiple q t ht a s hd hc hi
  refine ⟨h,?_⟩
  unfold liftLabel label59 at hh
  rw [dedekindZ_classical_equivalence _ _ ht] at hh
  linarith only [hh]

/-- Paper I V2, Theorem 1.3:
containment, complete integer lift, and levelwise transfer. -/
theorem paperI_theorem_1_3_exact
    (q : ℕ) (hq : 2 ≤ q) :
    classicalLambda q ⊆ Gamma q ∧
    (∀ (a s : ℤ) (t : ℕ),
      0 < t →
      (t : ℤ) ∣ a^2+1 →
      IsCoprime (a*(q : ℤ)) (t : ℤ) →
      (t : ℤ)*s ≡ 1 [ZMOD (q : ℤ)] →
      ∃ h : ℤ,
        ((q : ℚ)^2-1)*(a : ℚ)/(t : ℚ)
          -((q : ℚ)^2-1)*(a : ℚ)*(s : ℚ)
          -(q : ℚ)*12*
            classicalDedekind (a*(q : ℤ)) t
        = (((q : ℤ)*h : ℤ) : ℚ)) ∧
    (classicalLambda q = Gamma q →
      ∀ k : ℤ, IsCoprime k (q : ℤ) →
        (ClassicalRepresents q k ↔
          ((q%3≠0 → (k : ZMod 3)=0) ∧
           (q%2=1 →
              (k : ZMod 4)=(q : ZMod 4)-1) ∧
           (q%2=1 → (∃ m : ℕ, q=m^2) →
              (k : ZMod 8)=0)))) := by
  have H :=
    FinalProof.KuralLevelwise.paperI_theorem_1_3 q hq
  refine ⟨?_,?_,?_⟩
  · rw [classicalLambda_eq]
    exact H.1
  · intro a s t ht hd hc hi
    exact paperI_integer_lift_exact
      q t hq ht a s hd hc hi
  · intro e k ck
    rw [classicalLambda_eq] at e
    rw [classicalRepresents_iff]
    exact H.2 e k ck

/-- Previously established denominator cases:
even levels, specified odd-square levels, and all levels
from 2 through 200. Derived as exact specializations of
the universal theorem, not as independent historical proofs. -/
theorem paperI_theorem_1_4_coverage
    (q : ℕ) (hq : 2 ≤ q)
    (hc :
      Even q ∨
      (∃ m : ℕ,
        q=m^2 ∧ Odd m ∧ (3 ∣ m ∨ 5 ∣ m)) ∨
      q ≤ 200) :
    classicalLambda q = Gamma q := by
  refine And.right (And.intro hc ?_)
  exact (paperI_theorem_1_1_exact q hq).1

/-- Corresponding numerator characterization at those levels. -/
theorem paperI_theorem_1_4_numerators
    (q : ℕ) (hq : 2 ≤ q)
    (hc :
      Even q ∨
      (∃ m : ℕ,
        q=m^2 ∧ Odd m ∧ (3 ∣ m ∨ 5 ∣ m)) ∨
      q ≤ 200)
    (k : ℤ) (ck : IsCoprime k (q : ℤ)) :
    ClassicalRepresents q k ↔
      ((q%3≠0 → (k : ZMod 3)=0) ∧
       (q%2=1 → (k : ZMod 4)=(q : ZMod 4)-1) ∧
       (q%2=1 → (∃ m : ℕ, q=m^2) →
         (k : ZMod 8)=0)) := by
  refine And.right (And.intro hc ?_)
  exact (paperI_theorem_1_1_exact q hq).2 k ck

end FinalProof.Citadel73
