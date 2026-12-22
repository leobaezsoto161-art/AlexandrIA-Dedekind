
import Dedekind.ConsolidationLemma21
import Citadel64C.ActualDedekindHalfSum
import Citadel64CR2.FoldedResidueParity

open Finset
open FinalProof
open FinalProof.Consolidation

namespace FinalProof.Citadel64DR3

set_option maxHeartbeats 1000000 in
theorem actual_matrix_gauss_parity
    (q p j u : ℕ)
    (hq : 1 < q)
    (ho : Odd q)
    [Fact p.Prime]
    (hp : p = 4*j+1)
    (A : SL)
    (hA : A ∈ family q)
    (huA : (A 0 1).toNat = u)
    (hpA : (A 1 1).toNat = p)
    (hu : (u : ZMod p) ≠ 0)
    (hnz : ∀ i : ℕ,
      0 < i → i < p →
      (u*i)%p ≠ 0)
    (H : ℤ)
    (hH : Even H)
    (hd : Odd (q.gcd 3 : ℤ))
    (hlevel :
      (q.gcd 3 : ℚ) *
        ((q : ℚ)^2-1)/12 = (H : ℚ)) :
    ∃ w : ℤ,
      weight (q.gcd 3) A = (w : ℚ) ∧
      (w : ZMod 2) =
        (j : ZMod 2) +
        (((Ico 1 (p/2).succ).filter
          (fun x : ℕ =>
            p/2 < ((u*x)%p))).card : ZMod 2)
    := by

  classical

  have L := paperI_lemma_2_1 q hq ho A hA
  dsimp only at L

  obtain ⟨hwformula, ⟨w,hw⟩,_,_⟩ := L

  rw [hw,huA,hpA,hlevel] at hwformula

  have hp_pos : 0 < p := by omega

  have hp0 : (p : ℚ) ≠ 0 := by
    exact_mod_cast hp_pos.ne'

  have hhalf : p = 2*(2*j)+1 := by
    omega

  have hsum :=
    FinalProof.Citadel64C.actual_dedekind_half_sum
      p u (2*j) hhalf hnz

  let X : ℤ :=
    ∑ i ∈ range (2*j), ((i+1 : ℕ) : ℤ)

  let Y : ℤ :=
    ∑ i ∈ range (2*j),
      (((u*(i+1))%p : ℕ) : ℤ)

  let T : ℤ :=
    ∑ i ∈ range (2*j),
      ((i+1 : ℕ) : ℤ) *
        (((u*(i+1))%p : ℕ) : ℤ)

  have hsum_expand :
      (∑ i ∈ range (2*j),
        (2*((i+1 : ℕ) : ℚ)-(p : ℚ)) *
        (2*(((u*(i+1))%p : ℕ) : ℚ) -
          (p : ℚ))) =
      4*(T : ℚ) -
        2*(p : ℚ)*((X : ℚ)+(Y : ℚ)) +
        2*(j : ℚ)*(p : ℚ)^2 := by

    unfold X Y T

    simp only [
      Int.cast_sum,
      Int.cast_natCast,
      Int.cast_mul
    ]

    simp_rw [
      show ∀ a b : ℚ,
        (2*a-(p : ℚ))*(2*b-(p : ℚ)) =
          4*(a*b)-2*(p : ℚ)*a -
            2*(p : ℚ)*b+(p : ℚ)^2
        by intro a b; ring
    ]

    simp only [
      Finset.sum_add_distrib,
      Finset.sum_sub_distrib,
      ← Finset.mul_sum,
      Finset.sum_const,
      Finset.card_range,
      nsmul_eq_mul,
      Nat.cast_mul,
      Nat.cast_ofNat
    ]

    ring

  rw [hsum_expand] at hsum

  have hweight_mul :
      (p : ℚ)^2*(w : ℚ) =
      (p : ℚ)*(u : ℚ)*(H : ℚ) +
      (q.gcd 3 : ℚ) *
        ((p : ℚ)^2*dedekindNat u p) := by

    rw [hwformula]

    field_simp [hp0]

  have hrat :
      (p : ℚ)^2*(w : ℚ) =
      (p : ℚ)*(u : ℚ)*(H : ℚ) +
      (q.gcd 3 : ℚ) *
        (2*(T : ℚ) -
          (p : ℚ)*((X : ℚ)+(Y : ℚ)) +
          (j : ℚ)*(p : ℚ)^2) := by

    linear_combination
      hweight_mul + (q.gcd 3 : ℚ)/2*hsum

  have hint :
      (p : ℤ)^2*w =
      (p : ℤ)*(u : ℤ)*H +
      (q.gcd 3 : ℤ) *
        (2*T-(p : ℤ)*(X+Y)+(j : ℤ)*(p : ℤ)^2)
      := by

    exact_mod_cast hrat

  -- All remaining modular arithmetic is inside
  -- this target proof, not separate auxiliary modules.

  have two_zero : (2 : ZMod 2) = 0 := by
    decide

  have neg_id (x : ZMod 2) : -x = x := by
    apply (neg_eq_iff_add_eq_zero).2
    rw [← two_mul]
    simp [two_zero]

  have P : (p : ZMod 2) = 1 := by

    apply (ZMod.natCast_eq_natCast_iff p 1 2).2

    change p % 2 = 1 % 2

    omega

  obtain ⟨kH,hkH⟩ := hH

  have E : (H : ZMod 2) = 0 := by

    rw [hkH]

    push_cast

    rw [← two_mul]

    simp [two_zero]

  obtain ⟨kd,hkd⟩ := hd

  have D : ((q.gcd 3 : ℤ) : ZMod 2) = 1 := by

    rw [hkd]

    push_cast

    simp [two_zero]

  have C :=
    congrArg (fun z : ℤ => (z : ZMod 2)) hint

  push_cast at C

  have D' : (q.gcd 3 : ZMod 2) = 1 := by

    simpa using D

  rw [P,E,D',two_zero] at C

  simp only [
    one_pow,
    one_mul,
    mul_one,
    mul_zero,
    zero_mul,
    zero_add,
    zero_sub
  ] at C

  rw [neg_id] at C

  -- Convert half-range indexing to the actual
  -- Gauss half interval Ico 1 (p/2).succ.

  have hindex :
      (Ico 1 (p/2).succ : Finset ℕ) =
      (range (2*j)).image (fun i => i+1) := by

    ext i

    simp only [
      mem_Ico,
      mem_image,
      mem_range
    ]

    constructor

    · intro hi

      refine ⟨i-1, ?_, ?_⟩ <;> omega

    · rintro ⟨k,hk,rfl⟩

      omega


  have hx :
      Finset.sum (Ico 1 (p/2).succ)
        (fun x : ℕ => x) =
      Finset.sum (range (2*j))
        (fun i : ℕ => i+1) := by

    rw [hindex]

    rw [Finset.sum_image]
    intro a ha b hb hab
    change a+1 = b+1 at hab
    exact Nat.add_right_cancel hab

  have hy :
      Finset.sum (Ico 1 (p/2).succ)
        (fun x : ℕ => (u*x)%p) =
      Finset.sum (range (2*j))
        (fun i : ℕ => (u*(i+1))%p) := by

    rw [hindex]

    rw [Finset.sum_image]
    intro a ha b hb hab
    change a+1 = b+1 at hab
    exact Nat.add_right_cancel hab

  have Xcast :
      (X : ZMod 2) =
      ((Finset.sum (Ico 1 (p/2).succ)
        (fun x : ℕ => x) : ℕ) : ZMod 2) := by

    rw [hx]

    unfold X

    simp only [
      Int.cast_sum,
      Int.cast_natCast,
      Nat.cast_sum
    ]

  have Ycast :
      (Y : ZMod 2) =
      ((Finset.sum (Ico 1 (p/2).succ)
        (fun x : ℕ => (u*x)%p) : ℕ) : ZMod 2) := by

    rw [hy]

    unfold Y

    simp only [
      Int.cast_sum,
      Int.cast_natCast,
      Nat.cast_sum
    ]

  have hp_odd : p % 2 = 1 := by

    omega

  have F :=
    FinalProof.Citadel64CR2.folded_residue_parity
      p hp_odd (u : ZMod p) hu

  have residue_val (x : ℕ) :
      ((u : ZMod p)*(x : ZMod p)).val =
        (u*x)%p := by

    rw [← Nat.cast_mul, ZMod.val_natCast]

  simp_rw [residue_val] at F

  have two_cancel (x : ZMod 2) :
      x+x = 0 := by

    rw [← two_mul]

    simp [two_zero]

  refine ⟨w,hw,?_⟩

  calc

    (w : ZMod 2) =
      (X : ZMod 2)+(Y : ZMod 2)+
        (j : ZMod 2) := C

    _ = _ := by

      rw [Xcast,Ycast,F]

      calc
        _ =
          (j : ZMod 2) +
          (((Ico 1 (p/2).succ).filter
            (fun x : ℕ =>
              p/2 < ((u*x)%p))).card : ZMod 2) +
          (
            ((∑ x ∈ Ico 1 (p/2).succ, x : ℕ)
              : ZMod 2) +
            ((∑ x ∈ Ico 1 (p/2).succ, x : ℕ)
              : ZMod 2)
          ) := by ac_rfl

        _ = _ := by
          rw [two_cancel,add_zero]

end FinalProof.Citadel64DR3
