
import Citadel64C.ActualSawtoothProduct
import Citadel64C.ResidueComplement
import Citadel64C.SymmetricRangePairing

open Finset
open FinalProof

namespace FinalProof.Citadel64C

theorem actual_dedekind_half_sum
    (p u n : ℕ)
    (hp : p = 2*n+1)
    (hnz : ∀ i : ℕ,
      0 < i → i < p →
      (u*i)%p ≠ 0) :
    2*(p : ℚ)^2*dedekindNat u p =
      ∑ i ∈ range n,
        (2*((i+1 : ℕ) : ℚ)-(p : ℚ)) *
        (2*(((u*(i+1))%p : ℕ) : ℚ) -
          (p : ℚ)) := by

  let F : ℕ → ℚ :=
    fun i => sawNat i p * sawNat (u*i) p

  have hp_pos : 0 < p := by
    omega

  have hp0 : (p : ℚ) ≠ 0 := by
    exact_mod_cast hp_pos.ne'

  have Fzero : F 0 = 0 := by
    simp [F, sawNat]

  have Hsym : ∀ i : ℕ,
      0 < i → i ≤ n →
      F (2*n+1-i) = F i := by

    intro i hi hin

    have hip : i < p := by
      omega

    have hpi : 0 < p-i := by
      omega

    have hpip : p-i < p := by
      omega

    have hri := hnz i hi hip

    have hrpi := hnz (p-i) hpi hpip

    have Hleft :=
      actual_sawtooth_product
        p u (p-i) hpi hpip hrpi

    have Hright :=
      actual_sawtooth_product
        p u i hi hip hri

    have Hres :=
      residue_complement
        p u i (by omega) hp_pos hri

    rw [Hres] at Hleft

    have hcast1 :
        ((p-i : ℕ) : ℚ) =
          (p : ℚ)-(i : ℚ) := by
      exact Nat.cast_sub (by omega)

    have hcast2 :
        ((p-(u*i)%p : ℕ) : ℚ) =
          (p : ℚ)-(((u*i)%p : ℕ) : ℚ) := by
      exact Nat.cast_sub
        (Nat.le_of_lt
          (Nat.mod_lt (u*i) hp_pos))

    rw [hcast1,hcast2] at Hleft

    have hindex :
        2*n+1-i = p-i := by
      omega

    rw [hindex]

    change
      sawNat (p-i) p *
        sawNat (u*(p-i)) p =
      sawNat i p * sawNat (u*i) p

    have H :
        (4*(p : ℚ)^2) *
          (sawNat (p-i) p *
            sawNat (u*(p-i)) p) =
        (4*(p : ℚ)^2) *
          (sawNat i p *
            sawNat (u*i) p) := by

      linear_combination Hleft - Hright

    exact mul_left_cancel₀
      (by positivity :
        4*(p : ℚ)^2 ≠ 0) H

  have Hpair :=
    symmetric_range_pairing n F Hsym

  rw [Fzero, zero_add] at Hpair

  have Hded :
      dedekindNat u p =
        2*(∑ i ∈ range n, F (i+1)) := by

    change
      (∑ i ∈ range p, F i) = _

    rw [hp]

    exact Hpair

  rw [Hded]

  calc
    2*(p : ℚ)^2 *
        (2*(∑ i ∈ range n, F (i+1))) =
      ∑ i ∈ range n,
        (4*(p : ℚ)^2)*F (i+1) := by

          rw [← Finset.mul_sum]
          ring

    _ = _ := by

      apply Finset.sum_congr rfl

      intro i hi

      have hi' := Finset.mem_range.mp hi

      have H :=
        actual_sawtooth_product
          p u (i+1)
          (by omega)
          (by omega)
          (hnz (i+1) (by omega) (by omega))

      change
        4*(p : ℚ)^2 *
          (sawNat (i+1) p *
            sawNat (u*(i+1)) p) = _

      linear_combination H

end FinalProof.Citadel64C
