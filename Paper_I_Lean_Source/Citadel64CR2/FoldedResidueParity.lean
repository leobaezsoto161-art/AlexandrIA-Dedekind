
import Citadel64CR1.FoldedResidueSum
import Citadel64CR2.LocalFoldedParity

open Finset Nat

namespace FinalProof.Citadel64CR2

open FinalProof.Citadel64CR1

theorem folded_residue_parity
    (p : ℕ)
    [Fact p.Prime]
    (hp : p % 2 = 1)
    (a : ZMod p)
    (ha : a ≠ 0) :
    ((∑ x ∈ Ico 1 (p/2).succ,
      (a * (x : ZMod p)).val : ℕ) : ZMod 2) =
    (((Ico 1 (p/2).succ).filter
      (fun x : ℕ =>
        p/2 < (a * (x : ZMod p)).val)).card
          : ZMod 2) +
    ((∑ x ∈ Ico 1 (p/2).succ, x : ℕ)
          : ZMod 2) := by

  let S : Finset ℕ := Ico 1 (p/2).succ

  let test : ℕ → Prop :=
    fun x =>
      p/2 < (a * (x : ZMod p)).val

  classical

  change
    ((∑ x ∈ S,
      (a * (x : ZMod p)).val : ℕ)
        : ZMod 2) =
      ((S.filter test).card : ZMod 2) +
      ((∑ x ∈ S, x : ℕ) : ZMod 2)

  have Hsum :
      (∑ x ∈ S,
        (a * (x : ZMod p)).valMinAbs.natAbs) =
      ∑ x ∈ S, x :=
    folded_residue_sum p a ha

  have Hind :
      (∑ x ∈ S,
        (if test x then (1 : ZMod 2)
         else 0)) =
      ((S.filter test).card : ZMod 2) := by

    rw [Finset.sum_ite]

    simp

  calc

    ((∑ x ∈ S,
      (a * (x : ZMod p)).val : ℕ)
        : ZMod 2) =

      ∑ x ∈ S,
        ((a * (x : ZMod p)).val : ZMod 2) := by

        simp only [Nat.cast_sum]

    _ = ∑ x ∈ S,
        (((a * (x : ZMod p)).valMinAbs.natAbs
          : ZMod 2) +
          if test x then 1 else 0) := by

        apply Finset.sum_congr rfl

        intro x hx

        exact local_folded_parity
          p hp (a * (x : ZMod p))

    _ =

      (∑ x ∈ S,
        ((a * (x : ZMod p)).valMinAbs.natAbs
          : ZMod 2)) +

      (∑ x ∈ S,
        if test x then (1 : ZMod 2)
        else 0) := by

        rw [Finset.sum_add_distrib]

    _ =

      ((∑ x ∈ S,
        (a * (x : ZMod p)).valMinAbs.natAbs
          : ℕ) : ZMod 2) +

      ((S.filter test).card : ZMod 2) := by

        rw [Hind, Nat.cast_sum]

    _ = _ := by

      rw [Hsum]

      ac_rfl

end FinalProof.Citadel64CR2
