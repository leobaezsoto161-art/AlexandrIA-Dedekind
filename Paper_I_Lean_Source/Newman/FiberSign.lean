
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

open Equiv
open Finset
open scoped BigOperators

namespace FinalProof.Newman76B

theorem sign_eq_one_of_odd_power
    (s : ℤˣ) (n : ℕ) (hn : Odd n)
    (h : s ^ n = 1) :
    s = 1 := by
  have hs : (s : ℤ) = 1 ∨ (s : ℤ) = -1 := by
    have hunit : IsUnit (s : ℤ) := s.isUnit
    exact Int.isUnit_iff.mp hunit
  rcases hs with hs | hs
  · apply Units.ext
    exact hs
  · have hs' : s = -1 := by
      apply Units.ext
      exact hs
    rw [hs', hn.neg_one_pow] at h
    have hbad : (-1 : ℤ) = 1 :=
      congrArg (fun x : ℤˣ => (x : ℤ)) h
    norm_num at hbad

theorem permutation_sign_of_odd_power
    {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α)
    (n : ℕ) (hn : Odd n)
    (hσ : σ ^ n = 1) :
    σ.sign = 1 := by
  apply sign_eq_one_of_odd_power σ.sign n hn
  rw [← map_pow, hσ, map_one]

theorem odd_fiber_sign
    {α β : Type*}
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (τ : α → Equiv.Perm β)
    (n : ℕ) (hn : Odd n)
    (hτ : ∀ i, τ i ^ n = 1) :
    Equiv.Perm.sign (Equiv.prodCongrRight τ) = 1 := by
  rw [Equiv.Perm.sign_prodCongrRight]
  apply Finset.prod_eq_one
  intro i hi
  exact permutation_sign_of_odd_power
    (τ i) n hn (hτ i)

theorem constant_fiber_sign
    {α β : Type*}
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (σ : Equiv.Perm β) :
    Equiv.Perm.sign
      (Equiv.prodCongrRight
        (fun _ : α => σ)) =
        σ.sign ^ Fintype.card α := by
  rw [Equiv.Perm.sign_prodCongrRight]
  simp

theorem coordinate_sign
    {α β : Type*}
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (e : α ≃ β)
    (σ : Equiv.Perm α) :
    (e.permCongr σ).sign = σ.sign :=
  Equiv.Perm.sign_permCongr e σ

end FinalProof.Newman76B
