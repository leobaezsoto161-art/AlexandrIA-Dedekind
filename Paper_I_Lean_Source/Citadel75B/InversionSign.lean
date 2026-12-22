-- Reconstructed from Test75-B-R1's exact declaration signatures, definitions,
-- original Mathlib interface and recorded repairs. NOT byte-authenticated.
-- Must be compiled, independently accepted and kernel-replayed again.
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
open Finset
open scoped BigOperators
namespace FinalProof.Citadel75B

def inversionCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ((Finset.Ioi i).filter (fun j => σ j < σ i)).card

theorem inversion_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.sign = (-1 : ℤˣ) ^ inversionCount σ := by
  classical
  let c : Fin n → ℕ := fun i => ((Finset.Ioi i).filter (fun j => σ j < σ i)).card
  have hlocal (i : Fin n) :
      (∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1)) =
        (-1 : ℤˣ) ^ c i := by
    calc
      _ = ∏ j ∈ Finset.Ioi i, (if σ j < σ i then (-1 : ℤˣ) else 1) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hij : i < j := Finset.mem_Ioi.mp hj
        have hne : σ i ≠ σ j := fun h => (ne_of_lt hij) (σ.injective h)
        rcases lt_or_gt_of_ne hne with h | h
        · simp [h, not_lt_of_ge h.le]
        · simp [h, not_lt_of_ge h.le]
      _ = ∏ _j ∈ (Finset.Ioi i).filter (fun j => σ j < σ i), (-1 : ℤˣ) := by
        rw [Finset.prod_filter]
      _ = _ := by simp [c]
  have hp (s : Finset (Fin n)) :
      (∏ i ∈ s, (-1 : ℤˣ) ^ c i) = (-1 : ℤˣ) ^ (∑ i ∈ s, c i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.prod_insert, Finset.sum_insert, ha, ih, pow_add]
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  calc
    _ = ∏ i : Fin n, (-1 : ℤˣ) ^ c i := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hlocal i
    _ = _ := hp Finset.univ

theorem inversion_sign_int {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.sign : ℤ) = (-1 : ℤ) ^ inversionCount σ := by
  have h := congrArg (fun x : ℤˣ => (x : ℤ)) (inversion_sign σ)
  simpa using h

def modularMap (u r : ℕ) (hr : 0 < r) (i : Fin r) : Fin r :=
  ⟨(u * i.val) % r, Nat.mod_lt _ hr⟩

theorem modularMap_injective (u r : ℕ) (hr : 0 < r) (hc : u.Coprime r) :
    Function.Injective (modularMap u r hr) := by
  intro i j h
  have hm : u * i.val ≡ u * j.val [MOD r] := by
    change (u * i.val) % r = (u * j.val) % r
    exact congrArg Fin.val h
  have heq : i.val ≡ j.val [MOD r] := by
    exact Nat.ModEq.cancel_left_of_coprime hc.symm hm
  apply Fin.ext
  change i.val % r = j.val % r at heq
  simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using heq

noncomputable def modularPermutation (u r : ℕ) (hr : 0 < r) (hc : u.Coprime r) :
    Equiv.Perm (Fin r) :=
  Equiv.ofBijective (modularMap u r hr)
    ⟨modularMap_injective u r hr hc,
      (Finite.injective_iff_surjective).mp (modularMap_injective u r hr hc)⟩

theorem modularPermutation_apply (u r : ℕ) (hr : 0 < r) (hc : u.Coprime r) (i : Fin r) :
    (modularPermutation u r hr hc i).val = (u * i.val) % r := by rfl

theorem modularPermutation_zero (u r : ℕ) (hr : 0 < r) (hc : u.Coprime r) :
    modularPermutation u r hr hc ⟨0, hr⟩ = ⟨0, hr⟩ := by
  apply Fin.ext
  rw [modularPermutation_apply]
  simp

def modularInversionCount (u r : ℕ) : ℕ :=
  ∑ i : Fin r, ((Finset.Ioi i).filter (fun j => (u * j.val) % r < (u * i.val) % r)).card

theorem modular_inversion_count_exact (u r : ℕ) (hr : 0 < r) (hc : u.Coprime r) :
    inversionCount (modularPermutation u r hr hc) = modularInversionCount u r := by
  classical
  unfold inversionCount modularInversionCount
  apply Finset.sum_congr rfl
  intro i hi
  congr 1

theorem modular_inversion_sign (u r : ℕ) (hr : 0 < r) (hc : u.Coprime r) :
    ((modularPermutation u r hr hc).sign : ℤ) = (-1 : ℤ) ^ modularInversionCount u r := by
  rw [inversion_sign_int, modular_inversion_count_exact]

end FinalProof.Citadel75B
