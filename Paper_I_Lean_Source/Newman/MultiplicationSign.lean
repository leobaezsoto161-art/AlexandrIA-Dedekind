
import Newman.FiberSign
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fin.Basic

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unreachableTactic false

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Equiv Finset
open scoped BigOperators

namespace FinalProof.Newman76C

-- Modular multiplication on actual finite residues.

def modularMap
    (u n : ℕ)
    (hn : 0 < n)
    (x : Fin n) : Fin n :=
  ⟨(u * x.val) % n, Nat.mod_lt _ hn⟩

theorem modularMap_injective
    (u n : ℕ)
    (hn : 0 < n)
    (hc : u.Coprime n) :
    Function.Injective (modularMap u n hn) := by
  intro x y h
  have hm :
      u * x.val ≡ u * y.val [MOD n] :=
    congrArg Fin.val h
  have hg : n.gcd u = 1 := by
    rw [Nat.gcd_comm]
    exact hc
  have hh :=
    Nat.ModEq.cancel_left_of_coprime hg hm
  apply Fin.ext
  change x.val % n = y.val % n at hh
  simpa [
    Nat.mod_eq_of_lt x.isLt,
    Nat.mod_eq_of_lt y.isLt
  ] using hh

noncomputable def modularPermutation
    (u n : ℕ)
    (hn : 0 < n)
    (hc : u.Coprime n) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (modularMap u n hn)
    (Finite.injective_iff_bijective.mp
      (modularMap_injective u n hn hc))

@[simp]
theorem modularPermutation_val
    (u n : ℕ)
    (hn : 0 < n)
    (hc : u.Coprime n)
    (x : Fin n) :
    (modularPermutation u n hn hc x).val =
      (u * x.val) % n := rfl

-- Finite cyclic translation.

def translationMap
    (n t : ℕ)
    (hn : 0 < n)
    (x : Fin n) : Fin n :=
  ⟨(x.val + t) % n, Nat.mod_lt _ hn⟩

theorem translationMap_injective
    (n t : ℕ)
    (hn : 0 < n) :
    Function.Injective (translationMap n t hn) := by
  intro x y h
  have hxy :
      x.val + t ≡ y.val + t [MOD n] :=
    congrArg Fin.val h
  have hh : x.val ≡ y.val [MOD n] := by
    first
    | exact Nat.ModEq.add_right_cancel' t hxy
    | exact Nat.ModEq.add_right_cancel hxy
    | exact?
  apply Fin.ext
  change x.val % n = y.val % n at hh
  simpa [
    Nat.mod_eq_of_lt x.isLt,
    Nat.mod_eq_of_lt y.isLt
  ] using hh

noncomputable def translation
    (n t : ℕ)
    (hn : 0 < n) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (translationMap n t hn)
    (Finite.injective_iff_bijective.mp
      (translationMap_injective n t hn))

@[simp]
theorem translation_val
    (n t : ℕ)
    (hn : 0 < n)
    (x : Fin n) :
    (translation n t hn x).val =
      (x.val + t) % n := rfl

theorem translation_pow_val
    (n t : ℕ)
    (hn : 0 < n)
    (k : ℕ)
    (x : Fin n) :
    ((translation n t hn ^ k) x).val =
      (x.val + k*t) % n := by
  induction k with
  | zero =>
      simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
      rw [pow_succ']
      change
        (translation n t hn
          ((translation n t hn ^ k) x)).val = _
      rw [translation_val, ih]
      rw [Nat.mod_add_mod]
      congr 1
      ring

theorem translation_odd_sign
    (n t : ℕ)
    (hn : 0 < n)
    (ho : Odd n) :
    (translation n t hn).sign = 1 := by
  apply FinalProof.Newman76B.permutation_sign_of_odd_power
    (translation n t hn) n ho
  apply Equiv.ext
  intro x
  apply Fin.ext
  rw [translation_pow_val]
  change (x.val + n*t) % n = x.val
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt x.isLt

-- Coordinates: (i,j) corresponds to i + a*j.
-- finProdFinEquiv uses the opposite coordinate order,
-- so first exchange the two factors.

def coordinates (a b : ℕ) :
    Fin a × Fin b ≃ Fin (a*b) :=
  (Equiv.prodComm (Fin a) (Fin b)).trans
    (finProdFinEquiv.trans
      (finCongr (Nat.mul_comm b a)))

@[simp]
theorem coordinates_val
    (a b : ℕ)
    (x : Fin a × Fin b) :
    (coordinates a b x).val =
      x.1.val + a*x.2.val := by
  rcases x with ⟨i,j⟩
  simp [coordinates, finProdFinEquiv_apply_val]

-- Exact arithmetic identity behind the decomposition.

theorem coordinate_arithmetic
    (u a b i j : ℕ)
    (ha : 0 < a)
    (hb : 0 < b)
    (hi : i < a) :
    (u * (i + a*j)) % (a*b) =
      (u*i)%a +
        a*((u*j + (u*i)/a)%b) := by

  let r := (u*i)%a
  let q := (u*i)/a
  let s := (u*j + q)%b
  let k := (u*j + q)/b

  have hr : r < a := Nat.mod_lt _ ha
  have hs : s < b := Nat.mod_lt _ hb

  have h1 : r + a*q = u*i := by
    dsimp [r,q]
    exact Nat.mod_add_div _ _

  have h2 : s + b*k = u*j + q := by
    dsimp [s,k]
    exact Nat.mod_add_div _ _

  have h3 :
      u*(i+a*j) =
        (r+a*s) + (a*b)*k := by
    calc
      u*(i+a*j) =
        u*i + a*(u*j) := by ring
      _ = r + a*(u*j+q) := by
        rw [← h1]
        ring
      _ = (r+a*s)+(a*b)*k := by
        rw [← h2]
        ring

  have hlt : r+a*s < a*b := by
    have hh : a*(s+1) ≤ a*b :=
      Nat.mul_le_mul_left a (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega

  change
    (u*(i+a*j))%(a*b) = r+a*s

  rw [h3, Nat.add_mul_mod_self_left]

  exact Nat.mod_eq_of_lt hlt

-- Main theorem:
-- No coprimality hypothesis between a and b.

theorem modular_sign_mul
    (u a b : ℕ)
    (ha : 0 < a)
    (hb : 0 < b)
    (hoa : Odd a)
    (hob : Odd b)
    (hc : u.Coprime (a*b)) :
    (modularPermutation
      u (a*b) (Nat.mul_pos ha hb) hc).sign =
      (modularPermutation u a ha
        (Nat.coprime_mul_iff_right.mp hc).1).sign *
      (modularPermutation u b hb
        (Nat.coprime_mul_iff_right.mp hc).2).sign := by

  let hca := (Nat.coprime_mul_iff_right.mp hc).1
  let hcb := (Nat.coprime_mul_iff_right.mp hc).2

  let pa := modularPermutation u a ha hca
  let pb := modularPermutation u b hb hcb
  let pab :=
    modularPermutation u (a*b)
      (Nat.mul_pos ha hb) hc

  let e := coordinates a b

  let L : Equiv.Perm (Fin a × Fin b) :=
    Equiv.prodCongrLeft
      (fun _ : Fin b => pa)

  let R : Equiv.Perm (Fin a × Fin b) :=
    Equiv.prodCongrRight
      (fun _ : Fin a => pb)

  let T : Equiv.Perm (Fin a × Fin b) :=
    Equiv.prodCongrRight
      (fun i : Fin a =>
        translation b ((u*i.val)/a) hb)

  have hdecomp :
      e.symm.permCongr pab = L*T*R := by

    apply Equiv.ext
    intro x

    apply e.injective

    rcases x with ⟨i,j⟩

    apply Fin.ext

    change
      (e ((e.symm.permCongr pab) (i,j))).val =
        (e ((L*T*R) (i,j))).val

    have hh :=
      coordinate_arithmetic
        u a b i.val j.val ha hb i.isLt

    rw [Equiv.permCongr_apply]
    rw [Equiv.symm_symm, Equiv.apply_symm_apply]
    simp only [
      Equiv.Perm.mul_apply,
      L, R, T,
      Equiv.prodCongrLeft,
      Equiv.prodCongrRight
    ]
    first
    | simpa [e, pab, pa, pb, Nat.mod_add_mod] using hh
    | simpa [e, pab, pa, pb, Nat.mod_add_mod] using hh.symm
    | simp [e, pab, pa, pb, Nat.mod_add_mod]

  have hL :
      L.sign = pa.sign ^ b := by
    dsimp [L]
    rw [Equiv.Perm.sign_prodCongrLeft]
    simp

  have hR :
      R.sign = pb.sign ^ a := by
    dsimp [R]
    simpa using
      FinalProof.Newman76B.constant_fiber_sign
        (α := Fin a) pb

  have hT : T.sign = 1 := by
    dsimp [T]
    rw [Equiv.Perm.sign_prodCongrRight]
    apply Finset.prod_eq_one
    intro i hi
    exact translation_odd_sign
      b ((u*i.val)/a) hb hob

  have hoddPow
      (s : ℤˣ) (n : ℕ) (hn : Odd n) :
      s^n = s := by

    have hs :
        (s : ℤ) = 1 ∨ (s : ℤ) = -1 :=
      Int.isUnit_iff.mp s.isUnit

    rcases hs with hs | hs

    · have he : s = 1 := Units.ext hs
      simp [he]

    · have he : s = -1 := Units.ext hs
      rw [he, hn.neg_one_pow]

  have hsign :
      (e.symm.permCongr pab).sign =
        pab.sign :=
    FinalProof.Newman76B.coordinate_sign
      e.symm pab

  rw [hdecomp, map_mul, map_mul,
    hL, hT, hR] at hsign

  rw [hoddPow _ _ hob,
      hoddPow _ _ hoa,
      mul_one] at hsign

  exact hsign.symm

end FinalProof.Newman76C
