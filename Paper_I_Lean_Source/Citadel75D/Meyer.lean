import Citadel75B.InversionSign
import Dedekind.ReciprocityUniversal
import Mathlib.Tactic

-- Test 92-R3: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.deprecated false

open Finset
open scoped BigOperators
open FinalProof.Citadel75B

namespace FinalProof.Citadel75D

theorem paperI_meyer
    (u r : ℕ)
    (hr : 0 < r)
    (hc : u.Coprime r) :
    (modularInversionCount u r : ℚ) =
      -3 * (r : ℚ) * dedekindZ (u : ℤ) r +
      ((r : ℚ) - 1) * ((r : ℚ) - 2) / 4 := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℚ, ∀ k, A k = (((u * k) % r : ℕ) : ℚ) :=
    ⟨fun k => (((u * k) % r : ℕ) : ℚ), fun _ => rfl⟩
  have hA0 : A 0 = 0 := by
    rw [hA 0]
    simp

  -- ===================================================================
  -- reflection identity
  -- ===================================================================
  have h_refl : ∀ (a : ℕ → ℚ) (n : ℕ),
      ∑ i ∈ range n, a (n - i) = ∑ k ∈ range n, a k + a n - a 0 := by
    intro a n
    have h1 : ∑ j ∈ range n, a (n - 1 - j + 1) = ∑ j ∈ range n, a (j + 1) :=
      Finset.sum_range_reflect (fun k => a (k + 1)) n
    have h2 : ∑ i ∈ range n, a (n - i) = ∑ j ∈ range n, a (n - 1 - j + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      have h3 : n - 1 - i + 1 = n - i := by omega
      rw [h3]
    have h3 := Finset.sum_range_succ' a n
    have h4 := Finset.sum_range_succ a n
    linarith

  -- ===================================================================
  -- STEP 2 (summation over the triangular domain), generic in a
  -- ===================================================================
  have tri : ∀ (a : ℕ → ℚ) (n : ℕ),
      ∑ i ∈ range n, ∑ j ∈ range n,
          (if i < j then a i - a j + a (j - i) else 0) =
        ∑ k ∈ range n, ((2 * (n : ℚ) - 1 - 3 * (k : ℚ)) * a k) - (n : ℚ) * a 0 := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 : ∑ j ∈ range n, (if n < j then a n - a j + a (j - n) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' : j < n := Finset.mem_range.mp hj
        have hnj : ¬ n < j := by omega
        rw [if_neg hnj]
      have h1 : ∀ i ∈ range n,
          (if i < n then a i - a n + a (n - i) else 0) = a i - a n + a (n - i) := by
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        rw [if_pos hi']
      have hL : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            (if i < j then a i - a j + a (j - i) else 0) =
          ∑ i ∈ range n, ∑ j ∈ range n, (if i < j then a i - a j + a (j - i) else 0)
            + ∑ i ∈ range n, (a i - a n + a (n - i)) := by
        simp only [Finset.sum_range_succ]
        rw [h0, Finset.sum_add_distrib, Finset.sum_congr rfl h1]
        simp
      have hR : ∑ k ∈ range n, ((2 * ((n + 1 : ℕ) : ℚ) - 1 - 3 * (k : ℚ)) * a k) =
          ∑ k ∈ range n, ((2 * (n : ℚ) - 1 - 3 * (k : ℚ)) * a k)
            + 2 * ∑ k ∈ range n, a k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring
      have hB : ∑ i ∈ range n, (a i - a n + a (n - i)) =
          ∑ i ∈ range n, a i - (n : ℚ) * a n
            + (∑ k ∈ range n, a k + a n - a 0) := by
        have hc0 : ∑ _i ∈ range n, a n = (n : ℚ) * a n := by simp
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hc0, h_refl a n]
      rw [hL, ih, Finset.sum_range_succ, hR, hB]
      push_cast
      ring

  -- ===================================================================
  -- STEP 1 (residue identity):  r * 1[a_j < a_i] = a_i - a_j + a_{j-i}
  -- ===================================================================
  have key : ∀ i j : ℕ, i < j → j < r →
      (r : ℚ) * (if (u * j) % r < (u * i) % r then (1 : ℚ) else 0) =
        A i - A j + A (j - i) := by
    intro i j hij hjr
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    have hd : i + d - i = d := by omega
    rw [hd, hA i, hA (i + d), hA d]
    have hx : (u * i) % r < r := Nat.mod_lt _ hr
    have hy : (u * d) % r < r := Nat.mod_lt _ hr
    have hmod : (u * (i + d)) % r = ((u * i) % r + (u * d) % r) % r := by
      rw [mul_add, Nat.add_mod (u * i) (u * d) r]
    by_cases hcA : r ≤ (u * i) % r + (u * d) % r
    · have hz : (u * (i + d)) % r = (u * i) % r + (u * d) % r - r := by
        rw [hmod, Nat.mod_eq_sub_mod hcA]
        exact Nat.mod_eq_of_lt (by omega)
      have hlt : (u * (i + d)) % r < (u * i) % r := by omega
      have hcast : (((u * (i + d)) % r : ℕ) : ℚ) + (r : ℚ) =
          (((u * i) % r : ℕ) : ℚ) + (((u * d) % r : ℕ) : ℚ) := by
        exact_mod_cast (by omega : (u * (i + d)) % r + r = (u * i) % r + (u * d) % r)
      rw [if_pos hlt]
      linarith
    · have hz : (u * (i + d)) % r = (u * i) % r + (u * d) % r := by
        rw [hmod]
        exact Nat.mod_eq_of_lt (by omega)
      have hnlt : ¬ (u * (i + d)) % r < (u * i) % r := by omega
      have hcast : (((u * (i + d)) % r : ℕ) : ℚ) =
          (((u * i) % r : ℕ) : ℚ) + (((u * d) % r : ℕ) : ℚ) := by
        exact_mod_cast hz
      rw [if_neg hnlt]
      linarith

  -- ===================================================================
  -- inversion count as a double sum over range r
  -- ===================================================================
  have hI : (modularInversionCount u r : ℚ) =
      ∑ i ∈ range r, ∑ j ∈ range r,
        (if i < j ∧ (u * j) % r < (u * i) % r then (1 : ℚ) else 0) := by
    have h1 : ∀ i : Fin r,
        ((((Finset.Ioi i).filter
          (fun j : Fin r => (u * j.val) % r < (u * i.val) % r)).card : ℕ) : ℚ) =
        ∑ j ∈ range r,
          (if i.val < j ∧ (u * j) % r < (u * i.val) % r then (1 : ℚ) else 0) := by
      intro i
      have hs : (Finset.Ioi i).filter
            (fun j : Fin r => (u * j.val) % r < (u * i.val) % r) =
          Finset.univ.filter
            (fun j : Fin r => i.val < j.val ∧ (u * j.val) % r < (u * i.val) % r) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and]
          <;> exact Iff.rfl
      have hfin := Fin.sum_univ_eq_sum_range
        (fun j : ℕ => if i.val < j ∧ (u * j) % r < (u * i.val) % r
          then (1 : ℚ) else 0) r
      first
        | rw [hs, Finset.card_filter]
        | rw [hs, Finset.card_eq_sum_ones, Finset.sum_filter]
      first
        | (push_cast; exact hfin)
        | (push_cast; simpa using hfin)
        | simpa using hfin
    calc (modularInversionCount u r : ℚ)
        = ∑ i : Fin r, ((((Finset.Ioi i).filter
            (fun j : Fin r => (u * j.val) % r < (u * i.val) % r)).card : ℕ) : ℚ) := by
          first
            | (simp only [modularInversionCount, Nat.cast_sum]; done)
            | (unfold modularInversionCount; push_cast; rfl)
            | simp [modularInversionCount]
      _ = ∑ i : Fin r, ∑ j ∈ range r,
            (if i.val < j ∧ (u * j) % r < (u * i.val) % r then (1 : ℚ) else 0) :=
          Finset.sum_congr rfl (fun i _ => h1 i)
      _ = ∑ i ∈ range r, ∑ j ∈ range r,
            (if i < j ∧ (u * j) % r < (u * i) % r then (1 : ℚ) else 0) :=
          Fin.sum_univ_eq_sum_range
            (fun i => ∑ j ∈ range r,
              (if i < j ∧ (u * j) % r < (u * i) % r then (1 : ℚ) else 0)) r

  -- r * I = triangular sum of (a_i - a_j + a_{j-i})
  have hrI : (r : ℚ) * (modularInversionCount u r : ℚ) =
      ∑ i ∈ range r, ∑ j ∈ range r,
        (if i < j then A i - A j + A (j - i) else 0) := by
    rw [hI, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i < j
    · have hjr : j < r := Finset.mem_range.mp hj
      have hk := key i j hij hjr
      have hite : (if i < j ∧ (u * j) % r < (u * i) % r then (1 : ℚ) else 0) =
          (if (u * j) % r < (u * i) % r then (1 : ℚ) else 0) := by
        by_cases hP : (u * j) % r < (u * i) % r
        · have hc2 : i < j ∧ (u * j) % r < (u * i) % r := ⟨hij, hP⟩
          rw [if_pos hc2, if_pos hP]
        · have hc2 : ¬ (i < j ∧ (u * j) % r < (u * i) % r) := fun h => hP h.2
          rw [if_neg hc2, if_neg hP]
      rw [hite, hk, if_pos hij]
    · have hnc : ¬ (i < j ∧ (u * j) % r < (u * i) % r) := fun h => hij h.1
      rw [if_neg hnc, mul_zero, if_neg hij]

  -- ===================================================================
  -- STEP 2 closed:  r * I = (2r-1) * sum a_k - 3 * sum k a_k
  -- ===================================================================
  have E1 : (r : ℚ) * (modularInversionCount u r : ℚ) =
      (2 * (r : ℚ) - 1) * (∑ k ∈ range r, A k)
        - 3 * (∑ k ∈ range r, (k : ℚ) * A k) := by
    rw [hrI, tri A r, hA0, mul_zero, sub_zero]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring

  -- ===================================================================
  -- STEP 3:  sum a_k = sum k = r(r-1)/2 via the certified permutation
  -- ===================================================================
  have hsum : ∑ k ∈ range r, A k = ∑ k ∈ range r, (k : ℚ) := by
    have h1 := Equiv.sum_comp (modularPermutation u r hr hc)
      (fun i : Fin r => ((i.val : ℕ) : ℚ))
    have h2 : ∑ i : Fin r, (((modularPermutation u r hr hc i).val : ℕ) : ℚ) =
        ∑ i : Fin r, A i.val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [modularPermutation_apply u r hr hc i, hA]
    calc ∑ k ∈ range r, A k
        = ∑ i : Fin r, A i.val := (Fin.sum_univ_eq_sum_range A r).symm
      _ = ∑ i : Fin r, (((modularPermutation u r hr hc i).val : ℕ) : ℚ) := h2.symm
      _ = ∑ i : Fin r, ((i.val : ℕ) : ℚ) := h1
      _ = ∑ k ∈ range r, (k : ℚ) :=
          Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℚ)) r

  have hgauss : ∀ n : ℕ, ∑ k ∈ range n, (k : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

  -- ===================================================================
  -- STEP 4: expand the actual Dedekind-sum definition
  -- ===================================================================
  have hsaw : ∀ x : ℕ, sawNat x r =
      if x % r = 0 then 0 else ((x % r : ℕ) : ℚ) / (r : ℚ) - 1 / 2 := by
    intro x
    first
      | rfl
      | (simp only [sawNat])
      | (unfold sawNat; rfl)

  have hterm : ∀ k ∈ range r,
      sawNat k r * sawNat (u * k) r =
        ((k : ℚ) / r - 1 / 2) * (A k / r - 1 / 2)
          - (if k = 0 then (1 : ℚ) / 4 else 0) := by
    intro k hk
    have hkr : k < r := Finset.mem_range.mp hk
    rw [hsaw k, hsaw (u * k), ← hA k]
    by_cases hk0 : k = 0
    · subst hk0
      first
        | (norm_num [hA0]; done)
        | (simp [hA0]; norm_num)
    · have hmod1 : k % r = k := Nat.mod_eq_of_lt hkr
      have hk1 : k % r ≠ 0 := by
        rw [hmod1]
        exact hk0
      have hmod2 : (u * k) % r ≠ 0 := by
        intro h
        have hdvd : r ∣ u * k := Nat.dvd_of_mod_eq_zero h
        have hdvd2 : r ∣ k := by
          first
            | exact Nat.Coprime.dvd_of_dvd_mul_left hc.symm hdvd
            | exact Nat.Coprime.dvd_of_dvd_mul_right hc.symm hdvd
            | exact (Nat.Coprime.dvd_mul_left hc.symm).mp hdvd
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd2
        omega
      rw [if_neg hk1, if_neg hmod2, hmod1, if_neg hk0]
      ring

  have hind : ∑ k ∈ range r, (if k = 0 then (1 : ℚ) / 4 else 0) = 1 / 4 := by
    first
      | (rw [Finset.sum_ite_eq']; simp [hr])
      | simp [hr]

  -- 4 r^2 * s(u,r) = 4 T1 - 2 r T2 - 2 r T3 + r^3 - r^2
  have hE4 : 4 * (r : ℚ) ^ 2 * dedekindZ (u : ℤ) r =
      4 * (∑ k ∈ range r, (k : ℚ) * A k)
        - 2 * (r : ℚ) * (∑ k ∈ range r, (k : ℚ))
        - 2 * (r : ℚ) * (∑ k ∈ range r, A k)
        + (r : ℚ) ^ 3 - (r : ℚ) ^ 2 := by
    have hX : ∀ k ∈ range r,
        4 * (r : ℚ) ^ 2 * (((k : ℚ) / r - 1 / 2) * (A k / r - 1 / 2)) =
          4 * ((k : ℚ) * A k) - (2 * (r : ℚ)) * (k : ℚ)
            - (2 * (r : ℚ)) * A k + (r : ℚ) ^ 2 := by
      intro k _
      first
        | (field_simp; ring)
        | field_simp
        | ring
    have hsplit : ∑ k ∈ range r,
        (4 * ((k : ℚ) * A k) - (2 * (r : ℚ)) * (k : ℚ)
          - (2 * (r : ℚ)) * A k + (r : ℚ) ^ 2) =
        4 * (∑ k ∈ range r, (k : ℚ) * A k)
          - (2 * (r : ℚ)) * (∑ k ∈ range r, (k : ℚ))
          - (2 * (r : ℚ)) * (∑ k ∈ range r, A k)
          + (r : ℚ) * (r : ℚ) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      simp
    have hded : dedekindNat u r = ∑ k ∈ range r, sawNat k r * sawNat (u * k) r := rfl
    rw [dedekindZ_nat_agrees u r, hded, Finset.sum_congr rfl hterm,
      Finset.sum_sub_distrib, hind, mul_sub, Finset.mul_sum,
      Finset.sum_congr rfl hX, hsplit]
    ring

  -- ===================================================================
  -- STEP 5: close Meyer by algebra
  -- ===================================================================
  have E2 : ∑ k ∈ range r, A k = ∑ k ∈ range r, (k : ℚ) := hsum
  have E3 : ∑ k ∈ range r, (k : ℚ) = (r : ℚ) * ((r : ℚ) - 1) / 2 := hgauss r
  apply mul_left_cancel₀ hr'
  linear_combination E1 + (3 / 4 : ℚ) * hE4 + ((r : ℚ) / 2 - 1) * E2
    + (-(r : ℚ) - 1) * E3

end FinalProof.Citadel75D
