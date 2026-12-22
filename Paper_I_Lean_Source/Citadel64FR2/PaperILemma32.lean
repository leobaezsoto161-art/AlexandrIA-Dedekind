
import Citadel64ER2.JacobiCRTSeed
import Citadel64B.PrimeReciprocity
import Citadel64DR3.ActualMatrixGaussParity
import Dedekind.ConsolidationLemma21
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas

open Finset
open FinalProof
open FinalProof.Consolidation

namespace FinalProof.Citadel64FR2

set_option maxHeartbeats 2000000 in
theorem paperI_lemma_3_2
    (q : ℕ)
    (hq : 1 < q)
    (ho : Odd q)
    (hns : ¬ ∃ m : ℕ, q = m^2) :
    ∃ B : SL,
      B ∈ family q ∧
      ∃ w : ℤ,
        weight (q.gcd 3) B = (w : ℚ) ∧
        Odd w := by

  classical

  -- ======================================================
  -- 1. UNIVERSAL CHARACTER NONTRIVIALITY AND PRIME SELECTION
  -- ======================================================

  obtain ⟨a, hac, ha4, hJa⟩ :=
    FinalProof.Citadel64ER2.jacobi_crt_seed
      q hq ho hns

  obtain ⟨p, hpbig, hp, hp4, hJq⟩ :=
    FinalProof.Citadel64B.prime_selection_reciprocity
      q a hq ho hac ha4 hJa

  let : Fact p.Prime := ⟨hp⟩

  have hp_pos : 0 < p := hp.pos

  have hp2 : p ≠ 2 := by omega

  have hqp : q < p := by omega

  have hqpos : 0 < q := by omega

  have hqZ : (q : ZMod p) ≠ 0 := by

    intro hz

    have hv := congrArg ZMod.val hz

    simp only [
      ZMod.val_natCast,
      ZMod.val_zero
    ] at hv

    rw [Nat.mod_eq_of_lt hqp] at hv

    omega

  let j := p / 4

  have hpj : p = 4*j+1 := by
    dsimp [j]
    omega

  -- ======================================================
  -- 2. A SQUARE ROOT OF MINUS ONE IN THE PRIME FIELD
  -- ======================================================

  have hpodd : Odd p := by
    rw [Nat.odd_iff]
    omega

  have hJneg :
      jacobiSym (-1) p = 1 := by
    rw [jacobiSym.at_neg_one hpodd]
    first
    | exact ZMod.χ₄_nat_one_mod_four hp4
  have hsquare :
      IsSquare (-1 : ZMod p) := by

    first
    | simpa using
        (ZMod.isSquare_of_jacobiSym_eq_one
          hJneg :
            IsSquare ((-1 : ℤ) : ZMod p))
  obtain ⟨z, hz⟩ := hsquare

  have hzsq : z^2 = (-1 : ZMod p) := by

    simpa [pow_two] using hz.symm

  have hz0 : z ≠ 0 := by

    intro hzero

    rw [hzero] at hzsq

    simp at hzsq

  -- Solve q*u = z in ZMod p and take the natural residue.

  let v : ZMod p := (q : ZMod p)⁻¹ * z

  let u : ℕ := v.val

  have hv0 : v ≠ 0 := by

    exact mul_ne_zero
      (inv_ne_zero hqZ)
      hz0

  have huZ : (u : ZMod p) = v := by

    simp [u]

  have hu0 : (u : ZMod p) ≠ 0 := by

    rw [huZ]

    exact hv0

  have hu_pos : 0 < u := by

    by_contra h

    have huz : u = 0 := by omega

    apply hu0

    simp [huz]

  have hu_lt : u < p := by

    exact v.val_lt

  have hqu :
      (q : ZMod p) * (u : ZMod p) = z := by

    rw [huZ]

    unfold v

    rw [
      ← mul_assoc,
      mul_inv_cancel₀ hqZ,
      one_mul
    ]

  -- ======================================================
  -- 3. EXACT DETERMINANT-ONE MATRIX
  -- ======================================================

  have hzero :
      ((q*q*u*u+1 : ℕ) : ZMod p) = 0 := by

    push_cast

    calc

      (q : ZMod p) * q * u * u + 1 =
          ((q : ZMod p) * u)^2 + 1 := by
        ring

      _ = z^2 + 1 := by rw [hqu]

      _ = 0 := by rw [hzsq]; ring

  have hdiv : p ∣ q*q*u*u+1 := by

    have hh := congrArg ZMod.val hzero

    simp only [
      ZMod.val_natCast,
      ZMod.val_zero
    ] at hh

    exact Nat.dvd_of_mod_eq_zero hh

  let D := (q*q*u*u+1)/p

  have hdet :
      D*p = q*q*u*u+1 := by

    exact Nat.div_mul_cancel hdiv

  have hDpos : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro hDz
    have hbad := hdet
    rw [hDz, zero_mul] at hbad
    omega

  let B : SL :=
    familyMatrix q D u p hdet

  have hB : B ∈ family q := by

    first
    | exact familyMatrix_mem
        q D u p hdet hqpos hDpos hu_pos hp_pos
  have huB : (B 0 1).toNat = u := by

    simp [B, familyMatrix]

  have hpB : (B 1 1).toNat = p := by

    simp [B, familyMatrix]

  -- Every nonzero residue remains nonzero
  -- after multiplication by u.

  have hnz :
      ∀ i : ℕ,
        0 < i →
        i < p →
        (u*i)%p ≠ 0 := by

    intro i hi hip hzmod

    have hiZ : (i : ZMod p) ≠ 0 := by

      intro h

      have hv := congrArg ZMod.val h

      simp only [
        ZMod.val_natCast,
        ZMod.val_zero
      ] at hv

      rw [Nat.mod_eq_of_lt hip] at hv

      omega

    have hmul :
        (u : ZMod p) * (i : ZMod p) ≠ 0 :=
      mul_ne_zero hu0 hiZ

    apply hmul

    have heq :
        ((u*i : ℕ) : ZMod p) = 0 := by

      first
      | exact
          (ZMod.natCast_eq_zero_iff _ _).mpr
            (Nat.dvd_of_mod_eq_zero hzmod)
    simpa only [Nat.cast_mul] using heq

  -- ======================================================
  -- 4. THE MANUSCRIPT LEVEL Hd IS AN EVEN INTEGER
  -- ======================================================

  have hd_cases :
      q.gcd 3 = 1 ∨ q.gcd 3 = 3 := by

    have hh : q.gcd 3 ∣ 3 :=
      Nat.gcd_dvd_right q 3

    first
    | exact
        (Nat.dvd_prime
          (by decide : Nat.Prime 3)).mp hh
  have hdodd : Odd (q.gcd 3 : ℤ) := by

    rcases hd_cases with hd1 | hd3

    · rw [hd1]
      decide

    · rw [hd3]
      decide

  have hQ8 : 8 ∣ q^2-1 := by

    have hodd := Nat.odd_iff.mp ho

    have hm : q^2 % 8 = 1 := by

      rw [pow_two, Nat.mul_mod]

      have hr : q % 8 < 8 :=
        Nat.mod_lt _ (by decide)

      have hpar :
          (q%8)%2 = 1 := by

        omega

      interval_cases h : q%8 <;>
        simp_all

    have hq2 : 1 ≤ q^2 := by

      nlinarith

    apply Nat.dvd_of_mod_eq_zero

    omega

  have h3mul : 3 ∣ q.gcd 3 * (q^2-1) := by

    rcases hd_cases with hd1 | hd3

    · rw [hd1, one_mul]

      have hq3 : q%3 ≠ 0 := by

        intro hz

        have hg : q.gcd 3 = 3 := by

          apply Nat.gcd_eq_right

          exact Nat.dvd_of_mod_eq_zero hz

        omega

      have hm : q^2 % 3 = 1 := by

        rw [pow_two, Nat.mul_mod]

        have hr : q%3 < 3 :=
          Nat.mod_lt _ (by decide)

        interval_cases h : q%3 <;>
          simp_all

      apply Nat.dvd_of_mod_eq_zero

      have hq2 : 1 ≤ q^2 := by
        nlinarith

      omega

    · rw [hd3]

      exact dvd_mul_right 3 _

  have h8mul :
      8 ∣ q.gcd 3 * (q^2-1) := by

    exact dvd_mul_of_dvd_right hQ8 _

  have h24 :
      24 ∣ q.gcd 3 * (q^2-1) := by

    have hc : Nat.Coprime 3 8 := by decide

    have hh :=
      hc.mul_dvd_of_dvd_of_dvd
        h3mul h8mul

    simpa using hh

  obtain ⟨k, hk⟩ := h24

  let H : ℤ := 2*(k : ℤ)

  have hH : Even H := by

    exact ⟨(k : ℤ), by
      unfold H
      ring⟩

  have hlevel :
      (q.gcd 3 : ℚ) *
        ((q : ℚ)^2-1)/12 =
        (H : ℚ) := by

    have hq2 : 1 ≤ q^2 := by
      nlinarith

    have hkQ :
        (q.gcd 3 : ℚ) *
          ((q : ℚ)^2-1) =
          24*(k : ℚ) := by

      exact_mod_cast hk

    rw [hkQ]

    unfold H

    push_cast

    ring

  -- ======================================================
  -- 5. REUSE THE CERTIFIED ACTUAL MATRIX PARITY THEOREM
  -- ======================================================

  obtain ⟨w, hw, hwpar⟩ :=
    FinalProof.Citadel64DR3.actual_matrix_gauss_parity
      q p j u hq ho hpj
      B hB huB hpB hu0 hnz
      H hH hdodd hlevel

  let G : ℕ :=
    ((Ico 1 (p/2).succ).filter
      (fun x : ℕ => p/2 < (u*x)%p)).card

  change
    (w : ZMod 2) =
      (j : ZMod 2) + (G : ZMod 2)
    at hwpar

  -- ======================================================
  -- 6. GAUSS SIGN AND THE REQUIRED ODD WEIGHT
  -- ======================================================

  have huLeg :
      legendreSym p (u : ℤ) =
        (-1 : ℤ)^G := by

    have h := ZMod.gauss_lemma
      (p := p)
      (a := (u : ℤ))
      hp2
      (by simpa using hu0)

    simpa only [
      G,
      Int.cast_natCast,
      ← Nat.cast_mul,
      ZMod.val_natCast
    ] using h

  have legendre_jacobi (x : ℤ) :
      legendreSym p x = jacobiSym x p := by
    first
    | exact jacobiSym.legendreSym.to_jacobiSym p x
  have hqLeg :
      legendreSym p (q : ℤ) = -1 := by

    rw [legendre_jacobi]

    exact hJq

  have hzLeg :
      legendreSym p (z.val : ℤ) =
        (-1 : ℤ)^j := by

    have hzEuler :=
      legendreSym.eq_pow p
        (z.val : ℤ)

    have hhalf :
        p/2 = 2*j := by omega

    have hzEuler' :
        ((legendreSym p
          (z.val : ℤ) : ℤ) : ZMod p) =
          (-1 : ZMod p)^j := by

      calc

        _ = z^(p/2) := by

          simpa using hzEuler

        _ = (-1 : ZMod p)^j := by

          rw [hhalf, pow_mul, hzsq]

    have hzLegCases :=
      legendreSym.eq_one_or_neg_one
        (p := p)
        (a := (z.val : ℤ))
        (by simpa using hz0)

    have hjCases :
        (-1 : ℤ)^j = 1 ∨
        (-1 : ℤ)^j = -1 := by

      by_cases hh : Even j

      · left
        exact hh.neg_one_pow

      · right

        have hodd : Odd j := by
          rw [Nat.odd_iff]
          have hn : j % 2 ≠ 0 := by
            intro hz
            exact hh (Nat.even_iff.mpr hz)
          omega

        exact hodd.neg_one_pow

    have hne :
        (1 : ZMod p) ≠ -1 := by

      intro heq

      have htwo :
          (2 : ZMod p) = 0 := by

        linear_combination heq

      have hh :=
        congrArg ZMod.val htwo

      change
        ((2 : ℕ) : ZMod p).val =
          (0 : ZMod p).val
        at hh

      simp only [
        ZMod.val_natCast,
        ZMod.val_zero
      ] at hh

      have hpgt : 2 < p := by omega

      rw [Nat.mod_eq_of_lt hpgt] at hh

      omega

    rcases hzLegCases with hpos | hneg <;>
      rcases hjCases with hjpos | hjneg

    · rw [hpos, hjpos]

    · exfalso
      apply hne
      have hjnegZ :
          (-1 : ZMod p)^j = -1 := by
        have hh :=
          congrArg
            (fun x : ℤ => (x : ZMod p))
            hjneg
        simpa only [
          Int.cast_pow,
          Int.cast_neg,
          Int.cast_one
        ] using hh
      rw [hpos, hjnegZ] at hzEuler'
      simpa only [Int.cast_one]
        using hzEuler'

    · exfalso
      apply hne
      symm
      have hjposZ :
          (-1 : ZMod p)^j = 1 := by
        have hh :=
          congrArg
            (fun x : ℤ => (x : ZMod p))
            hjpos
        simpa only [
          Int.cast_pow,
          Int.cast_neg,
          Int.cast_one
        ] using hh
      rw [hneg, hjposZ] at hzEuler'
      simpa only [
        Int.cast_neg,
        Int.cast_one
      ] using hzEuler'

    · rw [hneg, hjneg]

  have hJqu :
      jacobiSym ((q : ℤ)*(u : ℤ)) p =
        jacobiSym (z.val : ℤ) p := by

    apply jacobiSym.mod_left'

    first
    | apply
        (ZMod.intCast_eq_intCast_iff'
          _ _ _).mp
      simpa using hqu
  have hLegProduct :
      legendreSym p (q : ℤ) *
        legendreSym p (u : ℤ) =
          legendreSym p (z.val : ℤ) := by

    simp only [legendre_jacobi]

    rw [← jacobiSym.mul_left]

    exact hJqu

  rw [hqLeg, huLeg, hzLeg] at hLegProduct

  have hsumodd : Odd (j+G) := by
    by_cases he : Even (j+G)

    · exfalso

      have hsign :
          (-1 : ℤ)^(j+G) = 1 :=
        he.neg_one_pow

      rw [pow_add] at hsign

      have hsq :
          ((-1 : ℤ)^G)^2 = 1 := by
        rw [← pow_mul]
        exact
          (show Even (G*2) from
            ⟨G, by omega⟩).neg_one_pow

      have hbad : (1 : ℤ) = -1 := by
        calc
          (1 : ℤ) =
              (-1 : ℤ)^j * (-1 : ℤ)^G :=
            hsign.symm
          _ = -1 * (-1 : ℤ)^G *
                (-1 : ℤ)^G := by
            rw [← hLegProduct]
          _ = -(((-1 : ℤ)^G)^2) := by
            ring
          _ = -1 := by
            rw [hsq]

      norm_num at hbad

    · rw [Nat.odd_iff]

      have hn : (j+G)%2 ≠ 0 := by
        intro hz
        exact he (Nat.even_iff.mpr hz)

      omega

  have hjG :
      (j : ZMod 2) + (G : ZMod 2) = 1 := by

    obtain ⟨l, hl⟩ := hsumodd

    calc

      _ = ((j+G : ℕ) : ZMod 2) := by
        push_cast
        ring

      _ = 1 := by

        rw [hl]

        push_cast

        have hz2 : (2 : ZMod 2) = 0 := by
          decide

        rw [hz2]

        ring

  have hw1 : (w : ZMod 2) = 1 :=
    hwpar.trans hjG

  have hwodd : Odd w := by

    rw [Int.odd_iff]

    first
    | exact
        (ZMod.intCast_eq_intCast_iff'
          w 1 2).mp
          (by simpa using hw1)
  exact ⟨B, hB, w, hw, hwodd⟩

end FinalProof.Citadel64FR2
