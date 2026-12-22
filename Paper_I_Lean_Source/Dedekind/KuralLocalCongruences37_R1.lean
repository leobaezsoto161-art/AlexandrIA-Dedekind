import Dedekind.KuralContainmentBridge36

set_option maxHeartbeats 3500000

namespace FinalProof

/-!
Test 37-R1 — two independent parts.

A. General containment reduction.

The ORIGINAL finite-sum Kural label being in 3Z and 8Z
implies that it belongs to 24Z, and hence the 24-subgroup
modulo q²-1.

This does NOT establish the general mod-3 and mod-8
congruences. They remain explicit hypotheses.

B. Unconditional square-family seed.

For q=24n+1, construct

    M = [[D, 1], [q², 2]]
    D = 288n²+24n+1.

Verify determinant one and calculate its weight from
the actual finite Dedekind sum:

    W1(M) = (q²-1)/24.

Prove W1 even for q=24n+1 and W1=2 mod 4 for
q=48n+25.

For every odd m not divisible by three, q=m²
belongs to the first family.

R1 only corrects eight redundant tactic applications.
No mathematical statement has been weakened.
-/

def kuralLocal3_37 (q u t : ℕ) : Prop :=
  ∃ k : ℤ,
    originalKuralLabel23 q u t = 3 * (k : ℚ)

def kuralLocal8_37 (q u t : ℕ) : Prop :=
  ∃ k : ℤ,
    originalKuralLabel23 q u t = 8 * (k : ℚ)


/-- Combining exact divisibility by 3 and 8. -/
theorem combine_3_8_37
    (z a b : ℤ)
    (h3 : z = 3*a)
    (h8 : z = 8*b) :
    ∃ k : ℤ, z = 24*k := by

  refine ⟨3*b-a, ?_⟩
  omega


/-- Two local Kural congruences imply 24-subgroup membership. -/
theorem kural24_of_local_37
    (q u t : ℕ)
    (h3 : kuralLocal3_37 q u t)
    (h8 : kuralLocal8_37 q u t) :
    kuralResidue36 q u t 24 := by

  obtain ⟨a, ha⟩ := h3
  obtain ⟨b, hb⟩ := h8

  have hab : 3*a = 8*b := by
    exact_mod_cast (ha.symm.trans hb)

  obtain ⟨k, hk⟩ :=
    combine_3_8_37 (3*a) a b rfl hab

  unfold kuralResidue36

  refine ⟨k, 0, ?_⟩

  rw [ha]

  have hkq :
      (3 : ℚ)*(a : ℚ) = 24*(k : ℚ) := by
    exact_mod_cast hk

  simpa using hkq


/-- Half-weight integrality from the two local hypotheses. -/
theorem half_weight_of_local_37
    (q D u t n : ℕ)
    (hq : 0 < q)
    (hu : 0 < u)
    (ht : 0 < t)
    (hdet : D*t = q*q*u*u+1)
    (hq24 : q = 24*n+1)
    (h3 : kuralLocal3_37 q u t)
    (h8 : kuralLocal8_37 q u t) :
    ∃ w : ℤ,
      paperWeight23 q u t = 2*(w : ℚ) := by

  exact half_weight_from_kural24_residue_36
    q D u t n hq hu ht hdet hq24
    (kural24_of_local_37 q u t h3 h8)


/-- An odd m prime to three satisfies m²=1 mod 24. -/
theorem square_level_mod_37
    (m : ℕ)
    (hodd : m % 2 = 1)
    (hthree : m % 3 ≠ 0) :
    ∃ n : ℕ, m*m = 24*n+1 := by

  have hr :
      m % 24 = 1 ∨
      m % 24 = 5 ∨
      m % 24 = 7 ∨
      m % 24 = 11 ∨
      m % 24 = 13 ∨
      m % 24 = 17 ∨
      m % 24 = 19 ∨
      m % 24 = 23 := by
    omega

  have hv : ∃ v : ℕ,
      (m % 24)*(m % 24) = 24*v+1 := by

    rcases hr with h | h | h | h | h | h | h | h

    -- R1 correction:
    -- 'rw [h]' alone closes each of these eight goals.
    -- Do not append '; norm_num'.

    · exact ⟨0, by rw [h]⟩
    · exact ⟨1, by rw [h]⟩
    · exact ⟨2, by rw [h]⟩
    · exact ⟨5, by rw [h]⟩
    · exact ⟨7, by rw [h]⟩
    · exact ⟨12, by rw [h]⟩
    · exact ⟨15, by rw [h]⟩
    · exact ⟨22, by rw [h]⟩

  obtain ⟨v, hv⟩ := hv

  let k : ℕ := m / 24

  have hm : m = 24*k + m % 24 := by
    dsimp [k]
    omega

  refine ⟨24*k*k + 2*k*(m % 24) + v, ?_⟩

  calc
    m*m =
        (24*k+m%24)*(24*k+m%24) := by
          rw [← hm]

    _ =
        24*(24*k*k + 2*k*(m%24)) +
        (m%24)*(m%24) := by
          ring

    _ =
        24*(24*k*k + 2*k*(m%24) + v)+1 := by
          rw [hv]
          ring


/-- The positive-family determinant seed. -/
def seedD37 (n : ℕ) : ℕ :=
  288*n*n + 24*n + 1


/-- Exact determinant-one identity. -/
theorem seed_det_37 (n : ℕ) :
    seedD37 n * 2 =
      (24*n+1)*(24*n+1)*1*1+1 := by

  dsimp [seedD37]
  ring


/-- Direct evaluation of the actual finite Dedekind sum. -/
theorem seed_dedekind_zero_37 :
    dedekindNat 1 2 = 0 := by

  norm_num [
    dedekindNat,
    sawNat,
    Finset.sum_range_succ
  ]


/-- Actual weight formula, using the finite Dedekind sum. -/
theorem seed_weight_formula_37
    (q : ℕ) :
    paperWeight23 q 1 2 =
      ((q : ℚ)^2-1)/24 := by

  unfold paperWeight23
  rw [seed_dedekind_zero_37]
  push_cast
  ring


/-- For q=24n+1, the explicit seed weight is even. -/
theorem seed_weight_even_37
    (n : ℕ) :
    ∃ w : ℤ,
      paperWeight23 (24*n+1) 1 2 =
        2*(w : ℚ) := by

  refine ⟨((12*n*n+n : ℕ) : ℤ), ?_⟩

  rw [seed_weight_formula_37]
  push_cast
  ring


/-- For q=48n+25, the seed weight is 2 modulo 4. -/
theorem seed_weight_two_mod_four_37
    (n : ℕ) :
    ∃ w : ℤ,
      paperWeight23 (48*n+25) 1 2 =
        4*(w : ℚ)+2 := by

  refine ⟨((24*n*n+25*n+6 : ℕ) : ℤ), ?_⟩

  rw [seed_weight_formula_37]
  push_cast
  ring


/-- Original Kural 24-subgroup membership for the explicit seed. -/
theorem seed_kural24_residue_37
    (n : ℕ) :
    kuralResidue36 (24*n+1) 1 2 24 := by

  obtain ⟨w, hw⟩ :=
    seed_weight_even_37 n

  have hbridge :=
    original_kural_label_bridge_23
      (24*n+1)
      (seedD37 n)
      1 2
      (by norm_num)
      (seed_det_37 n)

  unfold kuralResidue36

  refine
    ⟨(((24*n+1 : ℕ) : ℤ)*w), 0, ?_⟩

  rw [hbridge, hw]
  push_cast
  ring


/-- Every admissible odd m has an even-weight square seed. -/
theorem odd_square_seed_even_37
    (m : ℕ)
    (hodd : m % 2 = 1)
    (hthree : m % 3 ≠ 0) :
    ∃ w : ℤ,
      paperWeight23 (m*m) 1 2 =
        2*(w : ℚ) := by

  obtain ⟨n, hn⟩ :=
    square_level_mod_37 m hodd hthree

  rw [hn]
  exact seed_weight_even_37 n


/-- An actual original Kural label in the square subgroup
    for each admissible odd m; not universal containment. -/
theorem odd_square_seed_residue_37
    (m : ℕ)
    (hodd : m % 2 = 1)
    (hthree : m % 3 ≠ 0) :
    kuralResidue36 (m*m) 1 2 24 := by

  obtain ⟨n, hn⟩ :=
    square_level_mod_37 m hodd hthree

  rw [hn]
  exact seed_kural24_residue_37 n


#print axioms FinalProof.combine_3_8_37
#print axioms FinalProof.kural24_of_local_37
#print axioms FinalProof.half_weight_of_local_37
#print axioms FinalProof.square_level_mod_37
#print axioms FinalProof.seed_det_37
#print axioms FinalProof.seed_dedekind_zero_37
#print axioms FinalProof.seed_weight_formula_37
#print axioms FinalProof.seed_weight_even_37
#print axioms FinalProof.seed_weight_two_mod_four_37
#print axioms FinalProof.seed_kural24_residue_37
#print axioms FinalProof.odd_square_seed_even_37
#print axioms FinalProof.odd_square_seed_residue_37

#check FinalProof.half_weight_of_local_37
#check FinalProof.seed_weight_two_mod_four_37
#check FinalProof.odd_square_seed_residue_37

end FinalProof
