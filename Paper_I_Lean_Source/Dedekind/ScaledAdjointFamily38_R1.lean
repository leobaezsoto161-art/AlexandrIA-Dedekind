import Dedekind.KuralLocalCongruences37_R1

set_option maxHeartbeats 3500000

namespace FinalProof

/-!
Test 38-R1 — a NEW unconditional scaled-adjoint witness family.

For q=72n+25, let N=q²=9s+4 where s=576n²+400n+69.
Set a=2s+1, b=2, c=1, d=9 and

  G=[[a,2],[N,9]],  9a-2N=1.

The actual finite-sum Rademacher function satisfies
  Phi(G)=1-s
by the previously kernel-verified right lower-shear theorem,
starting from [[1,2],[4,9]]. For K_N(G)=[[a,2N],[1,9]],
  Phi(K_N(G))=a+9.
Therefore
  delta(G)=3s+9=12(144n²+100n+18).

The verified scaled-adjoint bridge and Test 24 then show that the
actual Dedekind-sum weight of C=G Gsigma equals
  W1(C)=144n²+100n+18=2+4(36n²+25n+4).

Finally, if m is odd, 3 does not divide m, and
m mod 9 equals 4 or 5, then m²=72n+25 for some n.

No eta-character assumption. No assumption of a negative phase.
No Kural containment assumption. This is a PARTIAL INFINITE FAMILY,
not the universal odd-square theorem.
-/

def seedQ38 (n : ℕ) : ℕ := 72*n+25
def seedS38 (n : ℕ) : ℕ := 576*n*n+400*n+69
def seedA38 (n : ℕ) : ℕ := 2*seedS38 n+1

/-- N=q² is 4 mod 9, with an explicit quotient. -/
theorem seed_square_identity_38 (n : ℕ) :
    seedQ38 n * seedQ38 n = 9 * seedS38 n + 4 := by
  dsimp [seedQ38, seedS38]
  ring

/-- The positive matrix G=[[a,2],[q²,9]] has determinant 1. -/
theorem seed_det_38 (n : ℕ) :
    seedA38 n * 9 =
      (seedQ38 n * seedQ38 n) * 2 * 1 + 1 := by
  dsimp [seedA38, seedS38, seedQ38]
  ring

/-- A genuinely evaluated finite Dedekind sum at a fixed denominator. -/
theorem seed_base_phi_38 : phiPositive 1 2 4 9 = 1 := by
  norm_num [phiPositive, dedekindNat, sawNat, Finset.sum_range_succ]

/-- Actual Phi under a right lower shear, not a formal symbolic Phi. -/
theorem seed_right_shear_phi_38 (s : ℕ) :
    phiPositive (2*s+1) 2 (9*s+4) 9 = 1 - (s : ℚ) := by
  have hs := phi_right_lower_shear_19 1 2 4 9 s
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [seed_base_phi_38] at hs
  convert hs using 1
  ring

/-- Lower-left entry one makes the Dedekind sum identically zero. -/
theorem seed_phi_K_38 (a s : ℕ) :
    phiPositive a ((9*s+4)*2) 1 9 = (a : ℚ) + 9 := by
  norm_num [phiPositive, dedekindNat, sawNat, Finset.sum_range_succ]

/-- The explicit exact scaled-adjoint phase. -/
theorem seed_delta_38 (n : ℕ) :
    delta15 (seedQ38 n) (seedA38 n) 2 1 9 =
      12 * (144*(n:ℚ)^2 + 100*(n:ℚ) + 18) := by
  have hs := seed_square_identity_38 n
  have hg :
      phiG15 (seedQ38 n) (seedA38 n) 2 1 9
        = 1 - (seedS38 n : ℚ) := by
    unfold phiG15
    simp only [mul_one, hs]
    simpa [seedA38] using seed_right_shear_phi_38 (seedS38 n)
  have hk :
      phiKG15 (seedQ38 n) (seedA38 n) 2 1 9
        = (seedA38 n : ℚ) + 9 := by
    unfold phiKG15
    rw [hs]
    exact seed_phi_K_38 (seedA38 n) (seedS38 n)
  unfold delta15
  rw [hk, hg]
  dsimp [seedA38, seedS38]
  push_cast
  ring

/-- The weight of GGsigma from the already verified scaled-adjoint bridge. -/
theorem seed_w1_formula_38 (n : ℕ) :
    w1ViaRademacher22 (seedQ38 n) (seedA38 n) 2 1 9 =
      144*(n:ℚ)^2 + 100*(n:ℚ) + 18 := by
  have hq : 0 < seedQ38 n := by
    dsimp [seedQ38]
    omega
  have hbridge := scaled_adjoint_weight_bridge_22
    (seedQ38 n) (seedA38 n) 2 1 9
    hq (by norm_num) (by norm_num) (by norm_num) (seed_det_38 n)
  calc
    w1ViaRademacher22 (seedQ38 n) (seedA38 n) 2 1 9
        = delta15 (seedQ38 n) (seedA38 n) 2 1 9 / 12 := hbridge
    _ = 144*(n:ℚ)^2 + 100*(n:ℚ) + 18 := by
        rw [seed_delta_38]
        ring

/-- A genuine class-2-mod-4 weight, independent of any eta character. -/
theorem seed_w1_two_mod_four_38 (n : ℕ) :
    ∃ k : ℤ,
      w1ViaRademacher22 (seedQ38 n) (seedA38 n) 2 1 9
        = 2 + 4*(k : ℚ) := by
  refine ⟨((36*n*n+25*n+4 : ℕ) : ℤ), ?_⟩
  rw [seed_w1_formula_38]
  push_cast
  ring

/-- The product C=GGsigma has the exact family determinant. -/
theorem seed_product_det_38 (n : ℕ) :
    productA16 (seedQ38 n) (seedA38 n) 2 *
      productD16 (seedQ38 n) 1 9 =
      (seedQ38 n * seedQ38 n) *
        (productU16 (seedA38 n) 2 1 9)^2 + 1 := by
  exact scaled_product_determinant_16
    (seedQ38 n) (seedA38 n) 2 1 9 (seed_det_38 n)

/-- Identify the Rademacher product weight with the INDEPENDENT
    Paper I finite-Dedekind-sum weight, not by redefining that weight. -/
theorem seed_product_paper_bridge_38 (n : ℕ) :
    paperWeight23 (seedQ38 n)
      (productU16 (seedA38 n) 2 1 9)
      (productD16 (seedQ38 n) 1 9) =
    w1ViaRademacher22 (seedQ38 n) (seedA38 n) 2 1 9 := by
  let q := seedQ38 n
  let a := seedA38 n
  let D := productA16 q a 2
  let u := productU16 a 2 1 9
  let t := productD16 q 1 9
  have hq : 0 < q := by
    dsimp [q, seedQ38]
    omega
  have hu : 0 < u := by
    dsimp [u, productU16]
    omega
  have ht : 0 < t := by
    dsimp [t, productD16]
    omega
  have hdet : D*t = q*q*u*u+1 := by
    simpa [q, a, D, u, t, pow_two, mul_assoc]
      using seed_product_det_38 n
  have hweight :=
    matrix_weight_paper_weight_24 q D u t hq hu ht hdet
  change paperWeight23 q u t = w1ViaRademacher22 q a 2 1 9
  calc
    paperWeight23 q u t = -psiMatrix24 q D u t / 12 := hweight
    _ = w1ViaRademacher22 q a 2 1 9 := by rfl

/-- Unconditional witness expressed in the original paper's weight. -/
theorem seed_actual_witness_38 (n : ℕ) :
    ∃ k : ℤ,
      paperWeight23 (seedQ38 n)
        (productU16 (seedA38 n) 2 1 9)
        (productD16 (seedQ38 n) 1 9)
      = 2 + 4*(k : ℚ) := by
  obtain ⟨k, hk⟩ := seed_w1_two_mod_four_38 n
  refine ⟨k, ?_⟩
  rw [seed_product_paper_bridge_38]
  exact hk

/-- An exact CRT reduction from the two moduli 24 and 9. -/
theorem square_index_crt_38 (q : ℕ)
    (h24 : q % 24 = 1) (h9 : q % 9 = 7) :
    ∃ n : ℕ, q = seedQ38 n := by
  -- Write both congruences as explicit quotient identities.
  -- This exposes the linear CRT relation to omega.
  have hq24 : q = 24 * (q / 24) + 1 := by omega
  have hq9 : q = 9 * (q / 9) + 7 := by omega
  have hk : q / 24 = 3 * ((q / 24) / 3) + 1 := by omega
  refine ⟨(q / 24) / 3, ?_⟩
  dsimp [seedQ38]
  omega

/-- If m is an admissible odd root and m=4 or 5 mod 9,
    then m² lies in the explicit scaled-adjoint family. -/
theorem square_index_from_m_38 (m : ℕ)
    (hodd : m % 2 = 1)
    (hthree : m % 3 ≠ 0)
    (h9 : m % 9 = 4 ∨ m % 9 = 5) :
    ∃ n : ℕ, m*m = seedQ38 n := by
  obtain ⟨v, hv⟩ := square_level_mod_37 m hodd hthree
  have h24 : (m*m) % 24 = 1 := by omega
  have hmod : (m*m) % 9 = (m%9 * (m%9)) % 9 := by
    simp [Nat.mul_mod]
  have h9q : (m*m) % 9 = 7 := by
    rw [hmod]
    rcases h9 with h | h
    · rw [h]
    · rw [h]
  exact square_index_crt_38 (m*m) h24 h9q

/-- Fully explicit infinite-square-class family, with actual
    determinant and actual finite-sum weight. No phase premise. -/
theorem m_class_family_witness_38 (m : ℕ)
    (hodd : m % 2 = 1)
    (hthree : m % 3 ≠ 0)
    (h9 : m % 9 = 4 ∨ m % 9 = 5) :
    ∃ n : ℕ,
      m*m = seedQ38 n ∧
      (productA16 (seedQ38 n) (seedA38 n) 2 *
        productD16 (seedQ38 n) 1 9 =
        ((m*m)*(m*m)) *
          (productU16 (seedA38 n) 2 1 9)^2 + 1) ∧
      (∃ k : ℤ,
        paperWeight23 (m*m)
          (productU16 (seedA38 n) 2 1 9)
          (productD16 (seedQ38 n) 1 9)
        = 2 + 4*(k : ℚ)) := by
  obtain ⟨n, hn⟩ := square_index_from_m_38 m hodd hthree h9
  refine ⟨n, hn, ?_, ?_⟩
  · rw [hn]
    exact seed_product_det_38 n
  · rw [hn]
    exact seed_actual_witness_38 n

#print axioms FinalProof.seed_square_identity_38
#print axioms FinalProof.seed_det_38
#print axioms FinalProof.seed_base_phi_38
#print axioms FinalProof.seed_right_shear_phi_38
#print axioms FinalProof.seed_phi_K_38
#print axioms FinalProof.seed_delta_38
#print axioms FinalProof.seed_w1_formula_38
#print axioms FinalProof.seed_w1_two_mod_four_38
#print axioms FinalProof.seed_product_det_38
#print axioms FinalProof.seed_product_paper_bridge_38
#print axioms FinalProof.seed_actual_witness_38
#print axioms FinalProof.square_index_crt_38
#print axioms FinalProof.square_index_from_m_38
#print axioms FinalProof.m_class_family_witness_38

#check FinalProof.seed_actual_witness_38
#check FinalProof.m_class_family_witness_38

end FinalProof
