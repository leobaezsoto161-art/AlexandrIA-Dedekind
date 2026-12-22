import Dedekind.UnconditionalScaledAdjoint

set_option maxHeartbeats 1500000

namespace FinalProof

/-!
TEST 23: ORIGINAL KURAL LABEL AND DETERMINANT-MATRIX BRIDGE

Paper I: equations (1.1), (1.3), (2.2), (2.4), (2.5).

Given M=[[D,u],[q*q*u,t]] with D*t=q*q*u*u+1:

1. t divides (q*u)^2+1 (an admissibility condition).
2. s(q*q*u,t) + s(u,t) = 0, for t>0.
3. The rational representative of Kural's label at a=q*u
   equals 12*q times the paper's explicit weight (2.4).

We DO NOT define the rational label in terms of the weight.
Both expressions are independent finite Dedekind sums.
This test does NOT assert integer-valuedness or full coverage.
-/

-- Direct transcription of the original Kural representative
-- Q*a/t - q*S(a*q,t) at a=q*u, with S=12*s.

def originalKuralLabel23 (q u t : ℕ) : ℚ :=
  (((q : ℚ)^2 - 1) * (q : ℚ) * (u : ℚ)) / (t : ℚ)
    - (q : ℚ) * 12 * dedekindNat (q*q*u) t

-- Independent transcription of Paper I, equation (2.4),
-- for d=1. This is NOT defined via Phi or Kural's label.

def paperWeight23 (q u t : ℕ) : ℚ :=
  (((q : ℚ)^2 - 1) * (u : ℚ) / (t : ℚ)) / 12
    + dedekindNat u t

-- The original divisor condition follows from the determinant.

theorem kural_divisibility_23
    (q D u t : ℕ)
    (hdet : D*t = q*q*u*u+1) :
    t ∣ (q*u)^2+1 := by
  refine ⟨D, ?_⟩
  calc
    (q*u)^2+1 = q*q*u*u+1 := by ring
    _ = D*t := hdet.symm
    _ = t*D := by ring

-- The key nontrivial Dedekind cancellation is imported from
-- the kernel-verified Test 11 matrix theorem, rather than
-- added as a new hypothesis.

theorem original_kural_dedekind_cancel_23
    (q D u t : ℕ)
    (ht : 0 < t)
    (hdet : D*t = q*q*u*u+1) :
    dedekindNat (q*q*u) t + dedekindNat u t = 0 := by

  have hdetNat :
      D*t = u*(q*q*u)+1 := by
    calc
      D*t = q*q*u*u+1 := hdet
      _ = u*(q*q*u)+1 := by ring

  have hcast :
      (D:ℤ)*(t:ℤ) = (u:ℤ)*((q*q*u:ℕ):ℤ)+1 := by
    exact_mod_cast hdetNat

  have hdetZ :
      (D:ℤ)*(t:ℤ) - (u:ℤ)*((q*q*u:ℕ):ℤ) = 1 := by
    omega

  have hcancel :=
    matrix_dedekind_cancellation
      (D:ℤ) (u:ℤ) ((q*q*u:ℕ):ℤ) t ht hdetZ

  simpa only [dedekindZ_nat_agrees] using hcancel

-- The two independent expressions coincide under the
-- original determinant relation, not by definition.

theorem original_kural_label_bridge_23
    (q D u t : ℕ)
    (ht : 0 < t)
    (hdet : D*t = q*q*u*u+1) :
    originalKuralLabel23 q u t
      = 12*(q:ℚ)*paperWeight23 q u t := by

  have hcancel :=
    original_kural_dedekind_cancel_23 q D u t ht hdet

  have hneg :
      dedekindNat (q*q*u) t = -dedekindNat u t := by
    linarith

  unfold originalKuralLabel23 paperWeight23
  rw [hneg]
  ring

-- An independent exact example, not a universal-coverage claim.

theorem original_kural_label_example_23 :
    originalKuralLabel23 25 1 2 = 7800 := by
  norm_num [originalKuralLabel23, dedekindNat, sawNat,
            Finset.sum_range_succ]

theorem original_paper_weight_example_23 :
    paperWeight23 25 1 2 = 26 := by
  norm_num [paperWeight23, dedekindNat, sawNat,
            Finset.sum_range_succ]

#print axioms FinalProof.kural_divisibility_23
#print axioms FinalProof.original_kural_dedekind_cancel_23
#print axioms FinalProof.original_kural_label_bridge_23
#print axioms FinalProof.original_kural_label_example_23
#print axioms FinalProof.original_paper_weight_example_23

#check FinalProof.original_kural_label_bridge_23

end FinalProof
