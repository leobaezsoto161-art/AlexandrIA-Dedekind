
import Dedekind.ConsolidationLemma21

open Finset

namespace FinalProof.Citadel64C

theorem symmetric_range_pairing
    (n : ℕ)
    (F : ℕ → ℚ)
    (hsym : ∀ i : ℕ,
      0 < i → i ≤ n →
      F (2*n+1-i) = F i) :
    (∑ i ∈ range (2*n+1), F i) =
      F 0 + 2*(∑ i ∈ range n, F (i+1)) := by

  have Hfirst :
      (∑ i ∈ range (n+1), F i) =
      F 0 + ∑ i ∈ range n, F (i+1) := by
    rw [Finset.sum_range_succ']
    ring

  have Hsecond :
      (∑ i ∈ range n, F (n+1+i)) =
      ∑ i ∈ range n, F (i+1) := by

    calc
      (∑ i ∈ range n, F (n+1+i)) =
        ∑ i ∈ range n, F (n-i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi

          have H :=
            hsym (n-i) (by omega) (by omega)

          have hindex :
              2*n+1-(n-i) = n+1+i := by
            omega

          rw [hindex] at H
          exact H

      _ = ∑ i ∈ range n, F (i+1) := by

        calc
          (∑ i ∈ range n, F (n-i)) =
            ∑ i ∈ range n,
              F ((n-1-i)+1) := by

                apply Finset.sum_congr rfl
                intro i hi
                have hi' :=
                  Finset.mem_range.mp hi

                congr 1
                omega

          _ = _ := by
            simpa using
              (Finset.sum_range_reflect
                (fun i : ℕ => F (i+1)) n)

  have hsplit :
      2*n+1 = n+1+n := by
    omega

  rw [hsplit, Finset.sum_range_add,
    Hfirst, Hsecond]

  ring

end FinalProof.Citadel64C
