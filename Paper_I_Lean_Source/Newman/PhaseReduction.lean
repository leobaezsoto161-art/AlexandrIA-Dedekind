
import Mathlib.Tactic

-- Test 92-R2: recorded compatibility diagnostics; kernel checks unchanged.
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators

namespace FinalProof.Newman76A

def oddPhase (a b c d : ℤ) : ℤ :=
  (a + d) * c - b * d * (c^2 - 1) - 3*c

def uniformPhase (a b c d : ℤ) : ℤ :=
  (a+d)*c - b*d*(c^2-1) + 3*d - 3 - 3*c*d

theorem phase_difference (a b c d : ℤ) :
    uniformPhase a b c d - oddPhase a b c d =
      -3*(c-1)*(d-1) := by
  unfold uniformPhase oddPhase
  ring

theorem universal_phase_identity
    {ι : Type*} (s : Finset ι)
    (delta complementaryDivisor r : ι → ℤ)
    (N v a b d : ℤ)
    (hdiv : ∀ i ∈ s,
      delta i * complementaryDivisor i = N) :
    (∑ i ∈ s,
      r i * uniformPhase a
        (b * delta i)
        (v * complementaryDivisor i) d) =
    (a - 2*d)*v *
      (∑ i ∈ s, complementaryDivisor i * r i)
      - b*d *
        (N*v^2 *
          (∑ i ∈ s, complementaryDivisor i * r i)
          - (∑ i ∈ s, delta i * r i))
      + 3*(d-1)*(∑ i ∈ s, r i) := by
  simp only [mul_sub, mul_add, Finset.mul_sum,
    ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold uniformPhase
  have h := hdiv i hi
  calc
    _ = (a - 2*d)*v*(complementaryDivisor i*r i)
        - b*d *
          ((delta i * complementaryDivisor i)
            *v^2*(complementaryDivisor i*r i)
            - delta i*r i)
        + 3*(d-1)*r i := by ring
    _ = _ := by rw [h]; ring

theorem universal_phase_mod24
    {ι : Type*} (s : Finset ι)
    (delta complementaryDivisor r : ι → ℤ)
    (N v a b d k : ℤ)
    (hdiv : ∀ i ∈ s,
      delta i * complementaryDivisor i = N)
    (hA : 24 ∣ ∑ i ∈ s, delta i * r i)
    (hB : 24 ∣ ∑ i ∈ s,
      complementaryDivisor i * r i)
    (hR : (∑ i ∈ s, r i) = 2*k) :
    24 ∣
      ((∑ i ∈ s,
        r i * uniformPhase a
          (b * delta i)
          (v * complementaryDivisor i) d)
      - 6*k*(d-1)) := by
  rw [universal_phase_identity
    s delta complementaryDivisor r N v a b d hdiv]
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  rw [hA, hB, hR]
  refine ⟨(a-2*d)*v*B -
    b*d*(N*v^2*B-A), ?_⟩
  ring

end FinalProof.Newman76A
