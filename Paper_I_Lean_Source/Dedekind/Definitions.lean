
import Mathlib

namespace FinalProof

/-!
Dedekind.Definitions

Canonical definitions for the formal laboratory.

The signed and natural sawtooth functions
are kept distinct until their equality
has been formally established.

The definitions below reproduce the successful
Test 08D formulation.
-/

def sawZ (z : ℤ) (k : ℕ) : ℚ :=
  let remainder : ℤ := z % (k : ℤ)
  let numerator : ℚ := (remainder : ℚ)
  let denominator : ℚ := (k : ℚ)
  let half : ℚ := (1 : ℚ) / (2 : ℚ)
  if remainder = 0 then
    0
  else
    numerator / denominator - half

def sawNat (r k : ℕ) : ℚ :=
  let remainder : ℕ := r % k
  let numerator : ℚ := (remainder : ℚ)
  let denominator : ℚ := (k : ℚ)
  let half : ℚ := (1 : ℚ) / (2 : ℚ)
  if remainder = 0 then
    0
  else
    numerator / denominator - half

def dedekindZ (h : ℤ) (k : ℕ) : ℚ :=
  (Finset.range k).sum
    (fun r =>
      sawZ (r : ℤ) k *
      sawZ (h * (r : ℤ)) k)

def dedekindNat (h k : ℕ) : ℚ :=
  (Finset.range k).sum
    (fun r =>
      sawNat r k * sawNat (h * r) k)

end FinalProof
