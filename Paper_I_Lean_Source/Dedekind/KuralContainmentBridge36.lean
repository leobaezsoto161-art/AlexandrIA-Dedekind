import Dedekind.RademacherIntegrality35

set_option maxHeartbeats 3500000

namespace FinalProof

/-!
Test 36: the exact modular bridge for Kural containment.

The actual label used below is originalKuralLabel23, defined in Test 23
from finite Dedekind sums, not from the paper's weight or a fresh axiom.

The predicate kuralResidue36 says EXACTLY that this representative is
congruent modulo q²-1 to a multiple of `modulus`. Both witnesses are
integers; this is genuine modular subgroup membership, not equality of
the label to a multiple without allowing a multiple of q²-1.

Theorems for weights remain CONDITIONAL on kuralResidue36, which is the
external Kural containment input, not (yet) proved by the Lean project.
This module proves the transfer to the integer lift and to half-weights.
-/

def kuralResidue36 (q u t modulus : ℕ) : Prop :=
  ∃ k l : ℤ,
    originalKuralLabel23 q u t =
      (modulus : ℚ) * (k : ℚ) +
        (((q : ℚ)^2 - 1) * (l : ℚ))

/-- Genuine integrality of the original, finite-sum Kural representative,
    for a determinant-derived family matrix; no containment assumption. -/
theorem original_kural_label_integer_36
    (q D u t : ℕ)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t)
    (hdet : D*t = q*q*u*u+1) :
    ∃ v : ℤ, originalKuralLabel23 q u t = (v : ℚ) := by
  obtain ⟨z, hz⟩ := psi_matrix_integral_35 q D u t hq hu ht hdet
  have hbridge := original_lift_matrix_psi_24 q D u t hq hu ht hdet
  unfold originalKuralLift24 at hbridge
  rw [hz] at hbridge
  have hlabel :
      originalKuralLabel23 q u t = -(q : ℚ) * (z : ℚ) := by
    linarith [hbridge]
  refine ⟨-(q : ℤ) * z, ?_⟩
  rw [hlabel]
  push_cast
  ring

/-- When modulus divides q²-1, a predicted Kural subgroup residue
    forces the original integer lift to be divisible by modulus. -/
theorem kural_lift_of_residue_36
    (q D u t modulus : ℕ) (r : ℤ)
    (hQ : (q : ℚ)^2 - 1 = (modulus : ℚ) * (r : ℚ))
    (hclass : kuralResidue36 q u t modulus) :
    ∃ v : ℤ, originalKuralLift24 q D u t =
      (modulus : ℚ) * (v : ℚ) := by
  rcases hclass with ⟨k, l, hlabel⟩
  refine ⟨k + r*l - r*(q : ℤ)*(u : ℤ)*(D : ℤ), ?_⟩
  unfold originalKuralLift24
  rw [hlabel, hQ]
  push_cast
  ring

/-- Conversely, lift divisibility implies subgroup membership modulo
    q²-1; this direction needs no divisibility assumption on q²-1. -/
theorem kural_residue_of_lift_36
    (q D u t modulus : ℕ)
    (hLift : ∃ v : ℤ, originalKuralLift24 q D u t =
      (modulus : ℚ) * (v : ℚ)) :
    kuralResidue36 q u t modulus := by
  rcases hLift with ⟨v, hv⟩
  unfold kuralResidue36
  refine ⟨v, (q : ℤ) * (u : ℤ) * (D : ℤ), ?_⟩
  have hid : originalKuralLabel23 q u t =
      originalKuralLift24 q D u t +
        (((q : ℚ)^2 - 1) * (q : ℚ) * (u : ℚ) * (D : ℚ)) := by
    unfold originalKuralLift24
    ring
  rw [hid, hv]
  push_cast
  ring

/-- Equivalence of the original Kural residue condition and the
    corrected Test-24 lift condition whenever modulus divides q²-1. -/
theorem kural_residue_iff_lift_36
    (q D u t modulus : ℕ) (r : ℤ)
    (hQ : (q : ℚ)^2 - 1 = (modulus : ℚ) * (r : ℚ)) :
    kuralResidue36 q u t modulus ↔
      ∃ v : ℤ, originalKuralLift24 q D u t =
        (modulus : ℚ) * (v : ℚ) := by
  constructor
  · intro hc
    exact kural_lift_of_residue_36 q D u t modulus r hQ hc
  · intro hv
    exact kural_residue_of_lift_36 q D u t modulus hv

/-- Arithmetic normalization when q = 1 mod 12. -/
theorem level_div12_36 (q n : ℕ) (hq : q = 12*n+1) :
    ∃ r : ℤ, (q : ℚ)^2 - 1 = 12 * (r : ℚ) := by
  refine ⟨(12*n*n+2*n : ℕ), ?_⟩
  have hqQ : (q : ℚ) = 12*(n : ℚ)+1 := by
    exact_mod_cast hq
  rw [hqQ]
  push_cast
  ring

/-- Arithmetic normalization when q = 1 mod 24. In Paper I this
    includes q = m² for odd m coprime to six; that general implication
    is NOT asserted as a new Lean theorem here. -/
theorem level_div24_36 (q n : ℕ) (hq : q = 24*n+1) :
    ∃ r : ℤ, (q : ℚ)^2 - 1 = 24 * (r : ℚ) := by
  refine ⟨(24*n*n+2*n : ℕ), ?_⟩
  have hqQ : (q : ℚ) = 24*(n : ℚ)+1 := by
    exact_mod_cast hq
  rw [hqQ]
  push_cast
  ring

/-- Kural 12-subgroup membership implies the integral weight,
    via the unconditional Rademacher integrality theorem of Test 35. -/
theorem weight_from_kural12_residue_36
    (q D u t n : ℕ)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t)
    (hdet : D*t = q*q*u*u+1)
    (hq12 : q = 12*n+1)
    (hclass : kuralResidue36 q u t 12) :
    ∃ w : ℤ, paperWeight23 q u t = (w : ℚ) := by
  obtain ⟨r, hQr⟩ := level_div12_36 q n hq12
  obtain ⟨k, hk⟩ :=
    kural_lift_of_residue_36 q D u t 12 r hQr hclass
  exact square_weight_if_kural12_35
    q D u t n hq hu ht hdet hq12 ⟨k, hk⟩

/-- Kural 24-subgroup membership implies the square-case HALF-weight,
    no assumption of Psi-integrality and no assumption on lift-divisibility.
    The actual Kural containment statement remains a hypothesis. -/
theorem half_weight_from_kural24_residue_36
    (q D u t n : ℕ)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t)
    (hdet : D*t = q*q*u*u+1)
    (hq24 : q = 24*n+1)
    (hclass : kuralResidue36 q u t 24) :
    ∃ w : ℤ, paperWeight23 q u t = 2 * (w : ℚ) := by
  obtain ⟨r, hQr⟩ := level_div24_36 q n hq24
  obtain ⟨k, hk⟩ :=
    kural_lift_of_residue_36 q D u t 24 r hQr hclass
  exact square_half_weight_if_kural24_35
    q D u t n hq hu ht hdet hq24 ⟨k, hk⟩

#print axioms FinalProof.original_kural_label_integer_36
#print axioms FinalProof.kural_lift_of_residue_36
#print axioms FinalProof.kural_residue_of_lift_36
#print axioms FinalProof.kural_residue_iff_lift_36
#print axioms FinalProof.level_div12_36
#print axioms FinalProof.level_div24_36
#print axioms FinalProof.weight_from_kural12_residue_36
#print axioms FinalProof.half_weight_from_kural24_residue_36

#check FinalProof.kural_residue_iff_lift_36
#check FinalProof.half_weight_from_kural24_residue_36

end FinalProof
