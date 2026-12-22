import Dedekind.PaperI_Containment60

namespace FinalProof.Citadel
open Consolidation Consolidation59 Consolidation60

/-- The image of 12ℤ in the actual residue ring in (1.5). -/
def Gamma12 (q : ℕ) : Set (ZMod (q*q-1)) :=
  {x | ∃ r : ℤ, ((12*r : ℤ) : ZMod (q*q-1)) = x}

/-- The predicted subgroup (1.5), with its square and nonsquare branches. -/
noncomputable def Gamma (q : ℕ) : Set (ZMod (q*q-1)) := by
  classical
  exact if ∃ m : ℕ, q = m^2 then Gamma24_59 q else Gamma12 q

/-- Reverse containment for every odd level, including every signed admissible label. -/
theorem odd_labels_subset (q : ℕ) (hq : 1 < q) (ho : Odd q) :
    Lambda59 q ⊆ Gamma12 q := by
  let d := q.gcd 3
  obtain ⟨s,hs⟩ : d ∣ q := Nat.gcd_dvd_left q 3
  have hd : (d : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right q (by decide : 0 < 3)).ne'
  have hfac : 12*(q:ℚ)/d = 12*(s:ℚ) := by
    have h : (q:ℚ) = d*s := by exact_mod_cast hs
    rw [h]; field_simp
  let Q := q*q-1
  have hqq : 1 ≤ q*q := by have := Nat.mul_le_mul hq.le hq.le; omega
  have hQ : (q:ℚ)^2-1=(Q:ℚ) := by
    dsimp [Q]; rw [Nat.cast_sub hqq]; push_cast; ring
  intro x hx
  obtain ⟨r,hr,a,t,ht,hdiv,hcop,k,hlabel⟩ := hx
  obtain ⟨D,u,hD,hu,det,j,hshift⟩ := label_normalize_60 q t a ht hdiv hcop
  let E := familyMatrix q D u t det
  have hE : E ∈ family q := familyMatrix_mem q D u t det (by omega) hD hu ht
  obtain ⟨_,⟨w,hw⟩,hL,_⟩ := paperI_lemma_2_1 q hq ho E hE
  change originalKuralLabel23 q u t = (12*(q:ℚ)/d)*weight d E at hL
  rw [hw,hfac] at hL
  rw [hlabel,hQ] at hshift
  have R : (r:ℚ) = 12*(s:ℚ)*w-(Q:ℚ)*((k:ℚ)+j) := by
    linear_combination hL-hshift
  have RZ : r = 12*(s:ℤ)*w-(Q:ℤ)*(k+j) := by exact_mod_cast R
  refine ⟨(s:ℤ)*w,?_⟩
  rw [←hr,RZ]
  change ((12*((s:ℤ)*w):ℤ):ZMod Q) =
    ((12*(s:ℤ)*w-(Q:ℤ)*(k+j):ℤ):ZMod Q)
  push_cast
  rw [ZMod.natCast_self]
  ring

end FinalProof.Citadel
