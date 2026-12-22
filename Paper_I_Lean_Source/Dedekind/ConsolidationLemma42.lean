import Dedekind.ConsolidationFamily
import Dedekind.KuralLocalCongruences37_R1

namespace FinalProof.Consolidation

/-- Paper I V2, Lemma 4.2. The witness belongs to the actual family in SL₂(ℤ)
and its weight is represented by an integer in the asserted residue class. -/
theorem paperI_lemma_4_2 (m : ℕ) (hm : m ≡ 3 [MOD 8] ∨ m ≡ 5 [MOD 8])
    (hc : m.Coprime 6) :
    ∃ B : SL, B ∈ family (m^2) ∧
      ∃ w : ℤ, weight 1 B = (w : ℚ) ∧ w ≡ 2 [ZMOD 4] := by
  have m3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  change m%8 = 3 ∨ m%8 = 5 at hm
  have tab : ∀ i : Fin 48, (i.val%8=3 ∨ i.val%8=5) → i.val%3≠0 →
      i.val^2%48=25 := by decide
  have hres := tab ⟨m%48, Nat.mod_lt _ (by decide)⟩
    (by change (m%48)%8=3 ∨ (m%48)%8=5; omega)
    (by change (m%48)%3≠0; omega)
  change (m%48)^2 % 48 = 25 at hres
  have reduce : (m%48)^2 % 48 = m^2 % 48 := (Nat.mod_modEq m 48).pow 2
  let n := m^2/48
  have hq : m^2 = 48*n+25 := by dsimp [n]; omega
  have hq' : m^2 = 24*(2*n+1)+1 := by omega
  let D := seedD37 (2*n+1)
  have det : D*2 = m^2*m^2*1*1+1 := by
    simpa only [D, hq'] using seed_det_37 (2*n+1)
  have hd : 0 < D := by dsimp [D, seedD37]; omega
  let B := familyMatrix (m^2) D 1 2 det
  have hpos : 0 < m^2 := by omega
  obtain ⟨k,hk⟩ := seed_weight_two_mod_four_37 n
  refine ⟨B, familyMatrix_mem _ _ _ _ det hpos hd (by decide) (by decide),
    4*k+2, ?_, ?_⟩
  · have hb : weight 1 B = paperWeight23 (m^2) 1 2 := by
      simpa [B] using weight_familyMatrix 1 (m^2) D 1 2 det hpos (by decide) (by decide)
    rw [hb, hq, hk]
    push_cast
    ring
  · change (4*k+2)%4 = 2%4
    omega

end FinalProof.Consolidation
