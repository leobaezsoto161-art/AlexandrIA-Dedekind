
import Dedekind.PaperI_Seed59
import Dedekind.PaperI_Gluing59
import Dedekind.PaperI_Consolidation58Bridge

set_option maxHeartbeats 4000000
namespace FinalProof.Consolidation59
open FinalProof.Consolidation
open FinalProof.Lemma53CuspR6

/-- Factorization by powers of two, proved by division by two. -/
theorem odd_factor_59 (n : ℕ) (hn : 0 < n) :
    ∃ r h : ℕ, Odd h ∧ n=2^r*h := by
  revert hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hodd : n%2=1
    · exact ⟨0,n,⟨n/2,by omega⟩,by simp⟩
    · obtain ⟨r,h,hh,hfac⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨r+1,h,hh,?_⟩
      calc
        n=2*(n/2) := by omega
        _=2^(r+1)*h := by rw [hfac,pow_succ]; ring

/-- The full constructive direction of Lemma 4.1, with no external
containment hypothesis. -/
theorem paperI_lemma_4_1_forward_59 (m : ℕ) (hm : 1 < m) (hc : m.Coprime 6)
    (hB : ∃ B : SL, B∈family (m^2) ∧ ∃ w : ℤ, weight 1 B=(w:ℚ) ∧ w ≡ 2 [ZMOD 4]) :
    Gamma24_59 (m^2) ⊆ Lambda59 (m^2) := by
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have hodd : m%2=1 := by omega
  have hthree : m%3 ≠ 0 := by omega
  have hm5 : 5 ≤ m := by omega
  let q := m^2
  have hm2 : 5*5 ≤ m*m := Nat.mul_le_mul hm5 hm5
  have hq : 1 < q := by dsimp [q]; nlinarith only [hm2]
  have ho : Odd q := by
    obtain ⟨j,hj⟩ : Odd m := ⟨m/2,by omega⟩
    refine ⟨2*j*j+2*j,?_⟩
    dsimp [q]
    rw [hj]; ring
  have hd : q.gcd 3=1 := (hc.coprime_dvd_right (by decide : 3 ∣ 6)).pow_left 2
  let n := (m^4-1)/48
  have hn : m^4=48*n+1 := eta_exponent_integer_33 m hodd hthree
  have hp : 5^4 ≤ m^4 := by
    first
    | exact Nat.pow_le_pow_left hm5 4
  have hnpos : 0 < n := by norm_num at hp; omega
  obtain ⟨r,h,hh,hfac⟩ := odd_factor_59 n hnpos
  let e := r+1
  let v := e+3
  let k := 3*h
  have hQ : q*q=24*(2^e*h)+1 := by
    calc
      q*q=m^4 := by dsimp [q]; ring
      _=48*n+1 := hn
      _=24*(2^e*h)+1 := by rw [hfac]; dsimp [e]; rw [pow_succ]; ring
  have hpow : 2^v=8*2^e := by
    change 2^(e+3)=8*2^e
    rw [pow_add]; norm_num ; ring
  have hQseed : q*q=2^v*k+1 := by rw [hQ,hpow]; dsimp [k]; ring
  have hk : Odd k := by
    obtain ⟨j,hj⟩ := hh
    refine ⟨3*j+1,?_⟩
    dsimp [k]; rw [hj]; ring
  obtain ⟨det,hA,ha⟩ := paperI_lemma_3_1_59 q v k hq ho (by dsimp [v]; omega) hk hQseed
  rw [hd,show v-3=e by dsimp [v]; omega] at ha
  simp only [Nat.cast_one,one_mul] at ha
  obtain ⟨B,hB,w,hw,hmod⟩ := hB
  change w%4=2%4 at hmod
  let b := w/4
  have hbZ : w=4*b+2 := by dsimp [b]; omega
  have hb : weight 1 B=4*(b:ℚ)+2 := by rw [hw,hbZ]; push_cast; ring
  exact square_gluing_forward_59 q e h hq ho hd (by dsimp [e]; omega) hh hQ _ B hA hB ha b hb

/-- Lemma 4.1 with the external containment input of Theorem 1.3
made explicit. This is not an unconditional manuscript certificate. -/
theorem paperI_lemma_4_1_given_containment_59 (m : ℕ) (hm : 1 < m) (hc : m.Coprime 6)
    (hcontain : Lambda59 (m^2) ⊆ Gamma24_59 (m^2))
    (hB : ∃ B : SL, B∈family (m^2) ∧ ∃ w : ℤ, weight 1 B=(w:ℚ) ∧ w ≡ 2 [ZMOD 4]) :
    Lambda59 (m^2) = Gamma24_59 (m^2) :=
  Set.Subset.antisymm hcontain (paperI_lemma_4_1_forward_59 m hm hc hB)

/-- Integration with Test 58-R3. Both genuinely outstanding inputs
remain explicit, so Theorem 5.13 is not counted as closed. -/
theorem character_to_coverage_59 (m : ℕ) (hm : 1 < m) (hc : m.Coprime 6)
    (hcontain : Lambda59 (m^2) ⊆ Gamma24_59 (m^2))
    (hnt : actualFixedChi55R6 m hm hc ≠ 1) :
    Lambda59 (m^2) = Gamma24_59 (m^2) :=
  paperI_lemma_4_1_given_containment_59 m hm hc hcontain
    (FinalProof.Consolidation58.conditional_square_witness_58 m hm hc hnt)

end FinalProof.Consolidation59
