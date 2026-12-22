
import Dedekind.ConsolidationTheorem12
import Dedekind.ConsolidationFamily
import Dedekind.KuralLocalCongruences37_R1

set_option maxHeartbeats 4000000
namespace FinalProof.Consolidation59
open FinalProof.Consolidation

/-- Paper I V2, Lemma 3.1. The odd factor k and the exponent v
characterize the exact power of two in q²-1. -/
theorem paperI_lemma_3_1_59 (q v k : ℕ) (hq : 1 < q) (_ho : Odd q)
    (hv : 3 ≤ v) (hk : Odd k) (hQ : q*q = 2^v*k+1) :
    let T : ℕ := 2^v
    let u := k+T
    let t := (k*u+1)/2
    let D := 2*(q*q+T*T)
    ∃ det : D*t = q*q*u*u+1,
      familyMatrix q D u t det ∈ family q ∧
      weight (q.gcd 3) (familyMatrix q D u t det) =
        ((q.gcd 3 : ℕ) : ℚ) * ((2^(v-3) : ℕ) : ℚ) := by
  let T : ℕ := 2^v
  let u := k+T
  let t := (k*u+1)/2
  let D := 2*(q*q+T*T)
  change ∃ det : D*t = q*q*u*u+1,
      familyMatrix q D u t det ∈ family q ∧
      weight (q.gcd 3) (familyMatrix q D u t det) = _
  have hT : T = 8*2^(v-3) := by
    change 2^v = 8*2^(v-3)
    calc
      2^v = 2^(v-3+3) := congrArg (fun j : ℕ => 2^j) (by omega)
      _ = 8*2^(v-3) := by rw [pow_add]; norm_num; ring
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hkmod : k%2=1 := by obtain ⟨j,hj⟩ := hk; omega
  have hkpos : 0 < k := by omega
  have hTmod : T%2=0 := by rw [hT]; omega
  have humod : u%2=1 := by
    dsimp [u]
    rw [Nat.add_mod, hkmod, hTmod]
  have hupos : 0 < u := by dsimp [u]; omega
  have hpmod : (k*u)%2=1 := by rw [Nat.mul_mod, hkmod, humod]
  have htu : 2*t=k*u+1 := by dsimp [t]; omega
  have htpos : 0 < t := by have := Nat.mul_pos hkpos hupos; omega
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hQT : q*q=T*k+1 := hQ
  have det : D*t=q*q*u*u+1 := by
    dsimp [D]
    calc
      2*(q*q+T*T)*t = (q*q+T*T)*(2*t) := by ring
      _ = (q*q+T*T)*(k*u+1) := by rw [htu]
      _ = q*q*u*u+1 := by rw [hQT]; dsimp [u]; ring
  have hqpos : 0 < q := by omega
  have hcoput := (coprimalities_24 q D u t det).1.symm
  have hcop2 : Nat.Coprime 2 u := by
    apply coprime_of_det_24 t 2 u k
    calc
      t*2=2*t := by ring
      _=k*u+1 := htu
      _=u*k+1 := by ring
  have hmod : (t*2)%u=1%u := by
    rw [mul_comm t 2, htu]
    simp [Nat.add_mod]
  have hinv := dedekindNat_inversion t 2 u hupos hmod
  have huZ : (u:ℤ) ≡ 1 [ZMOD 2] := by
    change (u:ℤ)%2=1%2
    exact_mod_cast (show u%2=1%2 by simpa using humod)
  have hsU2 : dedekindNat u 2=0 := by
    rw [← dedekindZ_nat_agrees, paperI_theorem_1_2.2.1 2 (by decide) (u:ℤ) 1 huZ]
    have h := dedekindZ_nat_agrees 1 2
    simpa only [Nat.cast_one, seed_dedekind_zero_37] using h
  have R1 := scaledReciprocity_universal u t hcoput hupos htpos
  have R2 := scaledReciprocity_universal 2 u hcop2 (by decide) hupos
  unfold scaledReciprocity at R1 R2
  rw [hinv] at R1
  rw [hsU2, mul_zero, add_zero] at R2
  have hu0 : (u:ℚ) ≠ 0 := by exact_mod_cast hupos.ne'
  have ht0 : (t:ℚ) ≠ 0 := by exact_mod_cast htpos.ne'
  have E1 : 24*(u:ℚ)*t*dedekindNat u t+24*(u:ℚ)*t*dedekindNat 2 u =
      2*(u:ℚ)^2+2*(t:ℚ)^2+2-6*(u:ℚ)*t := by
    calc
      _ = (2*(u:ℚ)*t)*(12*dedekindNat u t+12*dedekindNat 2 u) := by ring
      _ = _ := by rw [R1]; field_simp [hu0,ht0]; ring
  have E2 : 24*(u:ℚ)*dedekindNat 2 u=(u:ℚ)^2-6*(u:ℚ)+5 := by
    calc
      _ = (2*(u:ℚ))*(12*dedekindNat 2 u) := by ring
      _ = _ := by rw [R2]; field_simp [hu0]; ring
  have huR : (u:ℚ)=(k:ℚ)+T := by dsimp [u]; push_cast; rfl
  have htR : 2*(t:ℚ)=(k:ℚ)*u+1 := by exact_mod_cast htu
  have htR' : (t:ℚ)=((k:ℚ)*u+1)/2 := by linarith
  have poly : 2*(u:ℚ)^2+2*(t:ℚ)^2+2-(t:ℚ)*(u:ℚ)^2-5*(t:ℚ) =
      -(u:ℚ)*T*((t:ℚ)-2) := by rw [htR',huR]; ring
  have hzero : (u:ℚ)*(24*(t:ℚ)*dedekindNat u t+(T:ℚ)*((t:ℚ)-2))=0 := by
    linear_combination E1-(t:ℚ)*E2+poly
  have hs : 24*(t:ℚ)*dedekindNat u t+(T:ℚ)*((t:ℚ)-2)=0 :=
    (mul_eq_zero.mp hzero).resolve_left hu0
  have hs' : dedekindNat u t=-(T:ℚ)*((t:ℚ)-2)/(24*(t:ℚ)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) ht0)).2
    linear_combination hs
  have hQR : (q:ℚ)^2-1=(T:ℚ)*k := by
    have e : (q:ℚ)*(q:ℚ)=(T:ℚ)*k+1 := by exact_mod_cast hQT
    nlinarith only [e]
  have hku : (k:ℚ)*(u:ℚ)=2*(t:ℚ)-1 := by linarith
  have hw : paperWeight23 q u t=(T:ℚ)/8 := by
    unfold paperWeight23
    rw [hQR,hs',show (T:ℚ)*k*u=(T:ℚ)*((k:ℚ)*u) by ring,hku]
    field_simp [ht0]; ring
  refine ⟨det,familyMatrix_mem q D u t det hqpos hDpos hupos htpos,?_⟩
  rw [weight_familyMatrix _ q D u t det hqpos hupos htpos,hw,hT]
  push_cast; ring

end FinalProof.Consolidation59
