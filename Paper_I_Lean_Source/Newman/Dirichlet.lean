import Newman.MatrixAction
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

open scoped BigOperators
open FinalProof.Newman76H FinalProof.Newman76I FinalProof.Newman76J FinalProof.Newman76K
namespace FinalProof.Newman76L
set_option maxHeartbeats 6000000

variable (N : ℕ) (r : ℕ → ℤ) (k : ℤ)

theorem unit_val_coprime [NeZero N] (x : ZMod N) (hx : IsUnit x) : N.Coprime x.val := by
  obtain ⟨u, rfl⟩ := hx
  exact (ZMod.val_coe_unit_coprime u).symm

theorem intCast_val_eq_residue [NeZero N] (d : ℤ) (hN : 0 < N) :
    (d : ZMod N).val = residue N d := by
  apply Int.ofNat_injective
  change ((d : ZMod N).val : ℤ) = (residue N d : ℤ)
  rw [ZMod.val_intCast, residue_cast N d hN]

noncomputable def etaCharacter [NeZero N] (hN : 0 < N)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r)
    (hR : exponentSum N r = 2*k) : DirichletCharacter ℤ N := by
  classical
  exact {
    toFun := fun x => if IsUnit x then levelCharacter N r k x.val else 0
    map_one' := by
      rw [ite_eq_left isUnit_one]
      have h := signed_character_one N r k hN hA hB hR
      unfold signedCharacter at h
      rw [← intCast_val_eq_residue N 1 hN] at h
      simpa only [Int.cast_one] using h
    map_mul' := by
      intro x y
      by_cases hx : IsUnit x <;> by_cases hy : IsUnit y
      · rw [ite_eq_left (hx.mul hy), ite_eq_left hx, ite_eq_left hy]
        have hxc := unit_val_coprime N x hx
        have hyc := unit_val_coprime N y hy
        have hxy := unit_val_coprime N (x*y) (hx.mul hy)
        have hp : N.Coprime (x.val*y.val) :=
          (Nat.coprime_mul_iff_left.mpr ⟨hxc.symm,hyc.symm⟩).symm
        calc
          _ = levelCharacter N r k (x.val*y.val) := by
            apply level_character_periodic N _ _ r k hN hxy hp _ hA hB hR
            rw [ZMod.val_mul, Nat.mod_mod]
          _ = _ := level_character_mul N _ _ r k hN hxc hyc hA hB hR
      · rw [ite_eq_right (fun h => hy (IsUnit.mul_iff.mp h).2), ite_eq_left hx, ite_eq_right hy, mul_zero]
      · rw [ite_eq_right (fun h => hx (IsUnit.mul_iff.mp h).1), ite_eq_right hx, ite_eq_left hy, zero_mul]
      · rw [ite_eq_right (fun h => hx (IsUnit.mul_iff.mp h).1), ite_eq_right hx, ite_eq_right hy, zero_mul]
    map_nonunit' := by
      intro x hx
      exact ite_eq_right hx }

theorem etaCharacter_intCast [NeZero N] (hN : 0 < N)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r)
    (hR : exponentSum N r = 2*k) (d : ℤ) (hd : d.gcd (N : ℤ) = 1) :
    etaCharacter N r k hN hA hB hR (d : ZMod N) = signedCharacter N r k d := by
  have hrc := residue_coprime N d hN hd
  have hv := intCast_val_eq_residue N d hN
  have hu : IsUnit (d : ZMod N) := by
    rw [← ZMod.natCast_zmod_val (d : ZMod N), hv]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hrc.symm
  change (if IsUnit (d : ZMod N) then levelCharacter N r k (d : ZMod N).val else 0) = _
  rw [ite_eq_left hu, hv] ; rfl

theorem bundled_transform [NeZero N] (hN : 0 < N)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r)
    (hR : exponentSum N r = 2*k) (a b c d : ℤ) (hc : (N : ℤ) ∣ c)
    (hdet : a*d-b*c=1) (z : ℂ) (hz : 0 < z.im) :
    0 < (((a : ℂ)*z+(b : ℂ))/((c : ℂ)*z+(d : ℂ))).im ∧
    etaQuotient N r (((a : ℂ)*z+(b : ℂ))/((c : ℂ)*z+(d : ℂ))) =
      (etaCharacter N r k hN hA hB hR (d : ZMod N) : ℂ)*((c : ℂ)*z+(d : ℂ))^k*etaQuotient N r z := by
  obtain ⟨v,hv⟩ := hc
  have hd : d.gcd (N : ℤ)=1 := by
    apply bezout_gcd d (N : ℤ) a (b*v)
    rw [hv] at hdet
    linear_combination hdet
  rw [etaCharacter_intCast N r k hN hA hB hR d hd]
  exact fractional_linear_transform N a b c d k r hN ⟨v,hv⟩ hA hB hR hdet z hz

theorem square_numerator_unit [NeZero N] (hN : 0 < N)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r)
    (hR : exponentSum N r = 2*k) (hs : IsSquare (characterNumerator N r k))
    (d : ℤ) (hd : d.gcd (N : ℤ)=1) : signedCharacter N r k d = 1 := by
  obtain ⟨e,t,he,ho,heq⟩ := positive_odd_shift N d hN hd
  have hu : IsUnit (d : ZMod N) := by
    rw [← ZMod.natCast_zmod_val (d : ZMod N), intCast_val_eq_residue N d hN]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (residue_coprime N d hN hd).symm
  have heZ : (e : ZMod N) = (d : ZMod N) := by
    have h := congrArg (fun x : ℤ => (x : ZMod N)) heq
    simpa using h
  have hc : N.Coprime e := ((ZMod.isUnit_iff_coprime e N).mp (heZ.symm ▸ hu)).symm
  have hJ : signedCharacter N r k d = jacobiSym (characterNumerator N r k) e := by
    calc
      _ = signedCharacter N r k (e : ℤ) := by rw [heq, signed_character_periodic]
      _ = levelCharacter N r k e := signed_character_nat N e r k hN hc hA hB hR
      _ = _ := level_character_odd N e r k hc ho
  have hn : jacobiSym (characterNumerator N r k) e ≠ 0 := by
    rw [← hJ, ← etaCharacter_intCast N r k hN hA hB hR d hd]
    exact MulChar.apply_ne_zero_iff.mpr hu
  obtain ⟨s,hs⟩ := hs
  rw [hs, jacobiSym.mul_left] at hn hJ
  have hg : s.gcd (e : ℤ) = 1 := by
    by_contra h
    have hz : jacobiSym s e = 0 := jacobiSym.eq_zero_iff.mpr ⟨ne_of_gt he,h⟩
    simp [hz] at hn
  rw [hJ]
  simpa [pow_two] using (jacobiSym.sq_one hg)

theorem square_numerator_principal [NeZero N] (hN : 0 < N)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r)
    (hR : exponentSum N r = 2*k) (hs : IsSquare (characterNumerator N r k)) :
    etaCharacter N r k hN hA hB hR = 1 := by
  apply MulChar.ext
  intro u
  let d : ℕ := (u : ZMod N).val
  have hd : (d : ZMod N) = (u : ZMod N) := ZMod.natCast_zmod_val _
  have hg : (d : ℤ).gcd (N : ℤ)=1 := by
    rw [Int.gcd_natCast_natCast]
    exact ZMod.val_coe_unit_coprime u
  rw [MulChar.one_apply_coe, ← hd, ← Int.cast_natCast,
    etaCharacter_intCast N r k hN hA hB hR (d : ℤ) hg]
  exact square_numerator_unit N r k hN hA hB hR hs (d : ℤ) hg

-- The exact rational square-class identity is located in the certified import closure.
theorem rational_square_numerator (hN : 0 < N)
    (hs : IsSquare ((-1 : ℚ)^k * ∏ δ ∈ N.divisors, (δ : ℚ)^r δ)) :
    IsSquare (characterNumerator N r k) := by
  refine And.right (And.intro hN ?_)
  apply Rat.isSquare_intCast_iff.mp
  have hclear : (characterNumerator N r k : ℚ) =
      ((-1 : ℚ)^k * ∏ δ ∈ N.divisors, (δ : ℚ)^r δ) *
      (∏ δ ∈ N.divisors, (δ : ℚ)^(-r δ).toNat)^2 := by
    exact FinalProof.Newman76I.character_square_class N r k
  rw [hclear]
  obtain ⟨s,hs⟩ := hs
  rw [hs]
  refine ⟨s * (∏ δ ∈ N.divisors, (δ : ℚ)^(-r δ).toNat), ?_⟩
  ring

theorem rational_square_principal [NeZero N] (hN : 0 < N)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r)
    (hR : exponentSum N r = 2*k)
    (hs : IsSquare ((-1 : ℚ)^k * ∏ δ ∈ N.divisors, (δ : ℚ)^r δ)) :
    etaCharacter N r k hN hA hB hR = 1 :=
  square_numerator_principal N r k hN hA hB hR (rational_square_numerator N r k hN hs)

end FinalProof.Newman76L
