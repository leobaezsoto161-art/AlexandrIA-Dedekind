import Newman.NewmanTheorem
import Mathlib.Tactic

open scoped BigOperators
open FinalProof.Newman76H FinalProof.Newman76S
namespace FinalProof.Test77
set_option maxHeartbeats 8000000

/-- Explicit invariant, holomorphic, nonvanishing eta ratio with finite cusp poles. -/
theorem paperI_lemma_5_1 (m : ℕ) (hm : 1 < m) (ho : Odd m)
    (hc6 : Nat.Coprime m 6) :
    let N := m^4
    let f : ℂ → ℂ := fun z => ModularForm.eta ((N : ℂ)*z) / ModularForm.eta z
    AnalyticOnNhd ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
    (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, f z ≠ 0) ∧
    (∀ (a b c d : ℤ), (N : ℤ) ∣ c → a*d-b*c=1 → ∀ z : ℂ, 0 < z.im →
      f (((a : ℂ)*z+b)/((c : ℂ)*z+d)) = f z) ∧
    (∀ (a b c d : ℤ), a*d-b*c=1 → ∃ j : ℕ, ∃ H : ℂ → ℂ,
      AnalyticAt ℂ H 0 ∧ ∀ z : ℂ, 0 < z.im →
        H (Function.Periodic.qParam (N : ℝ) z) =
          Function.Periodic.qParam (N : ℝ) z ^ j * f (((a : ℂ)*z+b)/((c : ℂ)*z+d))) := by
  classical
  dsimp only
  let N : ℕ := m^4
  change AnalyticOnNhd ℂ (fun z => ModularForm.eta ((N : ℂ)*z) / ModularForm.eta z) _ ∧ _
  have hN : 1 < N := by
    change 1 < m^4
    first
    | exact Nat.one_lt_pow (by decide) hm
  have hn0 : N ≠ 0 := by omega
  have hn1 : N ≠ 1 := by omega
  have h3 : m % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ m := Nat.dvd_of_mod_eq_zero h
    have hd' : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd hd (by norm_num)
    rw [hc6.gcd_eq_one] at hd'
    norm_num at hd'
  have h2 : m % 2 = 1 := by
    obtain ⟨v,hv⟩ := ho
    omega
  have hmod : N % 24 = 1 := by
    change m^4 % 24 = 1
    rw [Nat.pow_mod]
    have hb : m % 24 < 24 := Nat.mod_lt _ (by norm_num)
    have hh2 : (m % 24) % 2 = 1 := by omega
    have hh3 : (m % 24) % 3 ≠ 0 := by omega
    generalize he : m % 24 = t at hb hh2 hh3 ⊢
    interval_cases t <;> norm_num at *
  have hcong : (24 : ℤ) ∣ (N : ℤ)-1 := by
    refine ⟨(N / 24 : ℕ), ?_⟩
    have hd := Nat.mod_add_div N 24
    omega
  let r : ℕ → ℤ := fun δ => if δ = 1 then -1 else if δ = N then 1 else 0
  let S : Finset ℕ := {1,N}
  have hsub : S ⊆ N.divisors := by
    intro δ hδ
    simp [S] at hδ
    rcases hδ with h | h
    · subst δ; exact Nat.mem_divisors.mpr ⟨one_dvd N, hn0⟩
    · subst δ; exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
  have hout : ∀ δ ∈ N.divisors, δ ∉ S → r δ = 0 := by
    intro δ hδ hnot
    have hh : δ ≠ 1 ∧ δ ≠ N := by simpa [S] using hnot
    simp [r,hh.1,hh.2]
  have hsum (v : ℕ → ℤ) : (∑ δ ∈ N.divisors, v δ * r δ) = -v 1 + v N := by
    calc
      _ = ∑ δ ∈ S, v δ * r δ := (Finset.sum_subset hsub (by intro δ hδ hh; rw [hout δ hδ hh, mul_zero])).symm
      _ = _ := by simp [S,r,hn1,Ne.symm hn1]
  have hR : exponentSum N r = 2*(0 : ℤ) := by
    have h := hsum (fun _ => 1)
    simpa [exponentSum] using h
  have hA : 24 ∣ firstSum N r := by
    have h := hsum (fun δ => (δ : ℤ))
    have he : firstSum N r = (N : ℤ)-1 := by
      simpa [firstSum, mul_comm, sub_eq_add_neg, add_comm] using h
    rw [he]; exact hcong
  have hB : 24 ∣ secondSum N r := by
    have h := hsum (fun δ => ((N / δ : ℕ) : ℤ))
    have he : secondSum N r = 1-(N : ℤ) := by
      first
      | simpa [secondSum, hn0, Nat.div_self (Nat.pos_of_ne_zero hn0), mul_comm, sub_eq_add_neg, add_comm] using h
    rw [he]
    obtain ⟨v,hv⟩ := hcong
    exact ⟨-v, by linarith⟩
  have hprod {K : Type} [CommGroupWithZero K] (v : ℕ → K) :
      (∏ δ ∈ N.divisors, v δ ^ r δ) = (v 1)⁻¹ * v N := by
    calc
      _ = ∏ δ ∈ S, v δ ^ r δ := (Finset.prod_subset hsub (by intro δ hδ hh; rw [hout δ hδ hh,zpow_zero])).symm
      _ = _ := by simp [S,r,hn1,Ne.symm hn1]
  have hs : IsSquare (∏ δ ∈ N.divisors, (δ : ℚ)^r δ) := by
    rw [hprod (fun δ => (δ : ℚ))]
    refine ⟨(m : ℚ)^2, ?_⟩
    norm_num [N, Nat.cast_pow] ; ring
  have hf : etaQuotient N r = fun z => ModularForm.eta ((N : ℂ)*z) / ModularForm.eta z := by
    funext z
    unfold etaQuotient
    rw [hprod (fun δ => ModularForm.eta ((δ : ℂ)*z))]
    simp [div_eq_mul_inv, mul_comm]
  obtain ⟨χ,ha,hne,hΓ0,hΓ1,hchar,hclass,hcusp,hprincipal,hinv⟩ :=
    FinalProof.Newman76T.paperI_theorem_1_8 N r 0 hN hA hB hR
  rw [hf] at ha hne
  refine ⟨ha,hne,?_,?_⟩
  · intro a b c d hc hd z hz
    have h := hinv rfl hs a b c d hc hd z hz
    rw [hf] at h
    exact h
  · intro a b c d hd
    obtain ⟨j,H,hH,hj⟩ := hcusp a b c d hd
    refine ⟨j,H,hH,?_⟩
    intro z hz
    change H (Function.Periodic.qParam (N : ℝ) z) =
      Function.Periodic.qParam (N : ℝ) z ^ j *
        (ModularForm.eta ((N : ℂ) * (((a : ℂ)*z+b)/((c : ℂ)*z+d))) /
          ModularForm.eta (((a : ℂ)*z+b)/((c : ℂ)*z+d)))
    rw [hj z hz]
    unfold slash
    rw [neg_zero, zpow_zero, one_mul, hf]

end FinalProof.Test77
