
import Newman.AnalyticMultiplier
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

open Complex
open scoped BigOperators Real
open FinalProof
namespace FinalProof.Newman76H
set_option maxHeartbeats 4000000

noncomputable def etaQuotient (N : ℕ) (r : ℕ → ℤ) (z : ℂ) : ℂ :=
  ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ) * z) ^ r δ

def firstSum (N : ℕ) (r : ℕ → ℤ) : ℤ :=
  ∑ δ ∈ N.divisors, (δ : ℤ) * r δ

def secondSum (N : ℕ) (r : ℕ → ℤ) : ℤ :=
  ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ

def exponentSum (N : ℕ) (r : ℕ → ℤ) : ℤ :=
  ∑ δ ∈ N.divisors, r δ

def scaledC (N v δ : ℕ) : ℕ := (N / δ) * v

def weightedPhase (N v d : ℕ) (a b : ℤ) (r : ℕ → ℤ) : ℤ :=
  ∑ δ ∈ N.divisors, r δ * Newman76A.uniformPhase a (b * (δ : ℤ)) (scaledC N v δ : ℤ) (d : ℤ)

theorem divisor_factorization (N δ : ℕ) (hδ : δ ∈ N.divisors) :
    (N / δ) * δ = N := by
  exact Nat.div_mul_cancel (Nat.mem_divisors.mp hδ).1

theorem weighted_phase_identity (N v d : ℕ) (a b : ℤ) (r : ℕ → ℤ) :
    weightedPhase N v d a b r =
      ((a - 2 * (d : ℤ)) * (v : ℤ) - b * (d : ℤ) * (N : ℤ) * (v : ℤ)^2) * secondSum N r +
      b * (d : ℤ) * firstSum N r + 3 * ((d : ℤ) - 1) * exponentSum N r := by
  let L : ℤ := (a - 2 * (d : ℤ)) * (v : ℤ) - b * (d : ℤ) * (N : ℤ) * (v : ℤ)^2
  unfold weightedPhase firstSum secondSum exponentSum
  change (∑ δ ∈ N.divisors, r δ * Newman76A.uniformPhase a (b * (δ : ℤ)) (scaledC N v δ : ℤ) (d : ℤ)) =
    L * (∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ) +
    b * (d : ℤ) * (∑ δ ∈ N.divisors, (δ : ℤ) * r δ) +
    3 * ((d : ℤ) - 1) * (∑ δ ∈ N.divisors, r δ)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro δ hδ
  have hN : ((N / δ : ℕ) : ℤ) * (δ : ℤ) = (N : ℤ) := by
    exact_mod_cast divisor_factorization N δ hδ
  unfold Newman76A.uniformPhase scaledC L
  simp only [Nat.cast_mul]
  rw [← hN]
  ring

theorem weighted_phase_congruence (N v d : ℕ) (a b k : ℤ) (r : ℕ → ℤ)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2 * k) :
    24 ∣ weightedPhase N v d a b r - 6 * k * ((d : ℤ) - 1) := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  rw [weighted_phase_identity, hx, hy, hR]
  refine ⟨((a - 2 * (d : ℤ)) * (v : ℤ) - b * (d : ℤ) * (N : ℤ) * (v : ℤ)^2) * y + b * (d : ℤ) * x, ?_⟩
  ring

theorem weighted_phase_exponential (N v d : ℕ) (a b k : ℤ) (r : ℕ → ℤ)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2 * k) :
    Complex.exp ((π : ℂ) * I * (weightedPhase N v d a b r : ℂ) / 12) =
      Complex.exp ((π : ℂ) * I * (k : ℂ) * ((d : ℂ) - 1) / 2) := by
  obtain ⟨t, ht⟩ := weighted_phase_congruence N v d a b k r hA hB hR
  have hphase : weightedPhase N v d a b r = 6 * k * ((d : ℤ) - 1) + 24 * t := by omega
  have hphaseC : (weightedPhase N v d a b r : ℂ) = 6 * (k : ℂ) * ((d : ℂ) - 1) + 24 * (t : ℂ) := by exact_mod_cast hphase
  rw [hphaseC]
  have he : (π : ℂ) * I * (6 * (k : ℂ) * ((d : ℂ) - 1) + 24 * (t : ℂ)) / 12 =
      (π : ℂ) * I * (k : ℂ) * ((d : ℂ) - 1) / 2 + (t : ℂ) * (2 * (π : ℂ) * I) := by ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem eta_factor_transform (N v d δ : ℕ) (a b : ℤ)
    (hN : 0 < N) (hv : 0 < v) (hd : 0 < d) (ho : Odd d) (hδ : δ ∈ N.divisors)
    (hdet : a * (d : ℤ) - b * ((N * v : ℕ) : ℤ) = 1)
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (hact : w * (((N * v : ℕ) : ℂ) * z + (d : ℂ)) = (a : ℂ) * z + (b : ℂ)) :
    ModularForm.eta ((δ : ℂ) * w) =
      (jacobiSym (scaledC N v δ : ℤ) d : ℂ) *
      Complex.exp ((π : ℂ) * I * (Newman76A.uniformPhase a (b * (δ : ℤ)) (scaledC N v δ : ℤ) (d : ℤ) : ℂ) / 12) *
      Complex.exp (Complex.log (((N * v : ℕ) : ℂ) * z + (d : ℂ)) / 2) * ModularForm.eta ((δ : ℂ) * z) := by
  have hNδ := divisor_factorization N δ hδ
  have hδpos : 0 < δ := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hNδ
    omega
  have hdivpos : 0 < N / δ := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, zero_mul] at hNδ
    omega
  have hCpos : 0 < scaledC N v δ := Nat.mul_pos hdivpos hv
  have hscale : scaledC N v δ * δ = N * v := by
    unfold scaledC
    calc
      (N / δ) * v * δ = ((N / δ) * δ) * v := by ring
      _ = N * v := by rw [hNδ]
  have hscaleZ : (scaledC N v δ : ℤ) * (δ : ℤ) = ((N * v : ℕ) : ℤ) := by exact_mod_cast hscale
  have hscaleC : (scaledC N v δ : ℂ) * (δ : ℂ) = ((N * v : ℕ) : ℂ) := by exact_mod_cast hscale
  have hdet' : a * (d : ℤ) - (b * (δ : ℤ)) * (scaledC N v δ : ℤ) = 1 := by
    calc
      a * (d : ℤ) - (b * (δ : ℤ)) * (scaledC N v δ : ℤ) = a * (d : ℤ) - b * ((scaledC N v δ : ℤ) * (δ : ℤ)) := by ring
      _ = 1 := by rw [hscaleZ]; exact hdet
  have hden : (scaledC N v δ : ℂ) * ((δ : ℂ) * z) + (d : ℂ) = ((N * v : ℕ) : ℂ) * z + (d : ℂ) := by rw [← mul_assoc, hscaleC]
  have hz' : 0 < ((δ : ℂ) * z).im := by simp [Complex.mul_im]; positivity
  have hw' : 0 < ((δ : ℂ) * w).im := by simp [Complex.mul_im]; positivity
  have hact' : ((δ : ℂ) * w) * ((scaledC N v δ : ℂ) * ((δ : ℂ) * z) + (d : ℂ)) =
      (a : ℂ) * ((δ : ℂ) * z) + ((b * (δ : ℤ) : ℤ) : ℂ) := by
    rw [hden]
    simp only [Int.cast_mul, Int.cast_natCast]
    calc
      (δ : ℂ) * w * (((N * v : ℕ) : ℂ) * z + (d : ℂ)) = (δ : ℂ) * (w * (((N * v : ℕ) : ℂ) * z + (d : ℂ))) := by ring
      _ = _ := by rw [hact]; ring
  have hm := Newman76G.actual_eta_newman_multiplier a (b * (δ : ℤ)) (scaledC N v δ) d hCpos hd ho hdet' ((δ : ℂ) * z) ((δ : ℂ) * w) hz' hw' hact'
  rw [hden] at hm
  exact hm

theorem finite_eta_quotient_transform (N v d : ℕ) (a b k : ℤ) (r : ℕ → ℤ)
    (hN : 0 < N) (hv : 0 < v) (hd : 0 < d) (ho : Odd d)
    (hA : 24 ∣ firstSum N r) (hB : 24 ∣ secondSum N r) (hR : exponentSum N r = 2 * k)
    (hdet : a * (d : ℤ) - b * ((N * v : ℕ) : ℤ) = 1)
    (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (hact : w * (((N * v : ℕ) : ℂ) * z + (d : ℂ)) = (a : ℂ) * z + (b : ℂ)) :
    etaQuotient N r w =
      (∏ δ ∈ N.divisors, (jacobiSym (scaledC N v δ : ℤ) d : ℂ) ^ r δ) *
      Complex.exp ((π : ℂ) * I * (k : ℂ) * ((d : ℂ) - 1) / 2) *
      Complex.exp ((k : ℂ) * Complex.log (((N * v : ℕ) : ℂ) * z + (d : ℂ))) * etaQuotient N r z := by
  classical
  let S := N.divisors
  let J : ℕ → ℂ := fun δ => (jacobiSym (scaledC N v δ : ℤ) d : ℂ)
  let E : ℕ → ℂ := fun δ => (π : ℂ) * I * (Newman76A.uniformPhase a (b * (δ : ℤ)) (scaledC N v δ : ℤ) (d : ℤ) : ℂ) / 12
  let L : ℂ := Complex.log (((N * v : ℕ) : ℂ) * z + (d : ℂ))
  let f : ℕ → ℂ := fun δ => ModularForm.eta ((δ : ℂ) * z)
  have hfactor : ∀ δ ∈ S, ModularForm.eta ((δ : ℂ) * w) ^ r δ =
      (J δ ^ r δ * Complex.exp ((r δ : ℂ) * E δ)) * Complex.exp ((r δ : ℂ) * (L / 2)) * f δ ^ r δ := by
    intro δ hδ
    have hm := eta_factor_transform N v d δ a b hN hv hd ho hδ hdet z w hz hw hact
    change ModularForm.eta ((δ : ℂ) * w) = J δ * Complex.exp (E δ) * Complex.exp (L / 2) * f δ at hm
    rw [hm]
    simp only [mul_zpow, Complex.exp_int_mul]
  have hphaseSum : (∑ δ ∈ S, (r δ : ℂ) * E δ) = (π : ℂ) * I * (weightedPhase N v d a b r : ℂ) / 12 := by
    unfold weightedPhase
    push_cast
    unfold E S
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro δ hδ
    ring
  have hweightSum : (∑ δ ∈ S, (r δ : ℂ) * (L / 2)) = (k : ℂ) * L := by
    rw [← Finset.sum_mul]
    have hR' : (∑ δ ∈ S, (r δ : ℂ)) = 2 * (k : ℂ) := by
      have h : (∑ δ ∈ N.divisors, r δ) = 2 * k := hR
      exact_mod_cast h
    rw [hR']
    ring
  unfold etaQuotient
  change (∏ δ ∈ S, ModularForm.eta ((δ : ℂ) * w) ^ r δ) =
    (∏ δ ∈ S, J δ ^ r δ) * Complex.exp ((π : ℂ) * I * (k : ℂ) * ((d : ℂ) - 1) / 2) * Complex.exp ((k : ℂ) * L) * (∏ δ ∈ S, f δ ^ r δ)
  calc
    (∏ δ ∈ S, ModularForm.eta ((δ : ℂ) * w) ^ r δ) =
      ∏ δ ∈ S, (J δ ^ r δ * Complex.exp ((r δ : ℂ) * E δ)) * Complex.exp ((r δ : ℂ) * (L / 2)) * f δ ^ r δ := by exact Finset.prod_congr rfl hfactor
    _ = (∏ δ ∈ S, J δ ^ r δ) * (∏ δ ∈ S, Complex.exp ((r δ : ℂ) * E δ)) * (∏ δ ∈ S, Complex.exp ((r δ : ℂ) * (L / 2))) * (∏ δ ∈ S, f δ ^ r δ) := by simp only [Finset.prod_mul_distrib]
    _ = _ := by rw [← Complex.exp_sum, ← Complex.exp_sum, hphaseSum, hweightSum, weighted_phase_exponential N v d a b k r hA hB hR]
end FinalProof.Newman76H
