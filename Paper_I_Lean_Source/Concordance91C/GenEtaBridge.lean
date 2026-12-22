/-
  Formalization of Paper I (AI-assisted development).
  Module: Concordance91C.GenEtaBridge          (round 3)

  STATUS: Included in the successful R19 clean-source build.
  Depends on Candidate86 `Citadel86A.Interface` (included in the R19 clean build).

  CONTENT
   * `genEta_differentiableOn`, `genEtaH_mdiff`, `genEtaH_ne_zero`:
     G_r is holomorphic and nonvanishing on ℍ, proved directly (per review note).
   * `genEta_unit_of_X0`: for G_r ONLY, X₀(N)-predicate ⇒ IsCongruenceModularUnit Γ₀(N).
   * `X0_of_unit`: for ANY f, IsCongruenceModularUnit Γ₀(N) f ⇒ X₀(N)-predicate
     (units are holomorphic, hence meromorphic in the interior).
     The two predicates are NOT identified for arbitrary functions.
   * `genEta_pow`: G_r^v = Newman76H.etaQuotient N e  whenever v·r_δ = e_δ ∈ ℤ.
     This is the link to the certified Newman machinery (Theorem 1.8).
-/
import Concordance91C.NecessityLinear
import Citadel86A.Interface
import Newman.FiniteEtaQuotient

noncomputable section

open Complex UpperHalfPlane
open scoped Real MatrixGroups Manifold Topology

namespace FinalProof.Concordance91C

open FinalProof.ExactLog

theorem genEta_differentiableOn (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ) :
    DifferentiableOn ℂ (genEta ell N r) H40 := by
  show DifferentiableOn ℂ
    (fun z => Complex.exp (∑ δ ∈ N.divisors, (r δ : ℂ) * ell ((δ : ℂ) * z))) H40
  apply DifferentiableOn.cexp
  have hs : ∀ δ ∈ N.divisors, DifferentiableOn ℂ
      (fun x : ℂ => (r δ : ℂ) * ell ((δ : ℂ) * x)) H40 := by
    intro δ hδ
    apply DifferentiableOn.const_mul
    have hmap : Set.MapsTo (fun z : ℂ => (δ : ℂ) * z) H40 H40 :=
      fun z hz => im_nat_mul_pos δ (Nat.pos_of_mem_divisors hδ) z hz
    exact hl.diff.comp (differentiableOn_id.const_mul _) hmap
  have heq : (fun x : ℂ => ∑ δ ∈ N.divisors, (r δ : ℂ) * ell ((δ : ℂ) * x)) =
      ∑ δ ∈ N.divisors, (fun x : ℂ => (r δ : ℂ) * ell ((δ : ℂ) * x)) := by
    funext x
    simp only [Finset.sum_apply]
  rw [heq]
  exact DifferentiableOn.sum hs

theorem genEtaH_mdiff (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ) :
    MDiff (genEtaH ell N r) := by
  intro z
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  have hd' := (genEta_differentiableOn ell hl N r (z : ℂ) z.coe_im_pos).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with x hx
  simp [genEtaH, UpperHalfPlane.ofComplex_apply_of_im_pos hx]

theorem genEtaH_ne_zero (ell : ℂ → ℂ) (N : ℕ) (r : ℕ → ℚ) (z : UpperHalfPlane) :
    genEtaH ell N r z ≠ 0 :=
  Complex.exp_ne_zero _

theorem gamma_le_gamma0 (N : ℕ) :
    CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma0 N := by
  intro B hB
  rw [CongruenceSubgroup.Gamma0_mem]
  exact (CongruenceSubgroup.Gamma_mem.mp hB).2.2.1

/-- For the generalized eta product only: X₀(N) predicate ⇒ shared unit predicate. -/
theorem genEta_unit_of_X0 (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (hN : 0 < N)
    (r : ℕ → ℚ) (hf : IsMeromorphicModularFunctionX0 N (genEtaH ell N r)) :
    Batch86.IsCongruenceModularUnit (CongruenceSubgroup.Gamma0 N) (genEtaH ell N r) :=
  ⟨⟨N, hN, gamma_le_gamma0 N⟩, genEtaH_mdiff ell hl N r, genEtaH_ne_zero ell N r,
    hf.invariant, hf.cusp⟩

/-- For any function: shared unit predicate on Γ₀(N) ⇒ X₀(N) predicate. -/
theorem X0_of_unit (N : ℕ) (f : UpperHalfPlane → ℂ)
    (hu : Batch86.IsCongruenceModularUnit (CongruenceSubgroup.Gamma0 N) f) :
    IsMeromorphicModularFunctionX0 N f := by
  obtain ⟨_, hmd, _, hinv, hcusp⟩ := hu
  refine ⟨?_, hinv, hcusp⟩
  intro z hz
  have hdo : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) H40 := by
    intro w hw
    have hwpos : 0 < w.im := hw
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp
      (hmd (UpperHalfPlane.mk w hwpos))).differentiableWithinAt
  exact (hdo.analyticAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).meromorphicAt

/-- `G_r^v` is the integral eta quotient with exponents `e = v r`. -/
theorem genEta_pow (ell : ℂ → ℂ) (hl : IsEtaLog ell) (N : ℕ) (r : ℕ → ℚ) (v : ℕ)
    (e : ℕ → ℤ) (he : ∀ δ ∈ N.divisors, (v : ℚ) * r δ = e δ) (z : ℂ) (hz : 0 < z.im) :
    genEta ell N r z ^ v = Newman76H.etaQuotient N e z := by
  unfold genEta Newman76H.etaQuotient
  rw [← Complex.exp_nat_mul, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro δ hδ
  have hδz : 0 < ((δ : ℂ) * z).im := im_nat_mul_pos δ (Nat.pos_of_mem_divisors hδ) z hz
  rw [← hl.exp_eq _ hδz, ← Complex.exp_int_mul]
  congr 1
  have hC : (v : ℂ) * (r δ : ℂ) = (e δ : ℂ) := by exact_mod_cast he δ hδ
  rw [← mul_assoc, hC]

end FinalProof.Concordance91C
