import Newman.Dirichlet
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

open scoped BigOperators
open FinalProof.Newman76H FinalProof.Newman76J
namespace FinalProof.Newman76M
set_option maxHeartbeats 4000000

set_option backward.isDefEq.respectTransparency false in
theorem eta_quotient_holomorphic (N : ℕ) (r : ℕ → ℤ) :
    DifferentiableOn ℂ (etaQuotient N r) UpperHalfPlane.upperHalfPlaneSet := by
  classical
  intro z hz
  have hf : ∀ δ ∈ N.divisors, DifferentiableAt ℂ
      (fun w : ℂ => ModularForm.eta ((δ : ℂ)*w)^r δ) z := by
    intro δ hδ
    have hp : 0 < δ := by
      have hn := (Nat.mem_divisors.mp hδ).2
      have hd := (Nat.mem_divisors.mp hδ).1
      by_contra h
      have hzero : δ = 0 := by omega
      rw [hzero] at hd
      exact hn (by simpa using hd)
    have hs := FinalProof.eta_positive_scale_upper_33 δ z hp hz
    have hscale : DifferentiableAt ℂ (fun w : ℂ => (δ : ℂ)*w) z := by fun_prop
    have he : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta ((δ : ℂ)*w)) z :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hs).comp z hscale
    exact he.zpow (Or.inl (ModularForm.eta_ne_zero hs))
  have hprod : DifferentiableAt ℂ
      (fun w : ℂ => ∏ δ ∈ N.divisors, ModularForm.eta ((δ : ℂ)*w)^r δ) z := by
    first
    | exact DifferentiableAt.fun_finsetProd hf
  exact hprod.differentiableWithinAt

theorem eta_quotient_analytic_nonzero (N : ℕ) (r : ℕ → ℤ) :
    AnalyticOnNhd ℂ (etaQuotient N r) UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, etaQuotient N r z ≠ 0 := by
  refine ⟨(eta_quotient_holomorphic N r).analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet, ?_⟩
  intro z hz
  exact quotient_ne_zero N r z hz

end FinalProof.Newman76M
