import Dedekind.PaperI_AllCusps55_R8
import Dedekind.PaperI_DiscriminantIdentity55_R8

noncomputable section
namespace FinalProof.R8Acceptance
open UpperHalfPlane Function Filter Matrix.SpecialLinearGroup
open scoped MatrixGroups Topology
open Lemma53CuspR6 Lemma53CuspR7

/-- Independent acceptance type for the literal triangular matrix and the analytic identity. -/
theorem triangular_delta (N : ℕ) (positive : 0 < N) (A : SL(2,ℤ)) :
    let g := Int.gcd (N : ℤ) (A 1 0)
    ∃ (B : SL(2,ℤ)) (e b : ℤ), (N : ℤ) = e*g ∧
      !![(N : ℤ),0;0,1] * A.val = B.val * !![(g : ℤ),b;0,e] ∧
      ∀ z : ℍ, let Z := (g : ℂ)^2 / N * z + (g : ℂ) * b / N
               0 < Z.im ∧ actualEtaQuotient33 N ((A • z : ℍ) : ℂ)^24 =
                 ((g : ℂ)/N)^12 * ModularForm.discriminant (UpperHalfPlane.ofComplex Z) /
                   ModularForm.discriminant z :=
  DiscriminantIdentityR8.discriminant_scaling_identity N positive A

/-- A test with the original Test 33 function written out, without any input about a root or cusp. -/
theorem eta (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6) (A : SL(2,ℤ)) :
    let f : ℍ → ℂ := fun z => actualEtaQuotient33 (m^4) ((A • z : ℍ) : ℂ)
    ∃ w : ℕ, IsCuspWidth m A w ∧
      (∀ z : ℍ, UpperHalfPlane.cuspFunction (w : ℝ) f (Periodic.qParam (w : ℝ) z) = f z) ∧
      (∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
        H t = t^w * UpperHalfPlane.cuspFunction (w : ℝ) f t) ∧
      MeromorphicAt (UpperHalfPlane.cuspFunction (w : ℝ) f) 0 :=
  AllCuspsR8.eta_all_cusps m hm hc A

theorem root (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) (A : SL(2,ℤ)) :
    let g : ℍ → ℂ := fun z => Lemma52Canonical.manuscriptRoot54C1 (m^4) ((A • z : ℍ) : ℂ)
    ∃ w : ℕ, IsCuspWidth m A w ∧ MeromorphicAt (UpperHalfPlane.cuspFunction (w : ℝ) g) 0 ∧
      ∀ z : ℍ, UpperHalfPlane.cuspFunction (w : ℝ) g (Periodic.qParam (w : ℝ) z) = g z :=
  AllCuspsR8.root_all_cusps m hm hc hχ A

theorem order_and_compensation (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) (A : SL(2,ℤ)) (w : ℕ) (hw : IsCuspWidth m A w) :
    (∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 → H t = t^w * rootCusp m A w t) ∧
    MeromorphicAt (rootCusp m A w) 0 ∧ MeromorphicAt (etaCusp m A w) 0 ∧
    ∃ k : ℤ, meromorphicOrderAt (rootCusp m A w) 0 = k ∧
      meromorphicOrderAt (etaCusp m A w) 0 = ((2*k : ℤ) : WithTop ℤ) :=
  AllCuspsR8.root_at_primitive_width m hm hc hχ A w hw

theorem compatibility (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6) (A B : SL(2,ℤ))
    (γ : actualGamma0_44_R3 m)
    (sameCusp : mapGL ℚ B • (OnePoint.infty : OnePoint ℚ) = mapGL ℚ (γ.val*A) • OnePoint.infty)
    (u v : ℕ) (hu : IsCuspWidth m A u) (hv : IsCuspWidth m B v) :
    u = v ∧ ∃ n : ℤ,
      ((γ.val*A)⁻¹*B = ModularGroup.T^n ∨ (γ.val*A)⁻¹*B = -(ModularGroup.T^n)) ∧
      (Periodic.qParam (u : ℝ) (n : ℂ))^u = 1 ∧
      (∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 → etaCusp m B v t = etaCusp m A u (Periodic.qParam (u : ℝ) n * t)) ∧
      (actualFixedChi55R6 m hm hc = 1 → ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
        rootCusp m B v t = rootCusp m A u (Periodic.qParam (u : ℝ) n * t)) :=
  AllCuspsR8.signed_cusp_compatibility m hm hc A B γ sameCusp u v hu hv

end FinalProof.R8Acceptance
