import Citadel85G.Assembly

noncomputable section
open UpperHalfPlane Function
open scoped MatrixGroups Manifold Topology
namespace FinalProof.Batch86

/-- Weight-zero congruence modular unit in the analytic cusp-germ presentation. -/
def IsCongruenceModularUnit (Γ : Subgroup SL(2,ℤ)) (f : ℍ → ℂ) : Prop :=
  (∃ L : ℕ, 0 < L ∧ CongruenceSubgroup.Gamma L ≤ Γ) ∧
  MDiff f ∧ (∀ z, f z ≠ 0) ∧
  (∀ B : SL(2,ℤ), B ∈ Γ → ∀ z : ℍ, f (B • z) = f z) ∧
  (∀ B : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧
    Periodic ((fun z : ℍ => f (B • z)) ∘ ofComplex) (w : ℝ) ∧
    MeromorphicAt (cuspFunction (w : ℝ) (fun z : ℍ => f (B • z))) 0)

/-- Laurent expansion q_M^(-s) H, represented by its analytic regularization. -/
def HasRationalLaurentExpansion (f : ℍ → ℂ) (A : SL(2,ℤ))
    (M s : ℕ) (H : PowerSeries ℚ) : Prop :=
  let R : ℍ → ℂ := (fun z : ℍ => Periodic.qParam (M : ℝ) (z : ℂ)^s) *
    (fun z : ℍ => f (A • z))
  Periodic (R ∘ ofComplex) (M : ℝ) ∧
  AnalyticAt ℂ (cuspFunction (M : ℝ) R) 0 ∧
  qExpansion (M : ℝ) R = PowerSeries.map (Rat.castHom ℂ) H

/-- The already certified arbitrary-cusp theorem through the shared unit interface. -/
theorem paperI_theorem_1_10_unit (Γ : Subgroup SL(2,ℤ)) (f : ℍ → ℂ)
    (hu : IsCongruenceModularUnit Γ f) (A : SL(2,ℤ)) (M s : ℕ) [NeZero M]
    (H : PowerSeries ℚ) (h : HasRationalLaurentExpansion f A M s H) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ n : ℕ, ∃ a : ℤ, (D : ℚ) * H.coeff n = (a : ℚ) := by
  obtain ⟨⟨L,hL,hΓ⟩,hf,_,hinv,hmer⟩ := hu
  let : NeZero L := ⟨hL.ne'⟩
  obtain ⟨hp,ha,hH⟩ := h
  exact Batch85G.paperI_theorem_1_10_analytic Γ L M hΓ f hf hinv hmer A s H hp ha hH

#print axioms paperI_theorem_1_10_unit
end FinalProof.Batch86
