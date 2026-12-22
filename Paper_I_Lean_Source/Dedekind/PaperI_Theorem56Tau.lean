import Dedekind.PaperI_DiscriminantFourier62B2
import Dedekind.PaperI_Consolidation58Lemma55
import TauCeti.NumberTheory.ModularForms.Integral.BoundedDenominators

noncomputable section

namespace FinalProof.ExternalBridge

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open Contradiction62A DiscriminantFourier62B2 FourierIdentification61C
open FunctionalUnitR9 Lemma53CuspR6

/-- Paper I V2, Theorem 5.6, by bounded denominators of a genuine cusp form. -/
theorem paperI_theorem_5_6 (m : ℕ) (hm : 1 < m) (hc : m.Coprime 6) :
    actualFixedChi55R6 m hm hc ≠ 1 := by
  let _ : NeZero (m ^ 4) := ⟨pow_ne_zero 4 (by omega)⟩
  intro hχ
  obtain ⟨H, hH, hUnbounded⟩ := actual_root_rational_unbounded_61C m hm hc hχ
  obtain ⟨F, _, U, hU, hQ⟩ := discriminant_clearing_certified62 m hm hc
    (fixed_root_functional_unit m hm hc hχ) H hH
  let P := (PowerSeries.X : PowerSeries ℚ)^2 * (liftRat26 U * H)
  let F₁ := CuspForm.restrict (Gamma1_map_le_Gamma0_map (m ^ 4)) F
  have hcoeff (n : ℕ) : (qExpansion 1 F₁).coeff n = (P.coeff n : ℂ) := by
    change (qExpansion 1 (F : UpperHalfPlane → ℂ)).coeff n = _
    rw [show qExpansion 1 (F : UpperHalfPlane → ℂ) = PowerSeries.map (Rat.castHom ℂ) P
      from hQ.symm, PowerSeries.coeff_map, Rat.coe_castHom]
  obtain ⟨D, hD, hInt⟩ := CuspForm.exists_nsmul_qExpansion_coeff_eq_intCast F₁
    (fun n => ⟨P.coeff n, hcoeff n⟩)
  have hP : BoundedDenominators26 P := by
    apply (Consolidation58.boundedDen_iff_58 P).2
    refine ⟨D, Nat.pos_of_ne_zero hD, ?_⟩
    intro n
    obtain ⟨z, hz⟩ := hInt n
    rw [hcoeff n, nsmul_eq_mul] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  exact hUnbounded ((bounded_shift_unit_iff_62 2 U H hU).mp hP)

end FinalProof.ExternalBridge
