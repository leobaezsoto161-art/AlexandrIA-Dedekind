import Citadel84A.Clearing
import Citadel85D.Pole
import Citadel85E.Transport
import Citadel85F.FourierAtPeriod
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import Mathlib.Tactic

noncomputable section
open Complex Filter Function Matrix Asymptotics
open Matrix.SpecialLinearGroup UpperHalfPlane ModularForm CongruenceSubgroup
open SlashInvariantForm
open scoped MatrixGroups Topology Manifold Pointwise
namespace FinalProof.Batch85G
set_option maxHeartbeats 10000000

/-- Theorem 1.10 in the analytic cusp-germ presentation: the subgroup contains
CongruenceSubgroup.Gamma L, every cusp has an actual periodic meromorphic germ, and the given
Laurent expansion at A has rational coefficients in parameter q^(1/M).
No pole compensation, normalised congruence subgroup, or bounded-denominator
hypothesis is assumed. The finite Laurent shift is s; H is its regularization. -/
theorem paperI_theorem_1_10_analytic (Γ : Subgroup SL(2,ℤ))
    (L M : ℕ) [NeZero L] [NeZero M] (hΓ : CongruenceSubgroup.Gamma L ≤ Γ)
    (f : ℍ → ℂ) (hf : MDiff f)
    (hinv : ∀ B : SL(2,ℤ), B ∈ Γ → ∀ z : ℍ, f (B • z) = f z)
    (hmer : ∀ B : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧
      Periodic ((fun z : ℍ => f (B • z)) ∘ ofComplex) (w : ℝ) ∧
      MeromorphicAt (cuspFunction (w : ℝ) (fun z : ℍ => f (B • z))) 0)
    (A : SL(2,ℤ)) (s : ℕ) (H : PowerSeries ℚ)
    (hper : Periodic (((fun z : ℍ => Periodic.qParam (M : ℝ) (z : ℂ)^s) *
      (fun z : ℍ => f (A • z))) ∘ ofComplex) (M : ℝ))
    (ha : AnalyticAt ℂ (cuspFunction (M : ℝ)
      ((fun z : ℍ => Periodic.qParam (M : ℝ) (z : ℂ)^s) * (fun z : ℍ => f (A • z)))) 0)
    (hH : qExpansion (M : ℝ)
      ((fun z : ℍ => Periodic.qParam (M : ℝ) (z : ℂ)^s) * (fun z : ℍ => f (A • z))) =
      PowerSeries.map (Rat.castHom ℂ) H) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ n : ℕ, ∃ a : ℤ, (D : ℚ) * H.coeff n = (a : ℚ) := by
  let d := L*M
  let : NeZero d := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne M)⟩
  have hd : 0 < d := NeZero.pos d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 < L := NeZero.pos L
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hsub : CongruenceSubgroup.Gamma d ≤ Γ := (Gamma_le_Gamma_of_dvd (dvd_mul_right L M)).trans hΓ
  have hpole (B : SL(2,ℤ)) : ∃ j : ℕ, BoundedAtFilter atImInfty
      ((discriminant : ℍ → ℂ)^j * (fun z : ℍ => f (B • z))) := by
    obtain ⟨w,hw,hp,hm⟩ := hmer B
    exact Batch85D.pole_from_meromorphic _ w hw hp hm
  obtain ⟨k,_,F,hF⟩ := Batch84A.clear_cusps (CongruenceSubgroup.Gamma d) f hf
    (fun B hB => hinv B (hsub hB)) hpole
  obtain ⟨F',hF',hFa,G,hG⟩ := Batch85E.transport_cusp_form d F A
  have hprod : (F' : ℍ → ℂ) = (discriminant : ℍ → ℂ)^k * (fun z : ℍ => f (A • z)) := by
    rw [hF',hF]
    funext z
    rw [SL_slash_apply]
    have hδ := congrFun (slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant A) z
    rw [SL_slash_apply] at hδ
    change (discriminant (A • z)^k * f (A • z)) *
      denom (A : GL (Fin 2) ℝ) z ^ (-(12 * (k : ℤ))) = _
    rw [show -(12 * (k : ℤ)) = (-(12 : ℤ)) * (k : ℤ) by ring, _root_.zpow_mul, zpow_natCast]
    calc
      _ = (discriminant (A • z) * denom (A : GL (Fin 2) ℝ) z ^ (-(12 : ℤ)))^k * f (A • z) := by rw [mul_pow]; ring
      _ = _ := by rw [hδ]; rfl
  let R : ℍ → ℂ := (fun z : ℍ => Periodic.qParam (M : ℝ) (z : ℂ)^s) * (fun z : ℍ => f (A • z))
  let Qs : ℍ → ℂ := fun z => Periodic.qParam (d : ℝ) (z : ℂ)^(L*s)
  have hdEq : (d : ℝ) = (L : ℝ) * (M : ℝ) := by simp [d]
  have hQs : AnalyticAt ℂ (cuspFunction (d : ℝ) Qs) 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow (d : ℝ) (L*s)
  have hRa : AnalyticAt ℂ (cuspFunction (d : ℝ) R) 0 := by
    rw [hdEq]
    exact TauCeti.analyticAt_cuspFunction_nat_mul hM hL hper ha
  have hQexp : qExpansion (d : ℝ) R = PowerSeries.map (Rat.castHom ℂ) (H.expand L hL.ne') := by
    rw [hdEq, TauCeti.qExpansion_nat_mul hM hL hper ha, show qExpansion (M : ℝ) R = _ from hH]
    ext n
    simp only [PowerSeries.coeff_expand, PowerSeries.coeff_map]
    split_ifs <;> simp
  have hΔ1 : AnalyticAt ℂ (cuspFunction 1 (discriminant : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hΔ : AnalyticAt ℂ (cuspFunction (d : ℝ) (discriminant : ℍ → ℂ)) 0 := by
    simpa using TauCeti.analyticAt_cuspFunction_nat_mul one_ne_zero hd
      (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL) hΔ1
  have hΔk : AnalyticAt ℂ (cuspFunction (d : ℝ) ((discriminant : ℍ → ℂ)^k)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hΔ.continuousAt k]
    exact hΔ.pow k
  have hq : ∀ z : ℍ, Qs z = Periodic.qParam (M : ℝ) (z : ℂ)^s := by
    intro z
    dsimp [Qs]
    rw [hdEq,pow_mul,TauCeti.Periodic.qParam_nat_mul_pow hL.ne']
  have he : Qs * (F' : ℍ → ℂ) = (discriminant : ℍ → ℂ)^k * R := by
    rw [hprod]
    funext z
    simp only [Pi.mul_apply,Pi.pow_apply,R,hq]
    ring
  have hexp := congrArg (qExpansion (d : ℝ)) he
  rw [UpperHalfPlane.qExpansion_mul hQs hFa, UpperHalfPlane.qExpansion_mul hΔk hRa,
    TauCeti.UpperHalfPlane.qExpansion_pow hΔ k,
    show qExpansion (d : ℝ) Qs = (PowerSeries.X : PowerSeries ℂ)^(L*s) from
      TauCeti.UpperHalfPlane.qExpansion_qParam_pow hdR (L*s), hQexp, ← hG] at hexp
  obtain ⟨D,hD,hInt⟩ := Batch85F.bounded_of_cleared_expansion_at_period d G (H.expand L hL.ne') (L*s) k hexp
  refine ⟨D,hD,fun n => ?_⟩
  obtain ⟨a,ha'⟩ := hInt (L*n)
  exact ⟨a,by simpa only [PowerSeries.coeff_expand_mul] using ha'⟩

#print axioms paperI_theorem_1_10_analytic
end FinalProof.Batch85G
