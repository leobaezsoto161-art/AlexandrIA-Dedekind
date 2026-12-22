import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import Mathlib.Tactic

noncomputable section
open Complex Filter Function Matrix
open Matrix.SpecialLinearGroup UpperHalfPlane ModularForm CongruenceSubgroup
open SlashInvariantForm
open scoped MatrixGroups Topology Manifold Pointwise
namespace FinalProof.Batch85E
set_option maxHeartbeats 6000000

/-- At an arbitrary integral cusp, translate a principal-level cusp form,
then dilate by the level itself. Its expansion at that period becomes an
ordinary q-expansion on Gamma1(d*d). -/
theorem transport_cusp_form (d : ℕ) [NeZero d] {k : ℤ}
    (F : CuspForm ((CongruenceSubgroup.Gamma d).map (mapGL ℝ)) k) (A : SL(2,ℤ)) :
    ∃ F' : CuspForm ((CongruenceSubgroup.Gamma d).map (mapGL ℝ)) k,
      (F' : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[k] A) ∧
      AnalyticAt ℂ (cuspFunction (d : ℝ) (F' : ℍ → ℂ)) 0 ∧
      ∃ G : CuspForm ((Gamma1 (d*d)).map (mapGL ℝ)) k,
        qExpansion 1 G = qExpansion (d : ℝ) F' := by
  have hd : 0 < d := NeZero.pos d
  let F' : CuspForm ((CongruenceSubgroup.Gamma d).map (mapGL ℝ)) k :=
    CuspForm.mcast rfl (CuspForm.translate F (mapGL ℝ A))
      (Gamma_map_inv_conjAct_eq d A).symm
  have hF' : (F' : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[k] A) := by
    funext z
    change (CuspForm.mcast rfl (CuspForm.translate F (mapGL ℝ A))
      (Gamma_map_inv_conjAct_eq d A).symm) z = _
    refine (CuspForm.mcast_apply rfl (CuspForm.translate F (mapGL ℝ A))
      (Gamma_map_inv_conjAct_eq d A).symm z).trans ?_
    calc
      _ = ((F : ℍ → ℂ) ∣[k] mapGL ℝ A) z := congr_fun (CuspForm.coe_translate F _) z
      _ = _ := by rw [SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  have hle : ((Gamma1 (d*d)).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • ((CongruenceSubgroup.Gamma d).map (mapGL ℝ)) := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [TauCeti.mem_conjAct_inv_scaleGL_iff]
    obtain ⟨c,hc⟩ := mem_Gamma0_iff_dvd.mp (Gamma1_in_Gamma0 _ hγ)
    have hcd : γ 1 0 = (d : ℤ) * ((d : ℤ) * c) := by
      rw [hc, Nat.cast_mul, mul_assoc]
    rw [TauCeti.mapGL_conjScale γ _ hcd]
    have hγd := (Gamma1_mem d γ).mp
      (Gamma1_le_Gamma1_of_dvd (dvd_mul_right d d) hγ)
    have hmem : TauCeti.conjScale d γ ((d : ℤ) * c) hcd ∈ CongruenceSubgroup.Gamma d := by
      rw [Gamma_mem]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hγd.1
      · simp
      · simp
      · simpa using hγd.2.1
    exact ⟨_, hmem, rfl⟩
  let G : CuspForm ((Gamma1 (d*d)).map (mapGL ℝ)) k :=
    TauCeti.CuspForm.levelRaise d hle F'
  have hperiod : (d : ℝ) ∈ ((CongruenceSubgroup.Gamma d).map (mapGL ℝ)).strictPeriods := by
    have hh := TauCeti.natCast_mem_strictPeriods_conjAct_of_Gamma_le
      (Γ := (CongruenceSubgroup.Gamma d).map (mapGL ℝ)) (N := d) le_rfl (1 : SL(2,ℤ))
    simp
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : AnalyticAt ℂ (cuspFunction (d : ℝ) (F' : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero F' hdR hperiod
  have hGa : AnalyticAt ℂ (cuspFunction 1 (G : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero G one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map _)
  have hsum (z : ℍ) : HasSum (fun n : ℕ => (qExpansion (d : ℝ) F').coeff n •
      Periodic.qParam 1 (z : ℂ)^n) (G z) := by
    have h := ModularForm.hasSum_qExpansion (F' : ModularForm ((CongruenceSubgroup.Gamma d).map (mapGL ℝ)) k)
      hdR hperiod (TauCeti.scaleGL d • z)
    have hq : Periodic.qParam (d : ℝ) ((TauCeti.scaleGL d • z : ℍ) : ℂ) =
        Periodic.qParam 1 (z : ℂ) := by
      simp only [Periodic.qParam, TauCeti.coe_scaleGL_smul, Complex.ofReal_natCast,
        Complex.ofReal_one, div_one]
      congr 1
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
    rw [hq] at h
    simpa only [G, TauCeti.CuspForm.levelRaise_apply, ModularFormClass.coe_modularForm, smul_eq_mul] using h
  refine ⟨F', hF', ha, G, ?_⟩
  ext n
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hGa hsum n).symm

#print axioms transport_cusp_form
end FinalProof.Batch85E
