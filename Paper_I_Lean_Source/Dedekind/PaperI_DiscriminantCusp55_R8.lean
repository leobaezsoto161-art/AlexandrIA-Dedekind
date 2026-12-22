import Dedekind.PaperI_Lemma51Invariance
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.Meromorphic.Order

noncomputable section
namespace FinalProof.DiscriminantCuspR8
open Complex Filter Function Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Real Topology Manifold OnePoint
open ModularForm SlashInvariantForm Asymptotics

private def scaleQ (N : ℕ) (h : 0 < N) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(N : ℚ), 0; 0, 1]
    (by simpa [det_fin_two] using (show (N : ℚ) ≠ 0 by positivity))

private def scaleR (N : ℕ) (h : 0 < N) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (scaleQ N h)

private theorem scale_slash (N : ℕ) (hN : 0 < N) (z : ℍ) :
    (discriminant ∣[(12 : ℤ)] scaleR N hN) z =
      ((N : ℂ)^11) * (ModularForm.eta ((N : ℂ)*z))^24 := by
  have hm : (scaleR N hN).val = !![(N : ℝ), 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [scaleR, GeneralLinearGroup.map_apply, scaleQ, GeneralLinearGroup.mkOfDetNeZero]
  have hd : ((scaleR N hN).det : ℝ) = N := by
    simp [GeneralLinearGroup.val_det_apply, hm, det_fin_two]
  have hdpos : 0 < ((scaleR N hN).det : ℝ) := hd ▸ (by positivity)
  have hden : denom (scaleR N hN) z = 1 := by
    change (((scaleR N hN).val 1 0 : ℝ) : ℂ)*z + ((scaleR N hN).val 1 1 : ℝ) = 1
    simp [hm]
  have hnum : num (scaleR N hN) z = (N : ℂ)*z := by
    change (((scaleR N hN).val 0 0 : ℝ) : ℂ)*z + ((scaleR N hN).val 0 1 : ℝ) = _
    simp [hm]
  have hz : (((scaleR N hN) • z : ℍ) : ℂ) = (N : ℂ)*z := by
    rw [coe_smul_of_det_pos hdpos,hnum,hden,div_one]
  rw [slash_apply,hden,abs_of_pos hdpos,hd]
  simp [σ, show 0 < (scaleR N hN).val.det by rw [hm]; simpa [det_fin_two] using hN,
    discriminant,hz,mul_comm]

private theorem scaled_slash_bounded (N : ℕ) (h : 0 < N) (A : SL(2,ℤ)) :
    IsBoundedAtImInfty ((discriminant ∣[(12 : ℤ)] scaleR N h) ∣[(12 : ℤ)] A) := by
  let u := scaleR N h
  have hc : IsCusp ((u * (A : GL (Fin 2) ℝ)) • (∞ : OnePoint ℝ)) 𝒮ℒ := by
    apply isCusp_SL2Z_iff.mpr
    refine ⟨(scaleQ N h * mapGL ℚ A) • (∞ : OnePoint ℚ), ?_⟩
    rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty, map_mul,
      ← (Rat.castHom ℝ).algebraMap_toAlgebra, A.map_mapGL]
    rfl
  rw [SL_slash, ← SlashAction.slash_mul]
  exact ModularFormClass.bdd_at_cusps CuspForm.discriminant hc _ rfl

def etaAt (N : ℕ) (A : SL(2,ℤ)) (z : ℍ) := actualEtaQuotient33 N ((A • z : ℍ) : ℂ)

def Q (z : ℍ) := Periodic.qParam 1 (z : ℂ)

/-- Uniformly at infinity, q f_N(Az)^24 is bounded at every integral scaling,
for every positive N. This statement requires no modular invariance. -/
theorem power_bound (N : ℕ) (h : 0 < N) (A : SL(2,ℤ)) :
    IsBoundedAtImInfty (etaAt N A ^ 24 * Q) := by
  let B := (discriminant ∣[(12 : ℤ)] scaleR N h) ∣[(12 : ℤ)] A
  have iden : etaAt N A ^ 24 * discriminant = (N : ℂ)^(-11 : ℤ) • B := by
    funext z
    have hd := congrFun (slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant A) z
    rw [SL_slash_apply] at hd
    have dn := discriminant_ne_zero (A • z)
    have eq : denom (A : GL (Fin 2) ℝ) z ^ (-(12 : ℤ)) =
        discriminant z / discriminant (A • z) := by
      apply (eq_div_iff dn).2
      simpa [mul_comm] using hd
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [etaAt,actualEtaQuotient33,Pi.mul_apply,Pi.pow_apply,Pi.smul_apply,
      smul_eq_mul,B,SL_slash_apply,scale_slash,div_pow,eq]
    change _ / discriminant (A • z) * discriminant z = _
    norm_num [_root_.zpow_neg]
    field_simp
  have hb : BoundedAtFilter atImInfty (etaAt N A ^ 24 * discriminant) :=
    iden ▸ (show BoundedAtFilter atImInfty B from scaled_slash_bounded N h A).smul _
  have hq : Q =O[atImInfty] discriminant := by
    obtain ⟨C,hC⟩ := isBigO_iff.mp exp_isBigO_discriminant
    apply IsBigO.of_bound C
    filter_upwards [hC] with z hz
    simpa [Q,Periodic.norm_qParam,Real.norm_of_nonneg] using hz
  exact ((isBigO_refl (etaAt N A ^ 24) atImInfty).mul hq).trans hb

theorem q_width (w : ℕ) (hw : 0 < w) (z : ℍ) :
    Periodic.qParam (w : ℝ) (z : ℂ) ^ w = Q z := by
  simp only [Q,Periodic.qParam,← Complex.exp_nat_mul,Complex.ofReal_natCast,Complex.ofReal_one,div_one]
  congr 1
  have h : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp

/-- Boundedness of q G^p clears a pole of G with t^w. The descended values agree
everywhere on the punctured unit disc, independently of the value assigned at zero. -/
theorem compensate (G : ℍ → ℂ) (j w : ℕ) (hw : 0 < w) (hol : MDiff G)
    (per : Periodic (G ∘ ofComplex) ((w : ℝ) : ℂ))
    (bound : IsBoundedAtImInfty (G ^ (j+1) * Q)) :
    (∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
        H t = t^w * cuspFunction (w : ℝ) G t) ∧
    MeromorphicAt (cuspFunction (w : ℝ) G) 0 := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hQ : MDiff Q := ((Periodic.differentiable_qParam (h := 1) : Differentiable ℂ (Periodic.qParam 1)).mdifferentiable).comp
    UpperHalfPlane.mdifferentiable_coe
  have pQ : Periodic (Q ∘ ofComplex) ((w : ℝ) : ℂ) := by
    apply UpperHalfPlane.periodic_comp_ofComplex
    intro z
    simp only [Q,coe_vadd,Periodic.qParam,Complex.ofReal_natCast,Complex.ofReal_one,div_one,mul_add,Complex.exp_add]
    rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I) (w : ℂ),Complex.exp_nat_mul_two_pi_mul_I,one_mul]
  have bQ : BoundedAtFilter atImInfty Q :=
    (show IsZeroAtImInfty Q from qParam_tendsto_atImInfty zero_lt_one).boundedAtFilter
  have bpow (n : ℕ) : BoundedAtFilter atImInfty (Q ^ n) := by
    induction n with
    | zero => simpa using const_boundedAtFilter (α := ℍ) atImInfty (1 : ℂ)
    | succ n ih => simpa only [pow_succ] using ih.mul bQ
  have b : IsBoundedAtImInfty (Q * G) := by
    have eq : (Q * G)^(j+1) = (G^(j+1) * Q) * Q^j := by ring
    have hb : BoundedAtFilter atImInfty ((Q * G)^(j+1)) :=
      eq ▸ (show BoundedAtFilter atImInfty _ from bound).mul (bpow j)
    change (Q * G) =O[atImInfty] (1 : ℍ → ℝ)
    apply IsBigO.of_pow (n := j+1) (by omega)
    rw [one_pow]
    exact hb
  let H := cuspFunction (w : ℝ) (Q * G)
  have an : AnalyticAt ℂ H 0 :=
    analyticAt_cuspFunction_zero hw' (pQ.mul per) (hQ.mul hol) b
  have ev (t : ℂ) (hb : ‖t‖ < 1) (ht : t ≠ 0) : H t = t^w * cuspFunction (w : ℝ) G t := by
    let z : ℍ := ⟨Periodic.invQParam w t, Periodic.im_invQParam_pos_of_norm_lt_one hw' hb ht⟩
    have ez : Periodic.qParam (w : ℝ) (z : ℂ) = t := Periodic.qParam_right_inv hw'.ne' ht
    have e1 := eq_cuspFunction (f := Q * G) z hw'.ne' (pQ.mul per)
    have e2 := eq_cuspFunction (f := G) z hw'.ne' per
    change H _ = _ at e1
    rw [ez] at e1 e2
    rw [e1,e2,Pi.mul_apply,← q_width w hw z,ez]
  refine ⟨⟨H,an,ev⟩,?_⟩
  have hp : AnalyticAt ℂ (fun t : ℂ => t^w) 0 := analyticAt_id.pow _
  apply (an.meromorphicAt.fun_div hp.meromorphicAt).congr
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
    self_mem_nhdsWithin] with t ht hn
  have h0 : t ≠ 0 := hn
  rw [ev t (mem_ball_zero_iff.mp ht) h0]
  field_simp [pow_ne_zero w h0]

theorem eta_all_scalings (m : ℕ) (hm : 1 < m) (hc : m.Coprime 6) (A : SL(2,ℤ))
    (w : ℕ) (hw : 0 < w) (hp : A * ModularGroup.T ^ (w : ℤ) * A⁻¹ ∈ actualGamma0_44_R3 m) :
    (∀ z : ℍ, cuspFunction (w : ℝ) (etaAt (m^4) A) (Periodic.qParam (w : ℝ) z) = etaAt (m^4) A z) ∧
    (∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
       H t = t^w * cuspFunction (w : ℝ) (etaAt (m^4) A) t) ∧
    MeromorphicAt (cuspFunction (w : ℝ) (etaAt (m^4) A)) 0 := by
  have hN : 0 < m^4 := pow_pos (by omega) 4
  have hd : MDiff (fun z : ℍ => actualEtaQuotient33 (m^4) (z : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    apply (actual_eta_quotient_differentiableOn_39 _ hN).congr
    intro z hz
    simp [ofComplex_apply_of_im_pos hz]
  have hG : MDiff (etaAt (m^4) A) :=
    hd.comp (UpperHalfPlane.mdifferentiable_smul (g := (A : GL (Fin 2) ℝ)) (by simp))
  have per : Periodic (etaAt (m^4) A ∘ ofComplex) ((w : ℝ) : ℂ) := by
    apply UpperHalfPlane.periodic_comp_ofComplex
    intro z
    have e : (A * ModularGroup.T ^ (w : ℤ) * A⁻¹) • (A • z) = A • (ModularGroup.T ^ (w : ℤ) • z) := by simp [mul_smul]
    have ht := Lemma51Invariance.actual_eta_quotient_invariant m hm hc ⟨_,hp⟩ (A • z)
    change actualEtaQuotient33 _ (((A * ModularGroup.T ^ (w : ℤ) * A⁻¹) • (A • z) : ℍ) : ℂ) = _ at ht
    rw [e,UpperHalfPlane.modular_T_zpow_smul] at ht
    simpa only [etaAt, Int.cast_natCast] using ht
  exact ⟨fun z => eq_cuspFunction z (by exact_mod_cast hw.ne') per,
    compensate _ 23 w hw hG per (power_bound (m^4) hN A)⟩

end FinalProof.DiscriminantCuspR8
