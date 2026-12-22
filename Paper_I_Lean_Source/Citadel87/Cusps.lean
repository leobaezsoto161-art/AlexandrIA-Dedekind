import Concordance91C.GenEtaBridge
import Newman.NewmanTheorem

noncomputable section
open Complex Filter Function Matrix UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Topology Manifold
namespace FinalProof.Batch87
open Concordance91C

/-- Period N at every integral scaling of a Gamma0(N)-invariant function. -/
theorem scaled_period (N : ℕ) (f : ℍ → ℂ)
    (hinv : ∀ B ∈ Gamma0 N, ∀ z : ℍ, f (B • z) = f z)
    (A : SL(2,ℤ)) :
    Periodic ((fun z : ℍ => f (A • z)) ∘ ofComplex) (N : ℝ) := by
  have ht : ModularGroup.T ^ (N : ℤ) ∈ CongruenceSubgroup.Gamma N := by
    simpa only [Int.natAbs_natCast] using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma
      (N : ℤ) (N : ℤ) (dvd_refl _)
  have hc : A * ModularGroup.T ^ (N : ℤ) * A⁻¹ ∈ CongruenceSubgroup.Gamma N := by
    exact (CongruenceSubgroup.Gamma_normal N).conj_mem _ ht A
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro z
  have e : (A * ModularGroup.T ^ (N : ℤ) * A⁻¹) • (A • z) = A • (ModularGroup.T ^ (N : ℤ) • z) := by rw [mul_smul, inv_smul_smul, mul_smul]
  have h := hinv _ (gamma_le_gamma0 N hc) (A • z)
  rw [e, UpperHalfPlane.modular_T_zpow_smul] at h
  simpa only [Int.cast_natCast] using h

/-- Convert the finite pole extension in Theorem 1.8 into its actual cusp germ. -/
theorem finite_pole_to_meromorphic (N : ℕ) (hN : 0 < N) (g : ℍ → ℂ)
    (hp : Periodic (g ∘ ofComplex) (N : ℝ))
    (h : ∃ j : ℕ, ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      ∀ z : ℍ, H (Periodic.qParam (N : ℝ) (z : ℂ)) =
        Periodic.qParam (N : ℝ) (z : ℂ) ^ j * g z) :
    MeromorphicAt (cuspFunction (N : ℝ) g) 0 := by
  obtain ⟨j,H,ha,hH⟩ := h
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp' : AnalyticAt ℂ (fun t : ℂ => t^j) 0 := analyticAt_id.pow _
  apply (ha.meromorphicAt.fun_div hp'.meromorphicAt).congr
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
    self_mem_nhdsWithin] with t ht ht0
  have h0 : t ≠ 0 := ht0
  let z : ℍ := ⟨Periodic.invQParam (N : ℝ) t,
    Periodic.im_invQParam_pos_of_norm_lt_one hn (mem_ball_zero_iff.mp ht) h0⟩
  have ez : Periodic.qParam (N : ℝ) (z : ℂ) = t := Periodic.qParam_right_inv hn.ne' h0
  have e1 := hH z
  have e2 := UpperHalfPlane.eq_cuspFunction (f := g) z hn.ne' hp
  rw [ez] at e1 e2
  rw [e1,e2]
  field_simp [pow_ne_zero j h0]

end FinalProof.Batch87
