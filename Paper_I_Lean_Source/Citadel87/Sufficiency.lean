import Citadel87.Conditions
import Citadel87.Cusps

noncomputable section
open Complex Function Matrix UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Real Manifold Topology BigOperators
namespace FinalProof.Batch87
open Concordance91C Newman76H ExactLog

/-- Sufficiency direction of frozen Theorem 1.9, in its certified analytic model. -/
theorem sufficient_i_ii_iii_iv_v (N : ℕ) (hN : 1 < N) (r : ℕ → ℚ)
    (ell : ℂ → ℂ) (hl : IsEtaLog ell)
    (h : CondI N r ∧ CondII N r ∧ CondIII N r ∧ CondIV N r ∧ CondV N r) :
    IsMeromorphicModularFunctionX0 N (genEtaH ell N r) := by
  obtain ⟨e,he,hA,hB,hR,hs⟩ := integer_conditions N r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  obtain ⟨χ,ha,hne,hΓ0,hΓ1,hchar,hclass,hcusp,hprincipal,hinv⟩ :=
    Newman76T.paperI_theorem_1_8 N e 0 hN hA hB (by simpa using hR)
  have heq (z : ℍ) : genEtaH ell N r z = etaQuotient N e (z : ℂ) := by
    simpa only [genEtaH, pow_one] using genEta_pow ell hl N r 1 e
      (fun δ hδ => by simpa only [Nat.cast_one, one_mul] using he δ hδ) (z : ℂ) z.coe_im_pos
  have hdet (A : SL(2,ℤ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have hh := A.property
    simpa only [Matrix.det_fin_two] using hh
  have hact (A : SL(2,ℤ)) (z : ℍ) : ((A • z : ℍ) : ℂ) =
      ((A 0 0 : ℂ) * z + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * z + (A 1 1 : ℂ)) := by
    simpa using UpperHalfPlane.coe_specialLinearGroup_apply A z
  have hInv : ∀ A ∈ Gamma0 N, ∀ z : ℍ, genEtaH ell N r (A • z) = genEtaH ell N r z := by
    intro A hA' z
    rw [heq,heq,hact]
    exact hinv rfl hs _ _ _ _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hA')) (hdet A) _ z.coe_im_pos
  apply X0_of_unit
  refine ⟨⟨N,by omega,gamma_le_gamma0 N⟩,genEtaH_mdiff ell hl N r,genEtaH_ne_zero ell N r,hInv,?_⟩
  intro A
  have hp := scaled_period N (genEtaH ell N r) hInv A
  refine ⟨N,by omega,hp,finite_pole_to_meromorphic N (by omega) _ hp ?_⟩
  obtain ⟨j,H,hH,hj⟩ := hcusp (A 0 0) (A 0 1) (A 1 0) (A 1 1) (hdet A)
  refine ⟨j,H,hH,?_⟩
  intro z
  rw [heq,hact]
  simpa only [Newman76S.slash,neg_zero,zpow_zero,one_mul] using hj (z : ℂ) z.coe_im_pos

end FinalProof.Batch87
