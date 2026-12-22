import Dedekind.PaperI_Lemma53CuspBridge55_R6
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Tactic

/-! Test 55-R7, Paper I V2, Lemma 5.3. Actual Mathlib cusp coordinates.
The eta-quotient meromorphy input is explicit: this is not the complete
manuscript theorem until the eta-quotient input and global modular-curve assembly are discharged. -/

open Filter Topology Function
open scoped Manifold MatrixGroups
set_option maxHeartbeats 2000000

namespace FinalProof.Lemma53CuspR7
open FinalProof Lemma53CuspR6

noncomputable def scaledRoot (m : ℕ) (A : SL2Z44_R3) (z : UpperHalfPlane) : ℂ :=
  Lemma52Canonical.manuscriptRoot54C1 (m ^ 4) ((A • z : UpperHalfPlane) : ℂ)

noncomputable def scaledEta (m : ℕ) (A : SL2Z44_R3) (z : UpperHalfPlane) : ℂ :=
  actualEtaQuotient33 (m ^ 4) ((A • z : UpperHalfPlane) : ℂ)

noncomputable def rootCusp (m : ℕ) (A : SL2Z44_R3) (w : ℕ) : ℂ → ℂ :=
  UpperHalfPlane.cuspFunction (w : ℝ) (scaledRoot m A)

noncomputable def etaCusp (m : ℕ) (A : SL2Z44_R3) (w : ℕ) : ℂ → ℂ :=
  UpperHalfPlane.cuspFunction (w : ℝ) (scaledEta m A)

/-- The actual stabilizer condition, not assumed periodicity of a function. -/
def IsCuspWidth (m : ℕ) (A : SL2Z44_R3) (w : ℕ) : Prop :=
  0 < w ∧ A * ModularGroup.T ^ (w : ℤ) * A⁻¹ ∈ actualGamma0_44_R3 m ∧
  ∀ k : ℕ, 0 < k → A * ModularGroup.T ^ (k : ℤ) * A⁻¹ ∈ actualGamma0_44_R3 m → w ≤ k

/-- Existence of a primitive positive width at every integral scaling matrix.
Use the full principal congruence subgroup, which is normal, and the
translation T^N which reduces to the identity modulo N. -/
theorem actual_cusp_width_exists_55R7
    (m : ℕ) (hm : 1 < m) (A : SL2Z44_R3) :
    ∃ w : ℕ, IsCuspWidth m A w := by
  classical
  let P : ℕ → Prop := fun k => 0 < k ∧
    A * ModularGroup.T ^ (k : ℤ) * A⁻¹ ∈ actualGamma0_44_R3 m
  have hp : ∃ k : ℕ, P k := by
    have hN : 0 < m ^ 4 := pow_pos (by omega) 4
    have ht : ModularGroup.T ^ ((m ^ 4 : ℕ) : ℤ) ∈ CongruenceSubgroup.Gamma (m ^ 4) := by
      simpa only [Int.natAbs_natCast] using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma
        ((m ^ 4 : ℕ) : ℤ) ((m ^ 4 : ℕ) : ℤ) (dvd_refl _)
    have hc : A * ModularGroup.T ^ ((m ^ 4 : ℕ) : ℤ) * A⁻¹ ∈ CongruenceSubgroup.Gamma (m ^ 4) := by
      exact (CongruenceSubgroup.Gamma_normal (m ^ 4)).conj_mem _ ht A
    refine ⟨m ^ 4, hN, ?_⟩
    exact (actualGamma0_mem_44_R3 m _).mpr
      (CongruenceSubgroup.Gamma_mem.mp hc).2.2.1
  refine ⟨Nat.find hp, (Nat.find_spec hp).1, (Nat.find_spec hp).2, ?_⟩
  intro k hk hmem
  exact Nat.find_min' hp (show P k from ⟨hk, hmem⟩)

/-- The stabilizer of infinity has equal diagonal entries ±1, so it
commutes with every integral translation, including for negative sign. -/
theorem infinity_stabilizer_commutes_T_55R7
    (C : SL2Z44_R3) (hc : C.1 1 0 = 0) (k : ℤ) :
    C * ModularGroup.T ^ k = ModularGroup.T ^ k * C := by
  have hdet := C.det_coe
  have hd : C.1 0 0 * C.1 1 1 = 1 := by
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    exact hdet
  have heq : C.1 0 0 = C.1 1 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> simp [ha, hb]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ModularGroup.coe_T_zpow, hc, heq]; ring

theorem actual_cusp_orbit_periods_eq_55R7
    (m : ℕ) (A B : SL2Z44_R3) (γ : ↥(actualGamma0_44_R3 m))
    (hc : (((γ.val * A)⁻¹ * B : SL2Z44_R3).1 1 0) = 0) (k : ℤ) :
    (B * ModularGroup.T ^ k * B⁻¹ ∈ actualGamma0_44_R3 m) ↔
    (A * ModularGroup.T ^ k * A⁻¹ ∈ actualGamma0_44_R3 m) := by
  let C : SL2Z44_R3 := (γ.val * A)⁻¹ * B
  have hB : B = γ.val * A * C := by dsimp [C]; group
  have hcomm := infinity_stabilizer_commutes_T_55R7 C hc k
  have heq : B * ModularGroup.T ^ k * B⁻¹ =
      γ.val * (A * ModularGroup.T ^ k * A⁻¹) * γ.val⁻¹ := by
    rw [hB]
    calc
      _ = γ.val * A * (C * ModularGroup.T ^ k) * C⁻¹ * A⁻¹ * γ.val⁻¹ := by group
      _ = _ := by rw [hcomm]; group
  rw [heq]
  constructor
  · intro h
    have h' := (actualGamma0_44_R3 m).mul_mem
      ((actualGamma0_44_R3 m).mul_mem ((actualGamma0_44_R3 m).inv_mem γ.property) h) γ.property
    have hx : γ.val⁻¹ * (γ.val * (A * ModularGroup.T ^ k * A⁻¹) * γ.val⁻¹) * γ.val =
        A * ModularGroup.T ^ k * A⁻¹ := by group
    rw [hx] at h'
    exact h'
  · intro h
    exact (actualGamma0_44_R3 m).mul_mem
      ((actualGamma0_44_R3 m).mul_mem γ.property h)
      ((actualGamma0_44_R3 m).inv_mem γ.property)

theorem actual_cusp_orbit_width_eq_55R7
    (m : ℕ) (A B : SL2Z44_R3) (γ : ↥(actualGamma0_44_R3 m))
    (hc : (((γ.val * A)⁻¹ * B : SL2Z44_R3).1 1 0) = 0)
    (u v : ℕ) (hu : IsCuspWidth m A u) (hv : IsCuspWidth m B v) : u = v := by
  apply Nat.le_antisymm
  · exact hu.2.2 v hv.1 ((actual_cusp_orbit_periods_eq_55R7 m A B γ hc (v : ℤ)).mp hv.2.1)
  · exact hv.2.2 u hu.1 ((actual_cusp_orbit_periods_eq_55R7 m A B γ hc (u : ℤ)).mpr hu.2.1)

theorem actual_scaled_root_mdiff_55R7
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6) (A : SL2Z44_R3) :
    MDiff (scaledRoot m A) := by
  let f : UpperHalfPlane → ℂ := fun z => Lemma52Canonical.manuscriptRoot54C1 (m ^ 4) (z : ℂ)
  have hf : MDiff f := by
    intro z
    apply UpperHalfPlane.mdifferentiableAt_iff.mpr
    have hd := (Lemma52Canonical.paper1_lemma_5_2_fixed_root_54C1 m hm hcop).1
    have hd' := (hd (z : ℂ) z.coe_im_pos).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos)
    apply hd'.congr_of_eventuallyEq
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with x hx
    simp [f, UpperHalfPlane.ofComplex_apply_of_im_pos hx]
  have ha : MDiff (fun z : UpperHalfPlane => (A : GL (Fin 2) ℝ) • z) :=
    UpperHalfPlane.mdifferentiable_smul (by simp)
  exact hf.comp ha

theorem actual_scaled_root_periodic_55R7
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (htriv : actualFixedChi55R6 m hm hcop = 1)
    (A : SL2Z44_R3) (w : ℕ)
    (hw : A * ModularGroup.T ^ (w : ℤ) * A⁻¹ ∈ actualGamma0_44_R3 m) :
    Periodic (scaledRoot m A ∘ UpperHalfPlane.ofComplex) ((w : ℝ) : ℂ) := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro z
  simpa only [scaledRoot, UpperHalfPlane.modular_T_zpow_smul, Int.cast_natCast] using
    actual_fixed_root_periodic_at_scaling_55R6 m hm hcop htriv A ModularGroup.T (w : ℤ) hw z

theorem actual_root_cusp_reconstruct_55R7
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (htriv : actualFixedChi55R6 m hm hcop = 1)
    (A : SL2Z44_R3) (w : ℕ) (hw : IsCuspWidth m A w) (z : UpperHalfPlane) :
    rootCusp m A w (Periodic.qParam (w : ℝ) (z : ℂ)) = scaledRoot m A z := by
  have hw0 : (w : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hw.1)
  exact UpperHalfPlane.eq_cuspFunction z hw0
    (by simpa using actual_scaled_root_periodic_55R7 m hm hcop htriv A w hw.2.1)

theorem actual_root_cusp_holomorphic_55R7
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (htriv : actualFixedChi55R6 m hm hcop = 1)
    (A : SL2Z44_R3) (w : ℕ) (hw : IsCuspWidth m A w)
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    DifferentiableAt ℂ (rootCusp m A w) q := by
  have hp : (0 : ℝ) < w := by exact_mod_cast hw.1
  have hper : Periodic (scaledRoot m A ∘ UpperHalfPlane.ofComplex) ((w : ℝ) : ℂ) := by
    simpa using actual_scaled_root_periodic_55R7 m hm hcop htriv A w hw.2.1
  let z : UpperHalfPlane := ⟨Periodic.invQParam (w : ℝ) q,
    Periodic.im_invQParam_pos_of_norm_lt_one hp hq hq0⟩
  have hd := UpperHalfPlane.mdifferentiableAt_iff.mp
    (actual_scaled_root_mdiff_55R7 m hm hcop A z)
  have hd' := hper.differentiableAt_cuspFunction hp.ne' hd
  have hq' : Periodic.qParam (w : ℝ) (z : ℂ) = q :=
    Periodic.qParam_right_inv hp.ne' hq0
  rw [hq'] at hd'
  exact hd'

theorem actual_root_cusp_square_55R7
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (A : SL2Z44_R3) (w : ℕ) (q : ℂ) (hq : q ≠ 0) :
    rootCusp m A w q ^ 2 = etaCusp m A w q := by
  simp only [rootCusp, etaCusp, UpperHalfPlane.cuspFunction,
    Periodic.cuspFunction_eq_of_ne_zero _ _ hq, Function.comp_apply, scaledRoot, scaledEta]
  exact actual_fixed_root_square_at_scaling_55R6 m hm hcop A
    (UpperHalfPlane.ofComplex (Periodic.invQParam (w : ℝ) q))

theorem actual_root_cusp_nonzero_55R7
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (A : SL2Z44_R3) (w : ℕ) (q : ℂ) (hq : q ≠ 0) :
    rootCusp m A w q ≠ 0 := by
  simp only [rootCusp, UpperHalfPlane.cuspFunction,
    Periodic.cuspFunction_eq_of_ne_zero _ _ hq, Function.comp_apply, scaledRoot]
  exact (Lemma52Canonical.paper1_lemma_5_2_fixed_root_54C1 m hm hcop).2.1 _
    (A • UpperHalfPlane.ofComplex (Periodic.invQParam (w : ℝ) q)).coe_im_pos

/-- Directly obtain a genuine MeromorphicAt statement, not merely an extension
of a compensated function. The actual eta germ's meromorphy is the input. -/
theorem actual_root_cusp_meromorphic_55R7
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (htriv : actualFixedChi55R6 m hm hcop = 1)
    (A : SL2Z44_R3) (w : ℕ) (hw : IsCuspWidth m A w)
    (hEta : MeromorphicAt (etaCusp m A w) 0) :
    MeromorphicAt (rootCusp m A w) 0 := by
  let G := rootCusp m A w
  let F := etaCusp m A w
  obtain ⟨r, hr⟩ := hEta
  have ha : AnalyticAt ℂ (fun t : ℂ => t ^ r * F t) 0 := by
    simpa only [F, sub_zero, smul_eq_mul] using hr
  have hp : AnalyticAt ℂ (fun t : ℂ => t ^ r) 0 := by fun_prop
  have ha2 : AnalyticAt ℂ (fun t : ℂ => t ^ (2*r) * F t) 0 := by
    have he : (fun t : ℂ => t ^ (2*r) * F t) = (fun t : ℂ => t^r) * (fun t => t^r * F t) := by
      funext t
      simp only [Pi.mul_apply, two_mul, pow_add, mul_assoc]
    rw [he]
    exact hp.mul ha
  have hc := ha2.continuousAt.norm
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let U := Metric.ball (0 : ℂ) (min δ 1)
  have hU : U ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (lt_min hδ zero_lt_one)
  have hhol : DifferentiableOn ℂ (fun t : ℂ => t ^ r * G t) (U \ {0}) := by
    intro t ht
    have ht0 : t ≠ 0 := by simpa using ht.2
    have ht1 : ‖t‖ < 1 := by
      have ht' : ‖t‖ < min δ 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using ht.1
      exact ht'.trans_le (min_le_right _ _)
    have hd := actual_root_cusp_holomorphic_55R7 m hm hcop htriv A w hw t ht1 ht0
    have hp' : DifferentiableAt ℂ (fun x : ℂ => x ^ r) t := by fun_prop
    exact (hp'.mul hd).differentiableWithinAt
  have hsq : ∀ t ∈ U \ {0}, G t ^ 2 = F t := by
    intro t ht
    exact actual_root_cusp_square_55R7 m hm hcop A w t (by simpa using ht.2)
  have hb : BddAbove ((fun t : ℂ => ‖t ^ (2*r) * F t‖) '' (U \ {0})) := by
    refine ⟨‖(0 : ℂ) ^ (2*r) * F 0‖ + 1, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    have hdist : dist t 0 < δ := by
      have ht' : dist t 0 < min δ 1 := ht.1
      exact ht'.trans_le (min_le_left _ _)
    have h : dist ‖t ^ (2*r) * F t‖ ‖(0 : ℂ) ^ (2*r) * F 0‖ < 1 := by
      exact hbound hdist
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  let E := Function.update (fun t : ℂ => t ^ r * G t) 0
    ((nhdsWithin (0 : ℂ) ({0}ᶜ)).limUnder (fun t : ℂ => t ^ r * G t))
  have hE : AnalyticAt ℂ E 0 :=
    (compensated_root_extends_holomorphically_55R6 G F U r hU hhol hsq hb).analyticAt hU
  apply (hE.meromorphicAt.fun_div hp.meromorphicAt).congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have he : E t = t ^ r * G t := by simp [E, Function.update_of_ne ht0]
  change E t / t ^ r = G t
  rw [he]
  field_simp [pow_ne_zero r ht0]

/-- Actual orbit equation: the matrix fixing infinity may have either sign.
Mathlib's theorem handles BOTH signs, so no positivity convention is assumed. -/
theorem actual_cusp_orbit_translation_55R7
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (htriv : actualFixedChi55R6 m hm hcop = 1)
    (A B : SL2Z44_R3) (γ : ↥(actualGamma0_44_R3 m))
    (hc : (((γ.val * A)⁻¹ * B : SL2Z44_R3).1 1 0) = 0) :
    ∃ k : ℤ, ∀ z : UpperHalfPlane, scaledRoot m B z = scaledRoot m A (ModularGroup.T ^ k • z) := by
  let C : SL2Z44_R3 := (γ.val * A)⁻¹ * B
  obtain ⟨k, hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero (g := C) hc
  refine ⟨k, fun z => ?_⟩
  have hmat : (γ.val * A) * C = B := by dsimp [C]; group
  have hact : B • z = γ.val • (A • (ModularGroup.T ^ k • z)) := by
    calc
      B • z = ((γ.val * A) * C) • z := by rw [hmat]
      _ = γ.val • (A • (C • z)) := by simp only [mul_smul]
      _ = _ := by rw [hk z]
  simp only [scaledRoot, hact]
  simpa [actualGamma0Action_44_R3] using
    actual_fixed_root_invariant_55R6 m hm hcop htriv γ (A • (ModularGroup.T ^ k • z))

/-- The actual cusp-coordinate change on the entire punctured unit disc.
The common width is valid at both matrices by the preceding width theorem. -/
theorem actual_cusp_coordinate_agreement_55R7
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (htriv : actualFixedChi55R6 m hm hcop = 1)
    (A B : SL2Z44_R3) (γ : ↥(actualGamma0_44_R3 m))
    (hc : (((γ.val * A)⁻¹ * B : SL2Z44_R3).1 1 0) = 0)
    (w : ℕ) (hwA : IsCuspWidth m A w) (hwB : IsCuspWidth m B w) :
    ∃ k : ℤ, ∀ q : ℂ, ‖q‖ < 1 → q ≠ 0 →
      rootCusp m B w q = rootCusp m A w (Periodic.qParam (w : ℝ) (k : ℂ) * q) := by
  obtain ⟨k, hk⟩ := actual_cusp_orbit_translation_55R7 m hm hcop htriv A B γ hc
  refine ⟨k, fun q hq hq0 => ?_⟩
  have hp : (0 : ℝ) < w := by exact_mod_cast hwA.1
  let z : UpperHalfPlane := ⟨Periodic.invQParam (w : ℝ) q,
    Periodic.im_invQParam_pos_of_norm_lt_one hp hq hq0⟩
  have hz : Periodic.qParam (w : ℝ) (z : ℂ) = q := Periodic.qParam_right_inv hp.ne' hq0
  have hrot : Periodic.qParam (w : ℝ) ((ModularGroup.T ^ k • z : UpperHalfPlane) : ℂ) =
      Periodic.qParam (w : ℝ) (k : ℂ) * q := by
    rw [← hz, ModularGroup.coe_T_zpow_smul_eq]
    unfold Periodic.qParam
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    rootCusp m B w q = scaledRoot m B z := by
      rw [← hz]; exact actual_root_cusp_reconstruct_55R7 m hm hcop htriv B w hwB z
    _ = scaledRoot m A (ModularGroup.T ^ k • z) := hk z
    _ = rootCusp m A w (Periodic.qParam (w : ℝ) (k : ℂ) * q) := by
      rw [← hrot]
      exact (actual_root_cusp_reconstruct_55R7 m hm hcop htriv A w hwA _).symm

/-- Use the actual projective action on P¹(Q) = OnePoint Q, not a
stipulated coordinate-change equation. Derive the vanishing lower-left
entry, primitive width equality, and equality of punctured cusp germs. -/
theorem actual_projective_cusp_germ_agreement_55R7
    (m : ℕ) (hm : 1 < m) (hcop : Nat.Coprime m 6)
    (htriv : actualFixedChi55R6 m hm hcop = 1)
    (A B : SL2Z44_R3) (γ : ↥(actualGamma0_44_R3 m))
    (horbit : (Matrix.SpecialLinearGroup.mapGL ℚ B) • (OnePoint.infty : OnePoint ℚ) =
      (Matrix.SpecialLinearGroup.mapGL ℚ (γ.val * A)) • (OnePoint.infty : OnePoint ℚ))
    (u v : ℕ) (hu : IsCuspWidth m A u) (hv : IsCuspWidth m B v) :
    u = v ∧ ∃ k : ℤ,
      ‖Periodic.qParam (u : ℝ) (k : ℂ)‖ = 1 ∧
      rootCusp m B v =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun q => rootCusp m A u (Periodic.qParam (u : ℝ) (k : ℂ) * q)) := by
  let φ : SL2Z44_R3 →* GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ
  have hfix : φ ((γ.val * A)⁻¹ * B) • (OnePoint.infty : OnePoint ℚ) = OnePoint.infty := by
    rw [map_mul, map_inv, mul_smul]
    change (φ (γ.val * A))⁻¹ • (φ B • (OnePoint.infty : OnePoint ℚ)) = _
    rw [show φ B • (OnePoint.infty : OnePoint ℚ) = φ (γ.val * A) • OnePoint.infty from horbit,
      inv_smul_smul]
  have hcQ := OnePoint.smul_infty_eq_self_iff.mp hfix
  have hc : (((γ.val * A)⁻¹ * B : SL2Z44_R3).1 1 0) = 0 := by
    change ((((γ.val * A)⁻¹ * B : SL2Z44_R3).1 1 0 : ℤ) : ℚ) = 0 at hcQ
    exact_mod_cast hcQ
  have huv := actual_cusp_orbit_width_eq_55R7 m A B γ hc u v hu hv
  subst v
  refine ⟨rfl, ?_⟩
  obtain ⟨k, hk⟩ := actual_cusp_coordinate_agreement_55R7 m hm hcop htriv A B γ hc u hu hv
  refine ⟨k, ?_, ?_⟩
  · simp [Periodic.norm_qParam]
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one), self_mem_nhdsWithin] with q hq hq0
    exact hk q (by simpa [Metric.mem_ball, dist_zero_right] using hq) hq0

end FinalProof.Lemma53CuspR7
