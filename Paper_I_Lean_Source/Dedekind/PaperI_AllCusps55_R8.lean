import Dedekind.PaperI_DiscriminantCusp55_R8
import Dedekind.PaperI_Lemma53ActualCusp55_R7

noncomputable section
namespace FinalProof.AllCuspsR8
open Complex Filter Function Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Real Topology Manifold
open Lemma53CuspR6 Lemma53CuspR7 DiscriminantCuspR8 ModularGroup

/-- Test 53 supplies invariance. No square root or character hypothesis occurs. -/
theorem eta_all_cusps (m : ℕ) (hm : 1 < m) (hc : m.Coprime 6) (A : SL(2,ℤ)) :
    ∃ w : ℕ, IsCuspWidth m A w ∧
      (∀ z : ℍ, etaCusp m A w (Periodic.qParam (w : ℝ) z) = scaledEta m A z) ∧
      (∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
        H t = t^w * etaCusp m A w t) ∧ MeromorphicAt (etaCusp m A w) 0 := by
  obtain ⟨w,hw⟩ := actual_cusp_width_exists_55R7 m hm A
  exact ⟨w,hw,eta_all_scalings m hm hc A w hw.1 hw.2.1⟩

/-- The fixed manuscript root has a meromorphic extension with compensation r=w
at every primitive cusp. The paired eta order is twice its finite integral order. -/
theorem root_at_primitive_width (m : ℕ) (hm : 1 < m) (hc : m.Coprime 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) (A : SL(2,ℤ)) (w : ℕ) (hw : IsCuspWidth m A w) :
    (∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
        H t = t^w * rootCusp m A w t) ∧
    MeromorphicAt (rootCusp m A w) 0 ∧ MeromorphicAt (etaCusp m A w) 0 ∧
    ∃ k : ℤ, meromorphicOrderAt (rootCusp m A w) 0 = k ∧
      meromorphicOrderAt (etaCusp m A w) 0 = ((2*k : ℤ) : WithTop ℤ) := by
  have hpow : scaledRoot m A ^ 48 = etaAt (m^4) A ^ 24 := by
    funext z
    simp only [Pi.pow_apply,show 48 = 2*24 by decide,pow_mul,scaledRoot,
      actual_fixed_root_square_at_scaling_55R6 m hm hc A z,etaAt]
  have b : IsBoundedAtImInfty (scaledRoot m A ^ 48 * Q) := by
    rw [hpow]
    exact power_bound _ (pow_pos (by omega) 4) A
  obtain ⟨hol,mer⟩ := compensate (scaledRoot m A) 47 w hw.1
    (actual_scaled_root_mdiff_55R7 m hm hc A)
    (actual_scaled_root_periodic_55R7 m hm hc hχ A w hw.2.1) b
  change MeromorphicAt (rootCusp m A w) 0 at mer
  have he : MeromorphicAt (etaCusp m A w) 0 := (eta_all_scalings m hm hc A w hw.1 hw.2.1).2.2
  have hf : meromorphicOrderAt (rootCusp m A w) 0 ≠ ⊤ := by
    apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero mer).2
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_root_cusp_nonzero_55R7 m hm hc A w t ht
  have eq : etaCusp m A w =ᶠ[𝓝[≠] 0] rootCusp m A w ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (actual_root_cusp_square_55R7 m hm hc A w t ht).symm
  let k := (meromorphicOrderAt (rootCusp m A w) 0).untop₀
  have hk : meromorphicOrderAt (rootCusp m A w) 0 = (k : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hf).symm
  refine ⟨hol,mer,he,k,hk,?_⟩
  rw [meromorphicOrderAt_congr eq, meromorphicOrderAt_pow mer,hk]
  norm_cast

theorem root_all_cusps (m : ℕ) (hm : 1 < m) (hc : m.Coprime 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) (A : SL(2,ℤ)) :
    ∃ w : ℕ, IsCuspWidth m A w ∧ MeromorphicAt (rootCusp m A w) 0 ∧
      ∀ z : ℍ, rootCusp m A w (Periodic.qParam (w : ℝ) z) = scaledRoot m A z := by
  obtain ⟨w,hw⟩ := actual_cusp_width_exists_55R7 m hm A
  exact ⟨w,hw,(root_at_primitive_width m hm hc hχ A w hw).2.1,
    actual_root_cusp_reconstruct_55R7 m hm hc hχ A w hw⟩

private theorem signed_translation (C : SL(2,ℤ)) (hc : C 1 0 = 0) :
    ∃ n : ℤ, C = T ^ n ∨ C = -(T ^ n) := by
  have det := C.det_coe
  replace det : C 0 0 * C 1 1 = 1 := by rw [det_fin_two,hc] at det; lia
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' det with (⟨ha,hd⟩ | ⟨ha,hd⟩)
  · refine ⟨C 0 1, Or.inl ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ha,hc,hd,coe_T_zpow,show (1 : Fin (0+2)) = (1 : Fin 2) from rfl]
  · refine ⟨-(C 0 1), Or.inr ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ha,hc,hd,coe_T_zpow,show (1 : Fin (0+2)) = (1 : Fin 2) from rfl]

/-- For either SL lift the primitive coordinate changes by the *same* w-th root
of unity for the two actual functions. The character is needed only for the root. -/
theorem signed_cusp_compatibility (m : ℕ) (hm : 1 < m) (hc : m.Coprime 6)
    (A B : SL(2,ℤ)) (γ : actualGamma0_44_R3 m)
    (horbit : (mapGL ℚ B) • (OnePoint.infty : OnePoint ℚ) =
      (mapGL ℚ (γ.val * A)) • (OnePoint.infty : OnePoint ℚ))
    (u v : ℕ) (hu : IsCuspWidth m A u) (hv : IsCuspWidth m B v) :
    u = v ∧ ∃ n : ℤ,
      (((γ.val*A)⁻¹*B = T^n) ∨ ((γ.val*A)⁻¹*B = -(T^n))) ∧
      (Periodic.qParam (u : ℝ) (n : ℂ))^u = 1 ∧
      (∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
        etaCusp m B v t = etaCusp m A u (Periodic.qParam (u : ℝ) n * t)) ∧
      (actualFixedChi55R6 m hm hc = 1 → ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
        rootCusp m B v t = rootCusp m A u (Periodic.qParam (u : ℝ) n * t)) := by
  let C := (γ.val*A)⁻¹*B
  have hfix : (mapGL ℚ C) • (OnePoint.infty : OnePoint ℚ) = OnePoint.infty := by
    simp only [C,map_mul,map_inv,mul_smul] at *
    exact (inv_smul_eq_iff.mpr (by simpa [map_mul,mul_smul] using horbit))
  have hzero := OnePoint.smul_infty_eq_self_iff.mp hfix
  change ((C 1 0 : ℤ) : ℚ) = 0 at hzero
  have c0 : C 1 0 = 0 := by exact_mod_cast hzero
  have w := actual_cusp_orbit_width_eq_55R7 m A B γ c0 u v hu hv
  subst v
  obtain ⟨n,hn⟩ := signed_translation C c0
  have act (z : ℍ) : B • z = γ.val • (A • (T^n • z)) := by
    have he : B = (γ.val*A)*C := by dsimp [C]; group
    rw [he,mul_smul,mul_smul]
    rcases hn with h | h
    · rw [h]
    · rw [h,SL_neg_smul]
  have pos : 0 < (u : ℝ) := by exact_mod_cast hu.1
  let e := Periodic.qParam (u : ℝ) (n : ℂ)
  have eu : e ^ u = 1 := by
    have nu : (u : ℂ) ≠ 0 := by exact_mod_cast hu.1.ne'
    simp only [e,Periodic.qParam,Complex.ofReal_natCast,← Complex.exp_nat_mul]
    rw [show (u : ℂ)*(2*(Real.pi : ℂ)*Complex.I*n/u) = n*(2*(Real.pi : ℂ)*Complex.I) by field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I n
  have prep (t : ℂ) (hb : ‖t‖ < 1) (ht : t ≠ 0) :
      ∃ z : ℍ, Periodic.qParam (u : ℝ) z = t ∧ Periodic.qParam (u : ℝ) ((T^n • z : ℍ) : ℂ) = e*t := by
    let z : ℍ := ⟨Periodic.invQParam u t,Periodic.im_invQParam_pos_of_norm_lt_one pos hb ht⟩
    have hz : Periodic.qParam (u : ℝ) (z : ℂ) = t := Periodic.qParam_right_inv pos.ne' ht
    refine ⟨z,hz,?_⟩
    rw [← hz,coe_T_zpow_smul_eq]
    simp only [e,Periodic.qParam,← Complex.exp_add]
    congr 1
    ring
  refine ⟨rfl,n,hn,eu,?_,?_⟩
  · intro t hb ht
    obtain ⟨z,hz,hz'⟩ := prep t hb ht
    have bval := (eta_all_scalings m hm hc B u hv.1 hv.2.1).1 z
    have aval := (eta_all_scalings m hm hc A u hu.1 hu.2.1).1 (T^n • z)
    change etaCusp m B u _ = _ at bval
    change etaCusp m A u _ = _ at aval
    rw [hz] at bval
    rw [hz'] at aval
    rw [bval,aval]
    unfold etaAt
    rw [act]
    exact Lemma51Invariance.actual_eta_quotient_invariant m hm hc γ _
  · intro hχ t hb ht
    obtain ⟨z,hz,hz'⟩ := prep t hb ht
    have bval := actual_root_cusp_reconstruct_55R7 m hm hc hχ B u hv z
    have aval := actual_root_cusp_reconstruct_55R7 m hm hc hχ A u hu (T^n • z)
    rw [hz] at bval
    rw [hz'] at aval
    rw [bval,aval]
    unfold scaledRoot
    rw [act]
    exact actual_fixed_root_invariant_55R6 m hm hc hχ γ _

end FinalProof.AllCuspsR8
