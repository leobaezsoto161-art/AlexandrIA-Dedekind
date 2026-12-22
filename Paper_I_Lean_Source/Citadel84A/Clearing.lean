import TauCeti.NumberTheory.ModularForms.Integral.BoundedDenominators
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic

noncomputable section
open Complex Filter Function Matrix
open Matrix.SpecialLinearGroup UpperHalfPlane ModularForm CongruenceSubgroup
open SlashInvariantForm Asymptotics
open scoped MatrixGroups Topology Manifold BigOperators OnePoint
namespace FinalProof.Batch84A
set_option maxHeartbeats 6000000

/-- Clear all cusp poles of a weight-zero invariant holomorphic function.
The local compensation hypotheses are pointwise in the scaling matrix;
there is NO uniform pole-order hypothesis. Finite index gives uniformity. -/
theorem clear_cusps (Γ : Subgroup SL(2,ℤ)) [Γ.FiniteIndex]
    (f : ℍ → ℂ) (hf : MDiff f)
    (hinv : ∀ A : SL(2,ℤ), A ∈ Γ → ∀ z : ℍ, f (A • z) = f z)
    (hpole : ∀ A : SL(2,ℤ), ∃ j : ℕ,
      BoundedAtFilter atImInfty
        ((discriminant : ℍ → ℂ)^j * (fun z : ℍ => f (A • z)))) :
    ∃ k : ℕ, 0 < k ∧ ∃ F : CuspForm (Γ.map (mapGL ℝ)) (12 * (k : ℤ)),
      (F : ℍ → ℂ) = (discriminant : ℍ → ℂ)^k * f := by
  classical
  let : Fintype (SL(2,ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  choose j hj using hpole
  let J : ℕ := Finset.univ.sup (fun q : SL(2,ℤ) ⧸ Γ => j q.out⁻¹)
  let k : ℕ := J+1
  have hd : Tendsto (discriminant : ℍ → ℂ) atImInfty (𝓝 0) :=
    discriminant_isZeroAtImInfty
  have hb : BoundedAtFilter atImInfty (discriminant : ℍ → ℂ) :=
    hd.isBigO_one ℝ
  have hp (n : ℕ) : BoundedAtFilter atImInfty ((discriminant : ℍ → ℂ)^n) := by
    induction n with
    | zero => simpa using (const_boundedAtFilter (α := ℍ) atImInfty (1 : ℂ))
    | succ n ih => simpa only [pow_succ] using ih.mul hb
  have hall (A : SL(2,ℤ)) : BoundedAtFilter atImInfty
      ((discriminant : ℍ → ℂ)^J * (fun z : ℍ => f (A • z))) := by
    let q : SL(2,ℤ) ⧸ Γ := QuotientGroup.mk A⁻¹
    have hq : QuotientGroup.mk (q.out : SL(2,ℤ)) =
        (QuotientGroup.mk (A⁻¹ : SL(2,ℤ)) : SL(2,ℤ) ⧸ Γ) := Quotient.out_eq q
    have hh : q.out⁻¹ * A⁻¹ ∈ Γ := QuotientGroup.eq.mp hq
    have hm : A * q.out ∈ Γ := by simpa using Γ.inv_mem hh
    have he : (fun z : ℍ => f (A • z)) = (fun z : ℍ => f (q.out⁻¹ • z)) := by
      funext z
      have h := hinv (A * q.out) hm (q.out⁻¹ • z)
      rw [← mul_smul, mul_assoc, mul_inv_cancel, mul_one] at h
      exact h
    have hle : j q.out⁻¹ ≤ J := Finset.le_sup (f := fun q : SL(2,ℤ) ⧸ Γ => j q.out⁻¹) (Finset.mem_univ q)
    have eJ : J = j q.out⁻¹ + (J - j q.out⁻¹) := by omega
    rw [he, eJ, pow_add]
    rw [mul_comm ((discriminant : ℍ → ℂ)^ (j q.out⁻¹)) _, mul_assoc]
    exact (hp (J - j q.out⁻¹)).mul (hj q.out⁻¹)
  have hzero (A : SL(2,ℤ)) : IsZeroAtImInfty
      (fun z : ℍ => discriminant z ^ k * f (A • z)) := by
    let G : ℍ → ℂ := (discriminant : ℍ → ℂ)^J * (fun z : ℍ => f (A • z))
    have hg : BoundedAtFilter atImInfty G := hall A
    have ho : ((discriminant : ℍ → ℂ) * G) =O[atImInfty] (discriminant : ℍ → ℂ) := by
      obtain ⟨C,hC⟩ := isBigO_iff.mp hg
      apply IsBigO.of_bound C
      filter_upwards [hC] with z hz
      have hz' : ‖G z‖ ≤ C := by simpa only [Pi.one_apply, norm_one, mul_one] using hz
      change ‖discriminant z * G z‖ ≤ C * ‖discriminant z‖
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left hz' (norm_nonneg _)
    have ht := ho.trans_tendsto hd
    change Tendsto (fun z : ℍ => discriminant z ^ k * f (A • z)) atImInfty (𝓝 0)
    convert ht using 1
    funext z
    simp only [G,k,Pi.mul_apply,Pi.pow_apply,pow_succ]
    ring
  let g : ℍ → ℂ := (discriminant : ℍ → ℂ)^k * f
  have hslash (A : SL(2,ℤ)) : (g ∣[(12 * (k : ℤ))] A) =
      (fun z : ℍ => discriminant z ^ k * f (A • z)) := by
    funext z
    rw [SL_slash_apply]
    have hδ := congrFun (slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant A) z
    rw [SL_slash_apply] at hδ
    change (discriminant (A • z)^k * f (A • z)) *
      denom (A : GL (Fin 2) ℝ) z ^ (-(12 * (k : ℤ))) = _
    rw [show -(12 * (k : ℤ)) = (-(12 : ℤ)) * (k : ℤ) by ring, _root_.zpow_mul, zpow_natCast]
    calc
      _ = (discriminant (A • z) * denom (A : GL (Fin 2) ℝ) z ^ (-(12 : ℤ)))^k * f (A • z) := by rw [mul_pow]; ring
      _ = _ := by rw [hδ]
  let F : CuspForm (Γ.map (mapGL ℝ)) (12 * (k : ℤ)) := {
    toFun := g
    slash_action_eq' := by
      intro a ha
      obtain ⟨A,hA,rfl⟩ := ha
      change (g ∣[(12 * (k : ℤ))] A) = g
      rw [hslash]
      funext z
      exact congrArg (fun v : ℂ => discriminant z ^ k * v) (hinv A hA z)
    holo' := (CuspForm.discriminant.holo'.pow k).mul hf
    zero_at_cusps' := by
      intro c hc
      have hSL : Γ.map (mapGL ℝ) ≤ 𝒮ℒ := by
        intro a ha
        obtain ⟨A,_,rfl⟩ := ha
        exact ⟨A,rfl⟩
      rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono hSL)]
      intro A _
      rw [hslash]
      exact hzero A }
  exact ⟨k,by dsimp [k]; omega,F,rfl⟩

#print axioms clear_cusps
end FinalProof.Batch84A
