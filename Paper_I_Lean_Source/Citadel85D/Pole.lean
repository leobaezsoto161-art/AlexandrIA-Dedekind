import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.Analysis.Complex.Periodic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic

noncomputable section
open Complex Filter Function Matrix Asymptotics
open UpperHalfPlane ModularForm
open scoped MatrixGroups Topology Manifold
namespace FinalProof.Batch85D
set_option maxHeartbeats 4000000

/-- Genuine meromorphic cusp germs imply the local pole-clearing input of Batch 84-A. -/
theorem pole_from_meromorphic (g : ℍ → ℂ) (w : ℕ) (hw : 0 < w)
    (hper : Periodic (g ∘ ofComplex) (w : ℝ))
    (hm : MeromorphicAt (cuspFunction (w : ℝ) g) 0) :
    ∃ j : ℕ, BoundedAtFilter atImInfty ((discriminant : ℍ → ℂ)^j * g) := by
  obtain ⟨r, hr⟩ := hm
  let t : ℍ → ℂ := fun z => Periodic.qParam (w : ℝ) (z : ℂ)
  let Q : ℍ → ℂ := fun z => Periodic.qParam 1 (z : ℂ)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have ha : AnalyticAt ℂ (fun x : ℂ => x^r * cuspFunction (w : ℝ) g x) 0 := by
    simpa only [sub_zero, smul_eq_mul] using hr
  have ht : Tendsto t atImInfty (𝓝 0) := qParam_tendsto_atImInfty hwR
  have hcomp := ha.continuousAt.tendsto.comp ht
  have he : (fun x : ℂ => x^r * cuspFunction (w : ℝ) g x) ∘ t = t^r * g := by
    funext z
    simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
    rw [show cuspFunction (w : ℝ) g (t z) = g z from eq_cuspFunction z hwR.ne' hper]
  rw [he] at hcomp
  have hb : BoundedAtFilter atImInfty (t^r * g) := hcomp.isBigO_one ℝ
  have htB : BoundedAtFilter atImInfty t := ht.isBigO_one ℝ
  have hpow (n : ℕ) : BoundedAtFilter atImInfty (t^n) := by
    induction n with
    | zero => simpa using (const_boundedAtFilter (α := ℍ) atImInfty (1 : ℂ))
    | succ n ih => simpa only [pow_succ] using ih.mul htB
  have hqt : t^w = Q := by
    funext z
    simp only [Pi.pow_apply, t, Q]
    simpa using (TauCeti.Periodic.qParam_nat_mul_pow (h := (1 : ℝ)) hw.ne' (z : ℂ))
  have hqB : BoundedAtFilter atImInfty (Q^r * g) := by
    have hh : Q^r * g = t^((w-1)*r) * (t^r * g) := by
      have hwEq : w*r = (w-1)*r+r := by
        calc
          w*r = ((w-1)+1)*r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ w)]
          _ = (w-1)*r+r := by simp [Nat.add_mul]
      rw [← hqt, ← pow_mul, hwEq, pow_add, mul_assoc]
    rw [hh]
    exact (hpow _).mul hb
  let R : ℍ → ℂ := fun z => discriminant z / Q z
  have hR : Tendsto R atImInfty (𝓝 1) :=
    TauCeti.ModularForm.tendsto_discriminant_div_qParam_atImInfty
  have hRB : BoundedAtFilter atImInfty R := hR.isBigO_one ℝ
  have hRp (n : ℕ) : BoundedAtFilter atImInfty (R^n) := by
    induction n with
    | zero => simpa using (const_boundedAtFilter (α := ℍ) atImInfty (1 : ℂ))
    | succ n ih => simpa only [pow_succ] using ih.mul hRB
  have hId : (discriminant : ℍ → ℂ)^r * g = R^r * (Q^r * g) := by
    funext z
    simp only [Pi.mul_apply, Pi.pow_apply, R]
    rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (show Q z ≠ 0 from Complex.exp_ne_zero _)]
  refine ⟨r, ?_⟩
  rw [hId]
  exact (hRp r).mul hqB

#print axioms pole_from_meromorphic
end FinalProof.Batch85D
