import TauCeti.NumberTheory.ModularForms.Integral.BoundedDenominators
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import Mathlib.Tactic

noncomputable section
open Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups
namespace FinalProof.Batch85F
set_option maxHeartbeats 4000000

/-- General Fourier transfer, including arbitrary finite Laurent shift.
The equality is between the ACTUAL cusp-form expansion and the regularized
rational expansion, with the actual discriminant multiplier. -/
theorem bounded_of_cleared_expansion_at_period {N : ℕ} [NeZero N] {w : ℤ}
    (d : ℕ) [NeZero d]
    (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) w)
    (H : PowerSeries ℚ) (s k : ℕ)
    (he : (PowerSeries.X : PowerSeries ℂ)^s * qExpansion 1 F =
      (qExpansion (d : ℝ) ModularForm.discriminant)^k *
        PowerSeries.map (Rat.castHom ℂ) H) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ n : ℕ, ∃ a : ℤ,
      (D : ℚ) * H.coeff n = (a : ℚ) := by
  let R := (Rat.castHom ℂ).range
  let Z := (Int.castRingHom ℂ).range
  let Δ := qExpansion (d : ℝ) ModularForm.discriminant
  let Q := qExpansion 1 F
  let Hc := PowerSeries.map (Rat.castHom ℂ) H
  change (PowerSeries.X : PowerSeries ℂ)^s * Q = Δ^k * Hc at he
  have hΔZ (n : ℕ) : Δ.coeff n ∈ Z :=
    TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_mem (N := d) (R := Z) n
  have hΔR (n : ℕ) : Δ.coeff n ∈ R :=
    TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_mem (N := d) (R := R) n
  have hprod : Δ^k * Hc ∈ (PowerSeries.map (Rat.castHom ℂ)).range :=
    mul_mem (pow_mem ((PowerSeries.mem_map_range _).2 hΔR) k) ⟨H,rfl⟩
  have hQ (n : ℕ) : Q.coeff n ∈ R := by
    rw [← PowerSeries.coeff_X_pow_mul Q s n, he]
    exact (PowerSeries.mem_map_range _).1 hprod (n+s)
  obtain ⟨D,hD,hInt⟩ := CuspForm.exists_nsmul_qExpansion_coeff_eq_intCast F (fun n => by
    obtain ⟨r,hr⟩ := hQ n
    exact ⟨r,hr.symm⟩)
  have hDQ (n : ℕ) : (D • Q).coeff n ∈ Z := by
    obtain ⟨a,ha⟩ := hInt n
    change D • Q.coeff n = (a : ℂ) at ha
    refine ⟨a, ?_⟩
    change (a : ℂ) = (D • Q).coeff n
    rw [map_nsmul]
    exact ha.symm
  have hX : (PowerSeries.X : PowerSeries ℂ)^s ∈ (PowerSeries.map (Int.castRingHom ℂ)).range :=
    ⟨(PowerSeries.X : PowerSeries ℤ)^s, by simp⟩
  have hIntProduct : (PowerSeries.X : PowerSeries ℂ)^s * (D • Q) ∈
      (PowerSeries.map (Int.castRingHom ℂ)).range :=
    mul_mem hX ((PowerSeries.mem_map_range _).2 hDQ)
  have hEq : (D • Hc) * Δ^k = (PowerSeries.X : PowerSeries ℂ)^s * (D • Q) := by
    rw [smul_mul_assoc, mul_comm Hc, ← he, mul_smul_comm]
  have cancel (j : ℕ) (hj : ∀ n : ℕ, ((D • Hc) * Δ^j).coeff n ∈ Z) :
      ∀ n : ℕ, (D • Hc).coeff n ∈ Z := by
    induction j with
    | zero => simpa using hj
    | succ j ih =>
      apply ih
      intro n
      apply PowerSeries.coeff_mem_of_coeff_mul_mem (R := Z) (m := d) (D := Δ)
      · intro i hi
        exact TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_of_lt hi
      · exact TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_self (N := d)
      · exact hΔZ
      · intro i
        simpa only [pow_succ,mul_assoc] using hj i
  have hAll := cancel k (fun n => by rw [hEq]; exact (PowerSeries.mem_map_range _).1 hIntProduct n)
  refine ⟨D,hD,?_⟩
  intro n
  obtain ⟨a,ha⟩ := hAll n
  have hC : (D : ℂ) * (H.coeff n : ℂ) = (a : ℂ) := by
    simpa [Hc, PowerSeries.coeff_map,nsmul_eq_mul] using ha.symm
  exact ⟨a, by exact_mod_cast hC⟩

#print axioms bounded_of_cleared_expansion_at_period
end FinalProof.Batch85F
