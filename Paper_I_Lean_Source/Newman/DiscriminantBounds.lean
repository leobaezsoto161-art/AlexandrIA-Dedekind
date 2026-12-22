import Newman.CuspProduct
import Mathlib.NumberTheory.ModularForms.Discriminant

open Filter Complex
open scoped Topology
namespace FinalProof.Newman76Q

set_option maxHeartbeats 4000000 in
theorem discriminant_two_sided :
    ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y ≤ z.im →
      (1 / 2 : ℝ) * Real.exp (-2 * Real.pi * z.im) ≤ ‖ModularForm.eta (z : ℂ) ^ 24‖ ∧
      ‖ModularForm.eta (z : ℂ) ^ 24‖ ≤ (3 / 2 : ℝ) * Real.exp (-2 * Real.pi * z.im) := by
  have he := ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.eventually
    (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  have hb : ∀ᶠ z : UpperHalfPlane in UpperHalfPlane.atImInfty,
      (1 / 2 : ℝ) * Real.exp (-2 * Real.pi * z.im) ≤ ‖ModularForm.eta (z : ℂ) ^ 24‖ ∧
      ‖ModularForm.eta (z : ℂ) ^ 24‖ ≤ (3 / 2 : ℝ) * Real.exp (-2 * Real.pi * z.im) := by
    filter_upwards [he] with z hz
    let p : ℂ := ∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24
    have hp : ‖p - 1‖ < (1 / 2 : ℝ) := by
      change p ∈ Metric.ball (1 : ℂ) (1 / 2 : ℝ) at hz
      simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have hl := norm_sub_norm_le (1 : ℂ) p
    have hu := norm_sub_norm_le p (1 : ℂ)
    rw [norm_sub_rev] at hl
    rw [norm_one] at hl hu
    have hlo : (1 / 2 : ℝ) ≤ ‖p‖ := by linarith
    have hhi : ‖p‖ ≤ (3 / 2 : ℝ) := by linarith
    have hq : ‖Function.Periodic.qParam 1 (z : ℂ)‖ = Real.exp (-2 * Real.pi * z.im) := by
      simp [Function.Periodic.qParam, Complex.norm_exp]
    have hd : ‖ModularForm.eta (z : ℂ) ^ 24‖ = Real.exp (-2 * Real.pi * z.im) * ‖p‖ := by
      change ‖ModularForm.discriminant z‖ = _
      rw [ModularForm.discriminant_eq_q_prod, norm_mul, hq]
    rw [hd]
    constructor
    · rw [mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
    · rw [mul_comm (3 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le
  exact (UpperHalfPlane.atImInfty_mem _).mp hb

end FinalProof.Newman76Q
