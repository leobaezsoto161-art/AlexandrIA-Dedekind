
import Dedekind.PaperI_Contradiction62A
import Dedekind.PaperI_DiscriminantCusp55_R8

set_option maxHeartbeats 6000000

noncomputable section

namespace FinalProof.Discriminant62B1

open FinalProof
open FinalProof.Contradiction62A
open FinalProof.Fourier61
open FinalProof.Lemma52Canonical
open FinalProof.Lemma53CuspR6
open FinalProof.Lemma53CuspR7
open FinalProof.FunctionalUnitR9
open FinalProof.DiscriminantCuspR8

open Complex Filter Function
open Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane ModularForm
open SlashInvariantForm Asymptotics

open scoped MatrixGroups Topology Manifold
open scoped OnePoint Real

/-- The actual candidate of weight 24.
    Neither a formal series nor a surrogate function. -/
def clearedRoot62 (m : ℕ) (z : ℍ) : ℂ :=
  discriminant z ^ 2 * root61 m z

/-- The level subgroup lies inside the actual
    real embedding of SL(2,Z). -/
theorem level_le_SL62 (m : ℕ) :
    Level62 m ≤ 𝒮ℒ := by

  intro g hg

  obtain ⟨A,hA,rfl⟩ := hg

  exact ⟨A,rfl⟩

/-- Actual weight-12 discriminant transformation,
    extracted from Mathlib's generator theorem. -/
theorem delta_slash_point62
    (A : SL(2,ℤ)) (z : ℍ) :
    discriminant (A • z) *
      denom (A : GL (Fin 2) ℝ) z ^ (-(12 : ℤ)) =
      discriminant z := by

  have h :=
    congrFun
      (slash_action_generators_SL2Z
        discriminant_S_invariant
        discriminant_T_invariant A) z

  rw [SL_slash_apply] at h

  exact h

/-- Exact slash identity for the actual cleared root.

    No character or invariance hypothesis is needed
    at this stage: A is an arbitrary integral
    scaling matrix. -/
theorem cleared_root_slash62
    (m : ℕ) (A : SL(2,ℤ)) :
    (clearedRoot62 m ∣[(24 : ℤ)] A) =
      (fun z : ℍ =>
        discriminant z ^ 2 * scaledRoot m A z) := by

  funext z

  rw [SL_slash_apply]

  have hd := delta_slash_point62 A z

  have hn :=
    denom_ne_zero (A : GL (Fin 2) ℝ) z

  change
    (discriminant (A • z) ^ 2 *
      scaledRoot m A z) *
        denom (A : GL (Fin 2) ℝ) z ^
          (-(24 : ℤ)) =
      discriminant z ^ 2 * scaledRoot m A z

  rw [
    show (-(24 : ℤ)) =
      (-(12 : ℤ)) + (-(12 : ℤ)) by norm_num,
    zpow_add₀ hn
  ]

  calc

    _ =
      (discriminant (A • z) *
        denom (A : GL (Fin 2) ℝ) z ^
          (-(12 : ℤ)))^2 *
        scaledRoot m A z := by ring

    _ = _ := by rw [hd]

/-- The certified R8 bound for the actual root.

    This is a direct use of the already certified
    eta quotient power bound and actual root-square
    identity. -/
theorem scaled_root_power_bound62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6)
    (A : SL(2,ℤ)) :
    IsBoundedAtImInfty
      (scaledRoot m A ^ 48 * Q) := by

  have hpow :
      scaledRoot m A ^ 48 =
        etaAt (m^4) A ^ 24 := by

    funext z

    simp only [
      Pi.pow_apply,
      show 48 = 2*24 by decide,
      pow_mul,
      scaledRoot,
      actual_fixed_root_square_at_scaling_55R6
        m hm hc A z,
      etaAt
    ]

  rw [hpow]

  exact power_bound _
    (pow_pos (by omega) 4) A

/-- A single q factor bounds the actual root
    at every integral scaling.

    This repeats only the short algebraic portion
    of the previously certified compensation proof.
    No new cusp-coordinate argument is required. -/
theorem q_scaled_root_bounded62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6)
    (A : SL(2,ℤ)) :
    IsBoundedAtImInfty
      (Q * scaledRoot m A) := by

  have hQ : IsZeroAtImInfty Q :=
    qParam_tendsto_atImInfty zero_lt_one

  have bQ : BoundedAtFilter atImInfty Q :=
    hQ.boundedAtFilter

  have bpow (n : ℕ) :
      BoundedAtFilter atImInfty (Q^n) := by

    induction n with

    | zero =>

      simpa using
        const_boundedAtFilter
          (α := ℍ) atImInfty (1 : ℂ)

    | succ n ih =>

      simpa only [pow_succ] using ih.mul bQ

  have aux (G : ℍ → ℂ) (j : ℕ)
      (bound : IsBoundedAtImInfty
        (G ^ (j+1) * Q)) :
      IsBoundedAtImInfty (Q * G) := by
    have eq :
        (Q * G)^(j+1) =
          (G^(j+1) * Q) * Q^j := by ring
    have hb :
        BoundedAtFilter atImInfty
          ((Q * G)^(j+1)) :=
      eq ▸ (show BoundedAtFilter atImInfty
        _ from bound).mul (bpow j)
    change (Q * G) =O[atImInfty] (1 : ℍ → ℝ)
    apply IsBigO.of_pow (n := j+1) (by omega)
    rw [one_pow]
    exact hb

  exact aux (scaledRoot m A) 47
    (scaled_root_power_bound62 m hm hc A)

/-- The normalized analytic discriminant product. -/
def deltaProduct62 (z : ℍ) : ℂ :=
  ∏' n : ℕ, (1 - eta_q n z)^24

theorem delta_product_limit62 :
    Tendsto deltaProduct62 atImInfty (𝓝 1) := by

  exact tendsto_atImInfty_tprod_one_sub_eta_q_pow

theorem delta_q_product62 :
    discriminant = Q * deltaProduct62 := by

  funext z

  exact discriminant_eq_q_prod z

/-- Multiplication by one discriminant factor bounds
    the scaled actual root. -/
theorem delta_scaled_root_bounded62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6)
    (A : SL(2,ℤ)) :
    BoundedAtFilter atImInfty
      (discriminant * scaledRoot m A) := by

  have hP :
      BoundedAtFilter atImInfty deltaProduct62 :=
    delta_product_limit62.isBigO_one ℝ

  have hG :
      BoundedAtFilter atImInfty
        (Q * scaledRoot m A) :=
    q_scaled_root_bounded62 m hm hc A

  have h := hG.mul hP

  have eq :
      discriminant * scaledRoot m A =
        (Q * scaledRoot m A) *
          deltaProduct62 := by

    rw [delta_q_product62]

    ring

  rw [eq]

  exact h

/-- A second discriminant factor forces vanishing
    at every integral scaling. -/
theorem delta_squared_root_zero62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6)
    (A : SL(2,ℤ)) :
    IsZeroAtImInfty
      (fun z : ℍ =>
        discriminant z ^ 2 *
          scaledRoot m A z) := by

  have hb :
      (discriminant * scaledRoot m A)
        =O[atImInfty] (1 : ℍ → ℝ) :=
    delta_scaled_root_bounded62 m hm hc A

  have hd :
      Tendsto discriminant atImInfty (𝓝 0) :=
    discriminant_isZeroAtImInfty

  have ho :
      (discriminant *
        (discriminant * scaledRoot m A))
        =O[atImInfty] discriminant := by

    obtain ⟨C,hC⟩ := isBigO_iff.mp hb
    apply IsBigO.of_bound C
    filter_upwards [hC] with z hz

    have hz' :
        ‖discriminant z * scaledRoot m A z‖ ≤ C := by
      simpa only [
        Pi.mul_apply, Pi.one_apply,
        norm_one, mul_one
      ] using hz

    change
      ‖discriminant z *
        (discriminant z * scaledRoot m A z)‖
        ≤ C * ‖discriminant z‖

    calc
      _ = ‖discriminant z‖ *
          ‖discriminant z * scaledRoot m A z‖ :=
        norm_mul _ _
      _ ≤ ‖discriminant z‖ * C :=
        mul_le_mul_of_nonneg_left hz'
          (norm_nonneg _)
      _ = _ := mul_comm _ _

  have ht := ho.trans_tendsto hd

  change
    Tendsto
      (fun z : ℍ =>
        discriminant z ^ 2 *
          scaledRoot m A z)
      atImInfty (𝓝 0)

  convert ht using 1

  funext z

  simp only [Pi.mul_apply]

  ring

/-- The actual weight-24 slash transform vanishes
    at infinity for every integral scaling. -/
theorem cleared_root_zero_at_scaling62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6)
    (A : SL(2,ℤ)) :
    IsZeroAtImInfty
      (clearedRoot62 m ∣[(24 : ℤ)] A) := by

  rw [cleared_root_slash62]

  exact delta_squared_root_zero62
    m hm hc A

/-- The cleared root vanishes at every actual cusp
    of Level62.

    The passage from integral scaling matrices
    to arbitrary cusp representatives uses
    Mathlib's exact cusp theorem. -/
theorem cleared_root_zero_at_cusps62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6)
    {c : OnePoint ℝ}
    (hC : IsCusp c (Level62 m)) :
    c.IsZeroAt (clearedRoot62 m) 24 := by

  have hSL : IsCusp c 𝒮ℒ :=
    hC.mono (level_le_SL62 m)

  rw [OnePoint.isZeroAt_iff_forall_SL2Z hSL]

  intro A hA

  exact cleared_root_zero_at_scaling62
    m hm hc A

/-- The actual root is holomorphic on the upper
    half-plane without assuming its character trivial. -/
theorem root_mdiff62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6) :
    MDiff (root61 m) := by

  have hs :
      scaledRoot m (1 : SL2Z44_R3) =
        root61 m := by

    funext z

    change
      manuscriptRoot54C1 (m^4)
        (((1 : SL2Z44_R3) • z : ℍ) : ℂ) =
      manuscriptRoot54C1 (m^4) (z : ℂ)

    rw [one_smul]

  rw [← hs]

  exact actual_scaled_root_mdiff_55R7
    m hm hc 1

set_option maxHeartbeats 200000 in
theorem cleared_root_mdiff62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6) :
    MDiff (clearedRoot62 m) := by

  have hd : MDiff (discriminant : ℍ → ℂ) :=
    CuspForm.discriminant.holo'

  have hg : MDiff (root61 m) :=
    root_mdiff62 m hm hc

  have hd2 :
      MDiff ((discriminant : ℍ → ℂ)^2) :=
    hd.pow 2

  have hprod :
      MDiff ((discriminant : ℍ → ℂ)^2 * root61 m) :=
    hd2.mul hg

  have heq : clearedRoot62 m =
      (discriminant : ℍ → ℂ)^2 * root61 m := by
    funext z
    rfl

  rw [heq]
  exact hprod

/-- Exact modular invariance of the cleared root
    under the functional modular-unit hypothesis.

    This hypothesis will later be supplied by the
    already certified fixed_root_functional_unit. -/
theorem cleared_root_invariant62
    (m : ℕ)
    (hUnit :
      IsFunctionalModularUnit m
        (manuscriptRoot54C1 (m^4)))
    (A : SL(2,ℤ))
    (hA : A ∈ actualGamma0_44_R3 m) :
    (clearedRoot62 m ∣[(24 : ℤ)] A) =
      clearedRoot62 m := by

  rw [cleared_root_slash62]

  funext z

  have hg :=
    hUnit.2.2.1 ⟨A,hA⟩ z

  change
    scaledRoot m A z =
      root61 m z at hg

  change
    discriminant z ^ 2 * scaledRoot m A z =
      discriminant z ^ 2 * root61 m z

  rw [hg]

/-- The main endpoint: a genuinely bundled Mathlib
    cusp form, not a separate custom predicate.

    No integral Fourier-spanning theorem is invoked. -/
theorem actual_cleared_cusp_form62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6)
    (hUnit :
      IsFunctionalModularUnit m
        (manuscriptRoot54C1 (m^4))) :
    ∃ F : CuspForm (Level62 m) 24,
      (F : ℍ → ℂ) = clearedRoot62 m := by

  let F : CuspForm (Level62 m) 24 := {

    toFun := clearedRoot62 m

    slash_action_eq' := by

      intro g hg

      obtain ⟨A,hA,rfl⟩ := hg

      exact cleared_root_invariant62
        m hUnit A hA

    holo' := cleared_root_mdiff62 m hm hc

    zero_at_cusps' := by

      intro c hC

      exact cleared_root_zero_at_cusps62
        m hm hc hC
  }

  exact ⟨F,rfl⟩

/-- Supply the functional modular-unit hypothesis
    directly from the actual trivial-character
    hypothesis, using the certified R9 construction. -/
theorem actual_cusp_form_given_trivial_character62
    (m : ℕ) (hm : 1 < m)
    (hc : m.Coprime 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    ∃ F : CuspForm (Level62 m) 24,
      (F : ℍ → ℂ) =
        (fun z =>
          discriminant z ^ 2 * root61 m z) := by

  exact actual_cleared_cusp_form62
    m hm hc
    (fixed_root_functional_unit m hm hc hχ)

end FinalProof.Discriminant62B1
