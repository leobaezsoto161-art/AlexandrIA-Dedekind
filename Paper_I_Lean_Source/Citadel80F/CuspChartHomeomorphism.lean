
import Citadel80E.CuspChartInjectivity

set_option maxHeartbeats 8000000

noncomputable section

open Complex Filter Function Matrix Set Topology
open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Real Topology Manifold

namespace FinalProof.Test80F

open Lemma52Canonical
open Lemma53CuspR6 Lemma53CuspR7
open AllCuspsR8 DiscriminantCuspR8 ModularGroup
open Test80A Test80C Test80D Test80E

/-- The actual quotient projection is continuous. -/
theorem project_continuous (m : ℕ) :
    Continuous (project m) := by

  unfold project

  exact continuous_quotient_mk'

/-- Continuity of the action of an individual
    integral modular transformation. -/
private theorem matrix_action_continuous
    (G : SL(2,ℤ)) :
    Continuous (fun z : UpperHalfPlane => G • z) := by

  let g : GL (Fin 2) ℝ :=
    Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map
        (Int.castRingHom ℝ) G)

  change Continuous
    (fun z : UpperHalfPlane => g • z)

  exact continuous_const_smul g

/-- The actual quotient projection is open.

    Its saturation of an open set is the union
    of its translates under the actual subgroup. -/
theorem project_isOpenMap (m : ℕ) :
    IsOpenMap (project m) := by

  intro U hU

  have hsaturation :
      (project m) ⁻¹' ((project m) '' U) =
        ⋃ γ : actualGamma0_44_R3 m,
          (fun z : UpperHalfPlane =>
            actualGamma0Action_44_R3 m γ z) ⁻¹' U := by

    ext z

    constructor

    · intro hz

      change project m z ∈ (project m) '' U at hz

      obtain ⟨u, hu, he⟩ := hz

      obtain ⟨γ, hγ⟩ :=
        project_eq_actual_orbit m z u he.symm

      apply Set.mem_iUnion.mpr

      refine ⟨γ, ?_⟩

      change
        actualGamma0Action_44_R3 m γ z ∈ U

      rw [hγ]

      exact hu

    · intro hz

      obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hz

      change
        actualGamma0Action_44_R3 m γ z ∈ U at hγ

      change project m z ∈ (project m) '' U

      exact ⟨_, hγ, project_action m γ z⟩

  have hopen :
      IsOpen
        ((project m) ⁻¹' ((project m) '' U)) := by

    rw [hsaturation]

    apply isOpen_iUnion

    intro γ

    apply hU.preimage

    change Continuous
      (fun z : UpperHalfPlane => γ.val • z)

    exact matrix_action_continuous γ.val

  change IsOpen ((project m) '' U)

  exact hopen

/-- The actual high-cusp region. -/
abbrev HighCusp :=
  {z : UpperHalfPlane // 1 < z.im}

/-- Exponential coordinate on the high-cusp region. -/
def highCusp_qParam
    (w : ℕ) (z : HighCusp) : ℂ :=
  Periodic.qParam (w : ℝ)
    (z.val : ℂ)

/-- The actual image of the high cusp under q. -/
abbrev CuspParameterSpace (w : ℕ) :=
  Set.range (highCusp_qParam w)

/-- The actual image of the high cusp in the
    modular quotient. -/
def highCusp_project
    (m : ℕ)
    (A : SL(2,ℤ))
    (z : HighCusp) : OpenCurve m :=
  project m (A • z.val)

/-- The actual quotient-valued cusp neighborhood. -/
abbrev CuspQuotientSpace
    (m : ℕ)
    (A : SL(2,ℤ)) :=
  Set.range (highCusp_project m A)

/-- Exponential coordinate with its exact image type. -/
def qToImage
    (w : ℕ)
    (z : HighCusp) :
    CuspParameterSpace w :=
  ⟨highCusp_qParam w z, ⟨z, rfl⟩⟩

/-- Quotient projection with its exact image type. -/
def projectToImage
    (m : ℕ)
    (A : SL(2,ℤ))
    (z : HighCusp) :
    CuspQuotientSpace m A :=
  ⟨highCusp_project m A z, ⟨z, rfl⟩⟩

/-- Continuity of the actual exponential coordinate. -/
theorem highCusp_qParam_continuous
    (w : ℕ) :
    Continuous (qToImage w) := by

  apply Continuous.subtype_mk

  unfold highCusp_qParam Periodic.qParam

  fun_prop

/-- The image-restricted exponential coordinate
    is surjective by construction. -/
theorem highCusp_qParam_surjective
    (w : ℕ) :
    Function.Surjective (qToImage w) := by

  intro t

  obtain ⟨z, hz⟩ := t.property

  refine ⟨z, ?_⟩

  exact Subtype.ext hz

/-- Continuity of the actual restricted quotient
    projection. -/
theorem highCusp_project_continuous
    (m : ℕ)
    (A : SL(2,ℤ)) :
    Continuous (projectToImage m A) := by

  apply Continuous.subtype_mk

  exact (project_continuous m).comp
    ((matrix_action_continuous A).comp
      continuous_subtype_val)

/-- The restricted quotient projection is surjective. -/
private theorem projectToImage_surjective
    (m : ℕ)
    (A : SL(2,ℤ)) :
    Function.Surjective (projectToImage m A) := by

  intro t

  obtain ⟨z, hz⟩ := t.property

  exact ⟨z, Subtype.ext hz⟩

/-- Both coordinates identify precisely the same
    high-cusp points. This is the direct reuse
    of the certified Test 80-E endpoint. -/
theorem highCusp_qParam_fibers
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w)
    (z₁ z₂ : HighCusp) :
    qToImage w z₁ = qToImage w z₂ ↔
      projectToImage m A z₁ =
        projectToImage m A z₂ := by

  constructor

  · intro h

    apply Subtype.ext

    exact
      (high_cusp_project_eq_iff
        m A w hw z₁.val z₂.val
        z₁.property z₂.property).mpr
          (congrArg Subtype.val h)

  · intro h

    apply Subtype.ext

    exact
      (high_cusp_project_eq_iff
        m A w hw z₁.val z₂.val
        z₁.property z₂.property).mp
          (congrArg Subtype.val h)

/-- The high-cusp inclusion is an open embedding. -/
private theorem highCusp_openEmbedding :
    IsOpenEmbedding
      (fun z : HighCusp => z.val) := by

  have hopen :
      IsOpen {z : UpperHalfPlane | 1 < z.im} :=
    isOpen_lt continuous_const
      UpperHalfPlane.continuous_im

  exact hopen.isOpenEmbedding_subtypeVal

/-- The actual restricted quotient map is open. -/
private theorem projectToImage_isOpenMap
    (m : ℕ)
    (A : SL(2,ℤ)) :
    IsOpenMap (projectToImage m A) := by

  have hA :
      IsOpenMap (fun z : UpperHalfPlane => A • z) := by

    intro U hU

    have he :
        (fun z : UpperHalfPlane => A • z) '' U =
          (fun z : UpperHalfPlane =>
            A⁻¹ • z) ⁻¹' U := by

      ext z

      constructor

      · rintro ⟨x, hx, rfl⟩

        simpa only [Set.mem_preimage,
          inv_smul_smul] using hx

      · intro hz

        exact ⟨A⁻¹ • z, hz,
          smul_inv_smul A z⟩

    rw [he]

    exact hU.preimage
      (matrix_action_continuous A⁻¹)

  have hopen :
      IsOpenMap (highCusp_project m A) :=
    (project_isOpenMap m).comp
      (hA.comp
        highCusp_openEmbedding.isOpenMap)

  intro U hU

  have he :
      projectToImage m A '' U =
        (fun t : CuspQuotientSpace m A =>
          t.val) ⁻¹'
          (highCusp_project m A '' U) := by

    ext t

    constructor

    · rintro ⟨z, hz, rfl⟩

      exact ⟨z, hz, rfl⟩

    · rintro ⟨z, hz, he⟩

      exact ⟨z, hz, Subtype.ext he⟩

  rw [he]

  exact (hopen U hU).preimage
    continuous_subtype_val

/-- The high-cusp exponential map is open,
    as the restriction of a nonconstant
    complex exponential to an open subset. -/
private theorem qToImage_isOpenMap
    (w : ℕ)
    (hw : 0 < w) :
    IsOpenMap (qToImage w) := by

  have hwc : (w : ℂ) ≠ 0 := by
    exact_mod_cast hw.ne'

  let c : ℂ :=
    2 * (Real.pi : ℂ) * Complex.I / (w : ℂ)

  have hc : c ≠ 0 :=
    div_ne_zero Complex.two_pi_I_ne_zero hwc

  have hlinear :
      IsOpenMap (fun z : ℂ => c * z) := by

    intro U hU

    have he :
        (fun z : ℂ => c * z) '' U =
          (fun z : ℂ => c⁻¹ * z) ⁻¹' U := by

      ext z

      constructor

      · rintro ⟨x, hx, rfl⟩

        change c⁻¹ * (c * x) ∈ U

        rw [← mul_assoc, inv_mul_cancel₀ hc,
          one_mul]

        exact hx

      · intro hz

        refine ⟨c⁻¹ * z, hz, ?_⟩

        change c * (c⁻¹ * z) = z

        rw [← mul_assoc, mul_inv_cancel₀ hc,
          one_mul]

    rw [he]

    exact hU.preimage
      (continuous_const.mul continuous_id)

  have hUpper :
      IsOpenMap (fun z : UpperHalfPlane =>
        (z : ℂ)) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap

  have hopen :
      IsOpenMap (highCusp_qParam w) := by

    have h :=
      Complex.isOpenMap_exp.comp
        (hlinear.comp
          (hUpper.comp
            highCusp_openEmbedding.isOpenMap))

    convert h using 1

    funext z

    unfold highCusp_qParam Periodic.qParam c

    simp only [Function.comp_apply,
      Complex.ofReal_natCast]

    congr 1

    ring

  intro U hU

  have he :
      qToImage w '' U =
        (fun t : CuspParameterSpace w =>
          t.val) ⁻¹'
          (highCusp_qParam w '' U) := by

    ext t

    constructor

    · rintro ⟨z, hz, rfl⟩

      exact ⟨z, hz, rfl⟩

    · rintro ⟨z, hz, he⟩

      exact ⟨z, hz, Subtype.ext he⟩

  rw [he]

  exact (hopen U hU).preimage
    continuous_subtype_val

/-- The induced coordinate equivalence.

    Both functions are defined through the actual
    high-cusp fibers, not abstract surrogate spaces. -/
def cuspChartEquiv
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w) :
    CuspParameterSpace w ≃
      CuspQuotientSpace m A where

  toFun := fun t =>
    projectToImage m A
      (Classical.choose
        (highCusp_qParam_surjective w t))

  invFun := fun t =>
    qToImage w
      (Classical.choose
        (projectToImage_surjective m A t))

  left_inv := by

    intro t

    let z :=
      Classical.choose
        (highCusp_qParam_surjective w t)

    have hz :
        qToImage w z = t :=
      Classical.choose_spec
        (highCusp_qParam_surjective w t)

    let z' :=
      Classical.choose
        (projectToImage_surjective m A
          (projectToImage m A z))

    have hz' :
        projectToImage m A z' =
          projectToImage m A z :=
      Classical.choose_spec
        (projectToImage_surjective m A
          (projectToImage m A z))

    change qToImage w z' = t

    exact
      ((highCusp_qParam_fibers
        m A w hw z' z).mpr hz').trans hz

  right_inv := by

    intro t

    let z :=
      Classical.choose
        (projectToImage_surjective m A t)

    have hz :
        projectToImage m A z = t :=
      Classical.choose_spec
        (projectToImage_surjective m A t)

    let z' :=
      Classical.choose
        (highCusp_qParam_surjective w
          (qToImage w z))

    have hz' :
        qToImage w z' =
          qToImage w z :=
      Classical.choose_spec
        (highCusp_qParam_surjective w
          (qToImage w z))

    change projectToImage m A z' = t

    exact
      ((highCusp_qParam_fibers
        m A w hw z' z).mp hz').trans hz

/-- The equivalence reconstructs the actual
    quotient projection at every high-cusp point. -/
private theorem cuspChartEquiv_reconstruct
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w)
    (z : HighCusp) :
    cuspChartEquiv m A w hw
      (qToImage w z) =
        projectToImage m A z := by

  change
    projectToImage m A
      (Classical.choose
        (highCusp_qParam_surjective w
          (qToImage w z))) =
      projectToImage m A z

  apply (highCusp_qParam_fibers
    m A w hw _ z).mp

  exact Classical.choose_spec
    (highCusp_qParam_surjective w
      (qToImage w z))

/-- The actual cusp parameterization is a
    homeomorphism of its two exact images. -/
def cuspChartHomeomorphism
    (m : ℕ)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w) :
    CuspParameterSpace w ≃ₜ
      CuspQuotientSpace m A where

  toEquiv := cuspChartEquiv m A w hw

  continuous_toFun := by

    have hquot :
        IsQuotientMap (qToImage w) :=
      (qToImage_isOpenMap w hw.1).isQuotientMap
        (highCusp_qParam_continuous w)
        (highCusp_qParam_surjective w)

    apply hquot.continuous_iff.mpr

    have he :
        cuspChartEquiv m A w hw ∘
          qToImage w =
        projectToImage m A := by

      funext z

      exact cuspChartEquiv_reconstruct
        m A w hw z

    change Continuous
      (cuspChartEquiv m A w hw ∘ qToImage w)

    rw [he]

    exact highCusp_project_continuous m A

  continuous_invFun := by

    have hquot :
        IsQuotientMap (projectToImage m A) :=
      (projectToImage_isOpenMap m A).isQuotientMap
        (highCusp_project_continuous m A)
        (projectToImage_surjective m A)

    apply hquot.continuous_iff.mpr

    have he :
        (cuspChartEquiv m A w hw).symm ∘
          projectToImage m A =
        qToImage w := by

      funext z

      change
        (cuspChartEquiv m A w hw).symm
          (projectToImage m A z) =
            qToImage w z

      rw [← cuspChartEquiv_reconstruct
        m A w hw z]

      exact Equiv.symm_apply_apply _ _

    change Continuous
      ((cuspChartEquiv m A w hw).symm ∘
        projectToImage m A)

    rw [he]

    exact highCusp_qParam_continuous w

/-- Actual homeomorphic cusp coordinate,
    together with the exact meromorphic pullback.

    The parameter space is the actual image of q
    on Im(z)>1. Its explicit radius identification
    can be certified separately if still needed. -/
theorem paperI_lemma_5_3_cusp_homeomorphism
    (m : ℕ)
    (hm : 1 < m)
    (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1)
    (A : SL(2,ℤ))
    (w : ℕ)
    (hw : IsCuspWidth m A w) :
    ∃ F : CuspParameterSpace w ≃ₜ
        CuspQuotientSpace m A,
      (∀ z : HighCusp,
        F (qToImage w z) =
          projectToImage m A z) ∧
      MeromorphicAt (rootCusp m A w) 0 ∧
      (∀ t : CuspParameterSpace w,
        descendedRoot m hm hc hχ
          (F t).val =
            rootCusp m A w t.val) := by

  refine ⟨cuspChartHomeomorphism m A w hw,
    ?_, ?_, ?_⟩

  · intro z

    exact cuspChartEquiv_reconstruct
      m A w hw z

  · exact
      (root_at_primitive_width
        m hm hc hχ A w hw).2.1

  · intro t

    obtain ⟨z, hz⟩ :=
      highCusp_qParam_surjective w t

    rw [← hz]

    change
      descendedRoot m hm hc hχ
        ((cuspChartEquiv m A w hw)
          (qToImage w z)).val =
        rootCusp m A w
          (highCusp_qParam w z)

    rw [cuspChartEquiv_reconstruct]

    change
      descendedRoot m hm hc hχ
        (project m (A • z.val)) =
        rootCusp m A w
          (Periodic.qParam (w : ℝ)
            (z.val : ℂ))

    rw [root_reconstruct]

    exact
      (actual_root_cusp_reconstruct_55R7
        m hm hc hχ A w hw z.val).symm

#print axioms project_continuous
#print axioms project_isOpenMap
#print axioms highCusp_qParam_continuous
#print axioms highCusp_qParam_surjective
#print axioms highCusp_project_continuous
#print axioms highCusp_qParam_fibers
#print axioms cuspChartHomeomorphism
#print axioms paperI_lemma_5_3_cusp_homeomorphism

end FinalProof.Test80F
