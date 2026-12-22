import QuotientDescent
import Dedekind.PaperI_FunctionalModularUnit55_R9
import Dedekind.PaperI_ExactEndpoints55_R8
import Citadel80F.CuspChartHomeomorphism

set_option maxHeartbeats 4000000

noncomputable section

open Complex Filter Function Matrix
open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Real Topology Manifold

namespace FinalProof.Test83

open Lemma52Canonical Lemma53CuspR6 Lemma53CuspR7 AllCuspsR8
open FunctionalUnitR9 Test80A Test80F

/-- Cusp representative of an arbitrary function on the actual orbit quotient. -/
def cuspRepresentative (m : ℕ) (F : OpenCurve m → ℂ)
    (A : SL(2,ℤ)) (w : ℕ) : ℂ → ℂ :=
  UpperHalfPlane.cuspFunction (w : ℝ)
    (fun z : UpperHalfPlane => F (project m (A • z)))

/-- Analytic presentation of a meromorphic modular unit on X0(m^4).

The open curve is the actual orbit quotient, not an abstract carrier.
Interior holomorphicity uses the analytic quotient structure, i.e.
holomorphicity of the pullback on the upper half-plane. At each actual
primitive cusp the meromorphic representative must reconstruct the
function, agree with the actual punctured cusp homeomorphism, and
have compatible germs under every change of scaling matrix.

The definition is independent of the manuscript root and character.
It is a presentation of functions, not a construction of a separate
compactified complex manifold. -/
def IsMeromorphicModularUnit (m : ℕ) (F : OpenCurve m → ℂ) : Prop :=
  Continuous F ∧
  DifferentiableOn ℂ
    (fun z : ℂ => F (project m (UpperHalfPlane.ofComplex z))) H40 ∧
  (∀ Q : OpenCurve m, F Q ≠ 0) ∧
  (∀ A : SL(2,ℤ),
    (∃ w : ℕ, IsCuspWidth m A w) ∧
    ∀ w : ℕ, IsCuspWidth m A w →
      MeromorphicAt (cuspRepresentative m F A w) 0 ∧
      (∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
        DifferentiableAt ℂ (cuspRepresentative m F A w) t) ∧
      (∀ z : UpperHalfPlane,
        cuspRepresentative m F A w (Periodic.qParam (w : ℝ) (z : ℂ)) =
          F (project m (A • z))) ∧
      ∃ e : CuspParameterSpace w ≃ₜ CuspQuotientSpace m A,
        (∀ z : HighCusp, e (qToImage w z) = projectToImage m A z) ∧
        ∀ t : CuspParameterSpace w,
          F (e t).val = cuspRepresentative m F A w t.val) ∧
  (∀ (A B : SL(2,ℤ)) (γ : actualGamma0_44_R3 m),
    mapGL ℚ B • (OnePoint.infty : OnePoint ℚ) =
      mapGL ℚ (γ.val * A) • OnePoint.infty →
    ∀ (u v : ℕ), IsCuspWidth m A u → IsCuspWidth m B v →
      u = v ∧ ∃ n : ℤ,
        (Periodic.qParam (u : ℝ) (n : ℂ)) ^ u = 1 ∧
        ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
          cuspRepresentative m F B v t =
            cuspRepresentative m F A u
              (Periodic.qParam (u : ℝ) (n : ℂ) * t))

/-- Paper I V2, Lemma 5.3, in the analytic quotient presentation.
The actual canonical root descends to an actual modular unit.
The proof follows the manuscript's descent and cusp argument, reusing
its certified predecessors rather than deriving a contradiction from
character nontriviality. -/
theorem paperI_lemma_5_3
    (m : ℕ) (hm : 1 < m) (hc : Nat.Coprime m 6)
    (hχ : actualFixedChi55R6 m hm hc = 1) :
    ∃ F : OpenCurve m → ℂ,
      IsMeromorphicModularUnit m F ∧
      ∀ z : UpperHalfPlane,
        F (project m z) = manuscriptRoot54C1 (m ^ 4) (z : ℂ) := by
  refine ⟨descendedRoot m hm hc hχ, ?_, root_reconstruct m hm hc hχ⟩
  unfold IsMeromorphicModularUnit
  refine ⟨root_continuous m hm hc hχ, ?_, root_nonzero m hm hc hχ, ?_, ?_⟩
  · apply (fixed_root_functional_unit m hm hc hχ).1.congr
    intro z hz
    have hzpos : 0 < z.im := hz
    change descendedRoot m hm hc hχ (project m (UpperHalfPlane.ofComplex z)) =
      manuscriptRoot54C1 (m ^ 4) z
    rw [root_reconstruct, UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  · intro A
    refine ⟨actual_cusp_width_exists_55R7 m hm A, ?_⟩
    intro w hw
    obtain ⟨e, he, hmer, hval⟩ :=
      paperI_lemma_5_3_cusp_homeomorphism m hm hc hχ A w hw
    refine ⟨hmer, ?_, ?_, e, he, hval⟩
    · intro t ht ht0
      exact actual_root_cusp_holomorphic_55R7 m hm hc hχ A w hw t ht ht0
    · intro z
      exact actual_root_cusp_reconstruct_55R7 m hm hc hχ A w hw z
  · intro A B γ sameCusp u v hu hv
    obtain ⟨hwidth, n, _, hpower, _, hroot⟩ :=
      R8Acceptance.compatibility m hm hc A B γ sameCusp u v hu hv
    refine ⟨hwidth, n, hpower, ?_⟩
    intro t ht ht0
    exact hroot hχ t ht ht0

#print axioms IsMeromorphicModularUnit
#print axioms paperI_lemma_5_3

end FinalProof.Test83
