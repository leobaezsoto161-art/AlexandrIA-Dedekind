import Dedekind.ConsolidationMatrices
import Dedekind.IntegralKuralNormalization

namespace FinalProof.Consolidation

/-- The actual integer matrix M(D,u,t) of (2.2). -/
def familyMatrix (q D u t : ℕ) (h : D*t = q*q*u*u+1) : SL :=
  ⟨!![(D : ℤ), (u : ℤ); ((q*q*u : ℕ) : ℤ), (t : ℤ)], by
    rw [Matrix.det_fin_two_of]
    have H : (D : ℤ)*t = ((q*q*u : ℕ) : ℤ)*u+1 := by exact_mod_cast h
    linarith⟩

theorem familyMatrix_mem (q D u t : ℕ) (h : D*t = q*q*u*u+1)
    (hq : 0 < q) (hD : 0 < D) (hu : 0 < u) (ht : 0 < t) :
    familyMatrix q D u t h ∈ family q := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [familyMatrix] <;> positivity
  · change ((q*q*u : ℕ) : ℤ) = (q : ℤ)^2 * u
    push_cast
    ring

/-- Every member of the intrinsic SL₂ family has the positive coordinates of (2.2). -/
theorem family_coordinates {q : ℕ} {A : SL} (hA : A ∈ family q) :
    ∃ D u t : ℕ, 0 < D ∧ 0 < u ∧ 0 < t ∧
      ∃ h : D*t = q*q*u*u+1, A = familyMatrix q D u t h := by
  let D := (A 0 0).toNat
  let u := (A 0 1).toNat
  let t := (A 1 1).toNat
  have cD : (D : ℤ) = A 0 0 := Int.toNat_of_nonneg (hA.1 0 0).le
  have cu : (u : ℤ) = A 0 1 := Int.toNat_of_nonneg (hA.1 0 1).le
  have ct : (t : ℤ) = A 1 1 := Int.toNat_of_nonneg (hA.1 1 1).le
  have cC : ((q*q*u : ℕ) : ℤ) = A 1 0 := by
    rw [hA.2, ← cu]
    push_cast
    ring
  have det : D*t = q*q*u*u+1 := by
    have h : (D : ℤ)*t = ((q*q*u : ℕ) : ℤ)*u+1 := by
      rw [cD,ct,cC,cu,mul_comm (A 1 0) (A 0 1)]
      exact det_entries A
    exact_mod_cast h
  refine ⟨D,u,t,?_,?_,?_,det,?_⟩
  · have := hA.1 0 0; omega
  · have := hA.1 0 1; omega
  · have := hA.1 1 1; omega
  · apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact cD.symm
    · exact cu.symm
    · exact cC.symm
    · exact ct.symm

theorem psi_familyMatrix (q D u t : ℕ) (h : D*t = q*q*u*u+1) :
    psi (familyMatrix q D u t h) = psiMatrix24 q D u t := by
  change LogRademacher57B.phiSigned57 (D : ℤ) (u : ℤ) ((q*q*u : ℕ) : ℤ) (t : ℤ) - 3 = _
  rw [LogRademacher57B.phi_signed_nat57]
  rfl

theorem weight_familyMatrix (d q D u t : ℕ) (h : D*t = q*q*u*u+1)
    (hq : 0 < q) (hu : 0 < u) (ht : 0 < t) :
    weight d (familyMatrix q D u t h) = (d : ℚ)*paperWeight23 q u t := by
  rw [weight, psi_familyMatrix, matrix_weight_paper_weight_24 q D u t hq hu ht h]
  ring

end FinalProof.Consolidation
