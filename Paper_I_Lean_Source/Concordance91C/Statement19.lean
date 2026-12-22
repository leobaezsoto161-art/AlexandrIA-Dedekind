/-
  Formalization of Paper I (AI-assisted development).
  Module: Concordance91C.Statement19

  STATUS: Included in the successful R19 clean-source build. Definitions and target statement.
  Statement correspondence assessed in the AI-assisted review.

  Imports (checkpoint 240): Dedekind.PaperI_ExactLogRademacher57B
  (brings FinalProof.ExactLog.IsEtaLog, L56, eta_log_S_56, and
  FinalProof.LogRademacher57B.log_add_nat57).

  DESIGN DECISIONS (please review):
  D1. Logarithm. The manuscript uses "the canonical holomorphic logarithms of η(δz)".
      The target quantifies over EVERY holomorphic logarithm `ell` of η
      (`ExactLog.IsEtaLog`). Two such logarithms differ by a constant in 2πiℤ;
      the invariance and cusp conditions are unchanged by such a constant, so
      the equivalence for every `ell` implies the equivalence for the canonical
      one. It is therefore at least as strong as the manuscript statement.
      This matches Lemma 5.2's convention (the logarithm is fixed throughout)
      and `manuscriptRoot54C1`, which is built from an arbitrary fixed `ell`.
  D2. Exponents `r : ℕ → ℚ`. Only the values on `N.divisors` enter.
  D3. "Meromorphic modular function on X₀(N)_ℂ" is the conjunction of
      meromorphy on ℍ, Γ₀(N)-invariance, and, at every SL(2,ℤ) cusp
      representative, a periodic germ that is meromorphic at q = 0. The last
      clause is verbatim the `hmer` hypothesis of
      FinalProof.Batch85G.paperI_theorem_1_10_analytic. That makes the
      provisional dependency on Theorem 1.10 a direct application. The bridge
      from Test83.IsMeromorphicModularUnit (Lemma 5.3) goes INTO this predicate;
      see Blueprint §G.
  D4. Condition (v), Πδ^{r_δ} ∈ ℚ², is stated with real powers of positive
      reals, so it is meaningful for rational exponents. When every r_δ is an
      integer it reduces to `IsSquare` in ℚ.
  D5. Conditions (ii) and (iii), "≡ 0 mod 24" for rational sums, are stated
      as "is 24 times an integer".
-/
import Dedekind.PaperI_ExactLogRademacher57B
import Mathlib

noncomputable section

open Complex
open scoped Real MatrixGroups

namespace FinalProof.Concordance91C

open FinalProof.ExactLog

/-- The generalized eta product of Theorem 1.9:
`G_r(z) = exp (∑_{δ ∣ N} r_δ · ell(δ z))`. -/
def genEta (ell : ℂ → ℂ) (N : ℕ) (r : ℕ → ℚ) (z : ℂ) : ℂ :=
  Complex.exp (∑ δ ∈ N.divisors, (r δ : ℂ) * ell ((δ : ℂ) * z))

/-- `G_r` as a function on the upper half-plane. -/
def genEtaH (ell : ℂ → ℂ) (N : ℕ) (r : ℕ → ℚ) : UpperHalfPlane → ℂ :=
  fun z => genEta ell N r (z : ℂ)

/-- A meromorphic modular function on `X₀(N)_ℂ`, in the analytic cusp-germ
presentation shared with Batch 85-G (Theorem 1.10). -/
structure IsMeromorphicModularFunctionX0 (N : ℕ) (f : UpperHalfPlane → ℂ) : Prop where
  interior : ∀ z : ℂ, 0 < z.im → MeromorphicAt (f ∘ UpperHalfPlane.ofComplex) z
  invariant : ∀ B ∈ CongruenceSubgroup.Gamma0 N, ∀ z : UpperHalfPlane, f (B • z) = f z
  cusp : ∀ B : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧
    Function.Periodic ((fun z : UpperHalfPlane => f (B • z)) ∘ UpperHalfPlane.ofComplex)
      (w : ℝ) ∧
    MeromorphicAt (UpperHalfPlane.cuspFunction (w : ℝ)
      (fun z : UpperHalfPlane => f (B • z))) 0

/-- (i) every exponent is an integer. -/
def CondI (N : ℕ) (r : ℕ → ℚ) : Prop :=
  ∀ δ ∈ N.divisors, ∃ k : ℤ, r δ = k

/-- (ii) `∑ δ r_δ ≡ 0 (mod 24)`. -/
def CondII (N : ℕ) (r : ℕ → ℚ) : Prop :=
  ∃ k : ℤ, ∑ δ ∈ N.divisors, (δ : ℚ) * r δ = 24 * k

/-- (iii) `∑ (N/δ) r_δ ≡ 0 (mod 24)`. -/
def CondIII (N : ℕ) (r : ℕ → ℚ) : Prop :=
  ∃ k : ℤ, ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℚ) * r δ = 24 * k

/-- (iv) `∑ r_δ = 0`. -/
def CondIV (N : ℕ) (r : ℕ → ℚ) : Prop :=
  ∑ δ ∈ N.divisors, r δ = 0

/-- (v) `∏ δ^{r_δ}` is the square of a rational number. -/
def CondV (N : ℕ) (r : ℕ → ℚ) : Prop :=
  ∃ q : ℚ, ∏ δ ∈ N.divisors, (δ : ℝ) ^ ((r δ : ℚ) : ℝ) = (q : ℝ) ^ 2

/-- **Target: Theorem 1.9 of frozen Paper I V2** (Curcó-Iranzo, Prop. 3.9). -/
def Theorem19Statement : Prop :=
  ∀ (N : ℕ), 1 < N → ∀ (r : ℕ → ℚ) (ell : ℂ → ℂ), IsEtaLog ell →
    (IsMeromorphicModularFunctionX0 N (genEtaH ell N r) ↔
      (CondI N r ∧ CondII N r ∧ CondIII N r ∧ CondIV N r ∧ CondV N r))

/-- The necessary direction of condition (i), the only part Theorem 5.4 uses. -/
def Theorem19NecessaryI : Prop :=
  ∀ (N : ℕ), 1 < N → ∀ (r : ℕ → ℚ) (ell : ℂ → ℂ), IsEtaLog ell →
    IsMeromorphicModularFunctionX0 N (genEtaH ell N r) → CondI N r

/-- The two matrices used by the necessity proofs of (ii)–(iv). -/
def Tmat : SL(2,ℤ) := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

def Lmat (N : ℕ) : SL(2,ℤ) := ⟨!![1, 0; (N : ℤ), 1], by norm_num [Matrix.det_fin_two_of]⟩

end FinalProof.Concordance91C
