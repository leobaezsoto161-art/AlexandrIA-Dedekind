import Dedekind.EtaAnalyticGate31_R1

set_option maxHeartbeats 2000000

namespace FinalProof

/-!
TEST 32 — THE INTEGRAL FOURIER-SHIFT BRIDGE.

The analytic eta root has leading factor q^h, where
h = (N-1)/48 is an integer for N=m^4, gcd(m,6)=1.

This module proves, for ANY natural h, that multiplying a
rational power series by X^h preserves AND reflects the
bounded-denominator property. Hence the actual series
X^h * etaRoot30 N is necessarily unbounded-denominator.

The last theorem still has EXPLICIT analytic hypotheses:
  (i)  trivial eta character => modular unit at level N;
  (ii) that modular unit has a rational q-expansion equal to
       the formal series X^h * etaRoot30 N;
  (iii) Streng/Kubert-Lang yields bounded denominators.
Neither eta modularity nor Streng is proved in this module.
This module does not claim universal coverage.
-/

/-- Rational q-series representing the proposed analytic
    eta root after multiplication by an integral q-power. -/
noncomputable def etaQexp32 (N h : ℕ) : PowerSeries ℚ :=
  (PowerSeries.X : PowerSeries ℚ)^h * etaRoot30 N

/-- The coefficient of degree n+h is exactly the nth
    coefficient of the normalized formal eta root. -/
theorem eta_qexp_coeff_32 (N h n : ℕ) :
    PowerSeries.coeff (n+h) (etaQexp32 N h) =
      PowerSeries.coeff n (etaRoot30 N) := by
  exact PowerSeries.coeff_X_pow_mul (etaRoot30 N) h n

/-- The shifted square is precisely the expected q-power times
    the integral Euler series. This is a formal identity, not the
    analytic eta-function q-expansion theorem. -/
theorem eta_qexp_square_32 (N h : ℕ) (hN : 1 < N) :
    etaQexp32 N h * etaQexp32 N h =
      (PowerSeries.X : PowerSeries ℚ)^(h+h) *
        liftRat26 (etaDiagonal28 N) := by
  unfold etaQexp32
  rw [pow_add]
  rw [← etaRoot30_square N hN]
  ring

/-- The fractional coefficient survives at degree h+1. -/
theorem eta_qexp_half_coeff_32 (N h : ℕ) (hN : 1 < N) :
    PowerSeries.coeff (1+h) (etaQexp32 N h) = (1:ℚ)/2 := by
  calc
    PowerSeries.coeff (1+h) (etaQexp32 N h) =
        PowerSeries.coeff 1 (etaRoot30 N) :=
      eta_qexp_coeff_32 N h 1
    _ = (1:ℚ)/2 := etaRoot30_first_coefficient N hN

/-- If a series has uniformly bounded denominators, then
    so does any integral q-power shift of that series. -/
theorem bounded_shift_forward_32 (h : ℕ) (F : PowerSeries ℚ)
    (hBound : BoundedDenominators26 F) :
    BoundedDenominators26
      ((PowerSeries.X : PowerSeries ℚ)^h * F) := by
  obtain ⟨D, hD, A, hA⟩ := hBound
  refine ⟨D, hD, (PowerSeries.X : PowerSeries ℤ)^h * A, ?_⟩
  calc
    liftRat26 ((PowerSeries.X : PowerSeries ℤ)^h * A) =
        (PowerSeries.X : PowerSeries ℚ)^h * liftRat26 A := by
      simp [liftRat26]
    _ = (D : PowerSeries ℚ) *
          ((PowerSeries.X : PowerSeries ℚ)^h * F) := by
      rw [hA]
      ring

/-- A bounded denominator for q^h F necessarily clears
    the denominators of F itself: coefficient extraction
    undoes the integer shift without division by q. -/
theorem bounded_shift_backward_32 (h : ℕ) (F : PowerSeries ℚ)
    (hBound : BoundedDenominators26
      ((PowerSeries.X : PowerSeries ℚ)^h * F)) :
    BoundedDenominators26 F := by
  obtain ⟨D, hD, A, hA⟩ := hBound
  let B : PowerSeries ℤ :=
    PowerSeries.mk (fun n => PowerSeries.coeff (n+h) A)
  refine ⟨D, hD, B, ?_⟩
  have hShift : liftRat26 A =
      (PowerSeries.X : PowerSeries ℚ)^h *
      ((D : PowerSeries ℚ) * F) := by
    calc
      liftRat26 A = (D : PowerSeries ℚ) *
          ((PowerSeries.X : PowerSeries ℚ)^h * F) := hA
      _ = (PowerSeries.X : PowerSeries ℚ)^h *
          ((D : PowerSeries ℚ) * F) := by ring
  apply PowerSeries.ext
  intro n
  have hCoeff := congrArg (PowerSeries.coeff (n+h)) hShift
  have hRat : ((PowerSeries.coeff (n+h) A : ℤ) : ℚ) =
      PowerSeries.coeff n ((D : PowerSeries ℚ) * F) := by
    calc
      ((PowerSeries.coeff (n+h) A : ℤ) : ℚ) =
          PowerSeries.coeff (n+h) (liftRat26 A) := by
        simp [liftRat26]
      _ = PowerSeries.coeff (n+h)
          ((PowerSeries.X : PowerSeries ℚ)^h *
           ((D : PowerSeries ℚ) * F)) := hCoeff
      _ = PowerSeries.coeff n ((D : PowerSeries ℚ) * F) :=
        PowerSeries.coeff_X_pow_mul
          ((D : PowerSeries ℚ) * F) h n
  simpa [B, liftRat26] using hRat

/-- The integer shift is an EXACT EQUIVALENCE of the
    bounded-denominator property. -/
theorem bounded_shift_iff_32 (h : ℕ) (F : PowerSeries ℚ) :
    BoundedDenominators26
      ((PowerSeries.X : PowerSeries ℚ)^h * F) ↔
    BoundedDenominators26 F := by
  constructor
  · exact bounded_shift_backward_32 h F
  · exact bounded_shift_forward_32 h F

/-- Unconditional consequence for the actual explicitly
    constructed formal eta root (Test 30-R1). -/
theorem eta_qexp_unbounded_32 (N h : ℕ) (hN : 1 < N) :
    ¬ BoundedDenominators26 (etaQexp32 N h) := by
  intro hb
  have hRoot : BoundedDenominators26 (etaRoot30 N) :=
    bounded_shift_backward_32 h (etaRoot30 N) hb
  exact (etaRoot30_unbounded_denominators N hN) hRoot

/-- Exact location of remaining ANALYTIC dependencies.
    The two implications below are PREMISES.
    No claim is made that Lean has formalized their content.
    hDescent: trivial character => eta is a modular unit.
    hStreng: modular unit plus rational q-expansion =>
             bounded denominators of etaQexp32 N h.
    The integer Fourier-shift step is no longer a premise. -/
theorem eta_character_nontrivial_from_analytic_gates_32
    (N h : ℕ) (hN : 1 < N)
    (trivialCharacter modularUnit : Prop)
    (hDescent : trivialCharacter → modularUnit)
    (hStreng : modularUnit →
      BoundedDenominators26 (etaQexp32 N h)) :
    ¬ trivialCharacter := by
  intro ht
  exact (eta_qexp_unbounded_32 N h hN)
    (hStreng (hDescent ht))

#print axioms FinalProof.eta_qexp_coeff_32
#print axioms FinalProof.eta_qexp_square_32
#print axioms FinalProof.eta_qexp_half_coeff_32
#print axioms FinalProof.bounded_shift_forward_32
#print axioms FinalProof.bounded_shift_backward_32
#print axioms FinalProof.bounded_shift_iff_32
#print axioms FinalProof.eta_qexp_unbounded_32
#print axioms FinalProof.eta_character_nontrivial_from_analytic_gates_32

#check FinalProof.eta_qexp_unbounded_32
#check FinalProof.eta_character_nontrivial_from_analytic_gates_32

end FinalProof
