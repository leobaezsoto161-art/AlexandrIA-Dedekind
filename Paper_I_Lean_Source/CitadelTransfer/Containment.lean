import Dedekind.PaperI_NonsquareLabels

namespace FinalProof.KuralLevelwise
open Consolidation Consolidation59 Consolidation60 Citadel

private noncomputable def step (q : ℕ) : ℕ := by
  classical
  exact if ∃ m : ℕ, q=m^2 then 24 else 12

private noncomputable def common (q : ℕ) : ℕ := (step q).gcd (q*q-1)

private theorem modulus_cast (q : ℕ) (hq : 2≤q) : ((q*q-1:ℕ):ℤ)=(q:ℤ)^2-1 := by
  have h : 1≤q*q := by have := Nat.mul_le_mul hq hq; omega
  rw [Nat.cast_sub h]; push_cast; ring

private theorem common_step (q : ℕ) : (common q:ℤ) ∣ (step q:ℤ) :=
  Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)

private theorem common_Q (q : ℕ) (hq : 2≤q) : (common q:ℤ) ∣ (q:ℤ)^2-1 := by
  rw [←modulus_cast q hq]
  exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)

private theorem common_24 (q : ℕ) : (common q:ℤ) ∣ 24 := by
  apply (common_step q).trans
  by_cases sq : ∃ m : ℕ, q=m^2 <;> simp [step,sq]

private theorem gamma_of_common (q : ℕ) (x : ℤ) (h : (common q:ℤ) ∣ x) :
    (x:ZMod (q*q-1)) ∈ Gamma q := by
  classical
  let D := step q
  let Q := q*q-1
  have gen : (x:ZMod Q)∈Gamma q ↔ ∃ h:ℤ, (((D:ℤ)*h:ℤ):ZMod Q)=x := by
    by_cases sq : ∃ m : ℕ, q=m^2 <;> simp [Gamma,Gamma24_59,Gamma12,D,step,sq,Q]
  apply gen.mpr
  obtain ⟨v,hh⟩ := h
  refine ⟨D.gcdA Q*v,(ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr ⟨D.gcdB Q*v,?_⟩⟩
  have be := Nat.gcd_eq_gcd_ab D Q
  change x=(D.gcd Q:ℤ)*v at hh
  linear_combination hh + v*be

private theorem common_psi_odd (q A u t : ℕ) (hq : 2≤q) (hu : 0<u) (ht : 0<t)
    (to2 : t%2=1) (to3 : t%3≠0) (det : A*t=q*q*u*u+1) :
    ∃ z:ℤ, psiMatrix24 q A u t=z ∧ (common q:ℤ) ∣ z := by
  have qp : 0<q := by omega
  have qu := Nat.mul_pos qp hu
  obtain ⟨z,hz⟩ := psi_matrix_integral_35 q A u t qp hu ht det
  refine ⟨z,hz,?_⟩
  have sym := phi_transpose_clean_14 A (q*u) (q*u) t qu qu ht
    (show A*t=(q*u)*(q*u)+1 by rw [det]; ring)
  have phase : phiPositive A (q*u) (q*u) t-phiPositive A u (q*q*u) t = -(z:ℚ) := by
    unfold psiMatrix24 at hz; linarith only [sym,hz]
  have main := Lemma51Arithmetic.phase_identity q A u (q*u) t qp qu
    (show A*t=q*u*(q*u)+1 by rw [det]; ring)
  rw [show q*(q*u)=q*q*u by ring,phase] at main
  let J := (J52_R1 t (q*u):ℤ)-(J52_R1 t (q*q*u):ℤ)
  have iEq : (t:ℤ)^2*(-z)=(t:ℤ)*((q:ℤ)-1)*(u+((q*u:ℕ):ℤ))+12*J := by
    dsimp [J]; exact_mod_cast main
  push_cast at iEq
  have jd : (common q:ℤ)∣12*J := by
    apply (common_step q).trans
    by_cases sq : ∃ m : ℕ,q=m^2
    · obtain ⟨m,hm⟩ := sq
      rw [step,ite_eq_left (show ∃ m : ℕ,q=m^2 from ⟨m,hm⟩)]
      change (24:ℤ)∣12*J
      obtain ⟨tu,tq⟩ := coprimalities_24 q A u t det
      have mt : m.Coprime t := Nat.Coprime.of_dvd_left (dvd_pow_self m (by decide : 2≠0))
        (by simpa only [←hm] using tq.symm)
      have par := Lemma51Arithmetic.square_parity t (q*u) m to2
        (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨tq.symm,tu.symm⟩,mt⟩)
      rw [show q*u*m^2=q*q*u by rw [←hm]; ring] at par
      dsimp [J]; omega
    · simp [step,sq]
  have dQ := common_Q q hq
  have dt : (common q:ℤ) ∣ (t:ℤ)^2*z := by
    have e : (t:ℤ)^2*z = -(((q:ℤ)^2-1)*((t:ℤ)*u))+ -(12*J) := by linear_combination -iEq
    rw [e]; exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left dQ _)) (dvd_neg.mpr jd)
  have tab : ∀ i:ZMod 24, i.val%2=1 → i.val%3≠0 → i^2=1 := by decide
  have te := tab (t:ZMod 24) (by rw [ZMod.val_natCast]; omega) (by rw [ZMod.val_natCast]; omega)
  have tD : (24:ℤ)∣(t:ℤ)^2-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by push_cast; rw [te]; ring)
  have cancel := dvd_mul_of_dvd_left ((common_24 q).trans tD) z
  convert dvd_sub dt cancel using 1; ring

/-- Containment (1.5) for every q ≥ 2 and every signed label of (1.3).
Only the phase identity, square-parity theorem, and signed normalization enter. -/
theorem labels_subset (q : ℕ) (hq : 2≤q) : Lambda59 q ⊆ Gamma q := by
  rintro x ⟨r,hr,a,t,ht,div,cp,k,hk⟩
  rw [←hr]
  apply gamma_of_common
  obtain ⟨A,u,ap,up,det,j,shift⟩ := label_normalize_60 q t a ht div cp
  have hqp : 0<q := by omega
  obtain ⟨odd,t3,A3⟩ := diagonal_residues_60 A t (q*u) (by rw [det]; ring)
  have ex : ∃ z:ℤ, psiMatrix24 q A u t=z ∧ (common q:ℤ)∣z := by
    rcases odd with o|o
    · exact common_psi_odd q A u t hq up ht o t3 det
    · have inv : dedekindNat A (q*q*u)=dedekindNat t (q*q*u) := by
        apply dedekindNat_inversion _ _ _ (by positivity)
        rw [det,Nat.add_mod]; simp
      have eq : psiMatrix24 q t u A = psiMatrix24 q A u t := by
        unfold psiMatrix24 phiPositive; rw [inv,add_comm (t:ℚ) (A:ℚ)]
      rw [←eq]
      exact common_psi_odd q t u A hq up ap o A3 (by simpa [mul_comm t A] using det)
  obtain ⟨z,hz,dz⟩ := ex
  have hl := original_kural_label_bridge_23 q A u t ht det
  rw [matrix_weight_paper_weight_24 q A u t hqp up ht det,hz] at hl
  rw [hk] at shift
  have er : (r:ℚ) = -(q:ℚ)*z-((q:ℚ)^2-1)*(k+j) := by linear_combination hl-shift
  have ez : r= -(q:ℤ)*z-((q:ℤ)^2-1)*(k+j) := by exact_mod_cast er
  rw [ez]; exact dvd_sub (dvd_mul_of_dvd_right dz _) (dvd_mul_of_dvd_left (common_Q q hq) _)

end FinalProof.KuralLevelwise
