import Dedekind.PaperI_UniversalLabelReduction

namespace FinalProof.CitadelEven
open FinalProof Consolidation Consolidation59 Consolidation60 Citadel

/-! ## Generic residue sets -/

def GZ (n : ℕ) (c : ℤ) : Set (ZMod n) := {x | ∃ s : ℤ, ((c * s : ℤ) : ZMod n) = x}

theorem GZ12 (n : ℕ) (m : ℤ)
    (h : ((m : ZMod n) + (m : ZMod n)) * ((m : ZMod n) + (m : ZMod n)) = 1) :
    GZ n 12 = GZ n 3 := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨4 * s, by push_cast; ring⟩
  · rintro ⟨y, rfl⟩
    refine ⟨m^2 * y, ?_⟩
    push_cast
    linear_combination (3 * (y : ZMod n)) * h

theorem GZ24 (n : ℕ) (m : ℤ)
    (h : ((m : ZMod n) + (m : ZMod n)) * ((m : ZMod n) + (m : ZMod n)) = 1) :
    GZ n 24 = GZ n 3 := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨8 * s, by push_cast; ring⟩
  · rintro ⟨y, rfl⟩
    refine ⟨2 * m^4 * y, ?_⟩
    push_cast
    linear_combination (3 * (y : ZMod n) * (4 * (m : ZMod n)^2 + 1)) * h

theorem qq_one (q : ℕ) (hq : 1 ≤ q) : ((q : ZMod (q*q-1)) * q) = 1 := by
  have h : ((q*q-1 : ℕ) : ZMod (q*q-1)) = 0 := ZMod.natCast_self _
  have hqq : 1 ≤ q*q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [Nat.cast_sub hqq] at h
  push_cast at h
  linear_combination h

theorem exists_pos_rep (Q : ℕ) (hQ : 0 < Q) (x : ZMod Q) :
    ∃ n : ℕ, ((n + 1 : ℕ) : ZMod Q) = x := by
  have : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x.val + Q = n + 1 := ⟨x.val + Q - 1, by omega⟩
  refine ⟨n, ?_⟩
  have h1 : ((n + 1 : ℕ) : ZMod Q) = ((x.val + Q : ℕ) : ZMod Q) := by rw [hn]
  rw [h1]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

/-! ## Mod 3 core -/

theorem mod3_core (T Z X U Jd Je : ZMod 3) (hT : T ≠ 0) (hX : X ≠ 0)
    (h : T^2 * (-2 * Z) = T * (X * X - 1) * (U + U) + 12 * (Jd - Je)) : Z = 0 := by
  have hX1 : X * X = 1 := by
    have : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide
    exact this X hX
  have hT1 : T^2 = 1 := by
    have : ∀ x : ZMod 3, x ≠ 0 → x^2 = 1 := by decide
    exact this T hT
  have h12 : (12 : ZMod 3) = 0 := by decide
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination h + (2 * T * U) * hX1 + (Jd - Je) * h12 + Z * h3 + (2 * Z) * hT1

/-! ## Label at a = q*u -/

theorem label59_qu (q u t : ℕ) :
    label59 q ((q * u : ℕ) : ℤ) t = originalKuralLabel23 q u t := by
  unfold label59 originalKuralLabel23
  have h : (((q * u : ℕ) : ℤ) * (q : ℤ)) = ((q * q * u : ℕ) : ℤ) := by push_cast; ring
  rw [h, dedekindZ_nat_agrees]
  push_cast
  ring

/-! ## Local power argument (copied from the oddness-free part of ConsolidationLemma22) -/

private def bal (q : ℕ) (A : Consolidation.SL) : Prop := A 1 0 = (q : ℤ)^2 * A 0 1

private theorem bal_sandwich (q : ℕ) {A B : Consolidation.SL} (ha : bal q A)
    (hb : bal q B) : bal q (A * B * A) := by
  unfold bal at *
  simp only [entry_mul]
  rw [ha, hb]
  ring

private theorem bal_pow (q : ℕ) {A : Consolidation.SL} (hA : bal q A) (n : ℕ) :
    bal q (A^n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [bal]
  | one => simpa using hA
  | more n hn _ =>
    have eq : A^(n+2) = A * (A^n) * A := by rw [pow_succ, pow_succ' A n]
    rw [eq]
    exact bal_sandwich q hA hn

private theorem positive_pow_succ {A : Consolidation.SL} (ha : Consolidation.Positive A)
    (n : ℕ) : Consolidation.Positive (A^(n+1)) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ]
    exact positive_mul ih ha

private theorem psi_pow_succ {A : Consolidation.SL} (ha : Consolidation.Positive A)
    (n : ℕ) : Consolidation.psi (A^(n+1)) = ((n + 1 : ℕ) : ℚ) * Consolidation.psi A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, (paperI_theorem_1_7 (A^(n+1)) A (positive_pow_succ ha n) ha).2, ih]
    push_cast
    ring

/-! ## The Sophie Germain witness, q = 2(k+1) -/

theorem det_k (q k : ℕ) (hq : q = (k+1) + (k+1)) :
    (2*(k+1)*(k+1) + 2*(k+1) + 1) * (2*k*k + 2*k + 1) = q*q*(k+1)*(k+1) + 1 := by
  subst hq
  ring

theorem key (r t A S : ℚ) (hr : r ≠ 0) (ht : t ≠ 0) (htr : t = 2*r^2 - 2*r + 1)
    (h1 : 12*A + 12*S = r/t + t/r + 1/(r*t) - 3)
    (h2 : 12*S = 1/r + r + 1/r - 3) :
    12*(-A) - ((2*r)^2 - 1)*r/t = -3*r := by
  have hA : 12*(-A) = -(r/t + t/r + 1/(r*t) - 3 - (1/r + r + 1/r - 3)) := by linarith
  rw [hA]
  field_simp [hr, ht] ; rw [htr] ; ring

theorem psi_B (q k : ℕ) (hq : q = (k+1) + (k+1)) :
    psiMatrix24 q (2*(k+1)*(k+1) + 2*(k+1) + 1) (k+1) (2*k*k + 2*k + 1)
      = -3 * (((k+1 : ℕ)) : ℚ) := by
  have hdet := det_k q k hq
  have hq0 : 0 < q := by omega
  have hu : 0 < k + 1 := by omega
  have ht : 0 < 2*k*k + 2*k + 1 := by positivity
  have h1 := matrix_psi_dedekind_24 q (2*(k+1)*(k+1) + 2*(k+1) + 1) (k+1)
    (2*k*k + 2*k + 1) hq0 hu ht hdet
  have h2 := original_kural_dedekind_cancel_23 q (2*(k+1)*(k+1) + 2*(k+1) + 1) (k+1)
    (2*k*k + 2*k + 1) ht hdet
  have hcop : Nat.Coprime (k+1) (2*k*k + 2*k + 1) :=
    (coprimalities_24 q (2*(k+1)*(k+1) + 2*(k+1) + 1) (k+1) (2*k*k + 2*k + 1) hdet).1.symm
  have r1 := paperI_theorem_1_2.1 (k+1) (2*k*k + 2*k + 1) hu ht hcop
  have r2 := paperI_theorem_1_2.1 1 (k+1) one_pos hu (Nat.coprime_one_left _)
  rw [dedekindZ_nat_agrees, dedekindZ_nat_agrees] at r1 r2
  have z0 : dedekindNat (k+1) 1 = 0 := by simp [dedekindNat, sawNat]
  have e : 2*k*k + 2*k + 1 = 1 + (k+1)*(2*k) := by ring
  have sh : dedekindNat (2*k*k + 2*k + 1) (k+1) = dedekindNat 1 (k+1) := by
    have h := dedekindNat_shear_periodic_18 1 (k+1) (2*k)
    rw [← e] at h
    exact h
  rw [z0] at r2
  rw [sh] at r1
  rw [h1]
  have hNq : dedekindNat (q*q*(k+1)) (2*k*k + 2*k + 1)
      = -dedekindNat (k+1) (2*k*k + 2*k + 1) := by linarith
  rw [hNq]
  have hr0 : (((k+1 : ℕ)) : ℚ) ≠ 0 := by positivity
  have ht0 : (((2*k*k + 2*k + 1 : ℕ)) : ℚ) ≠ 0 := by positivity
  have htr : (((2*k*k + 2*k + 1 : ℕ)) : ℚ)
      = 2 * (((k+1 : ℕ)) : ℚ)^2 - 2 * (((k+1 : ℕ)) : ℚ) + 1 := by
    push_cast; ring
  have r2' : 12 * dedekindNat 1 (k+1)
      = 1/(((k+1 : ℕ)) : ℚ) + (((k+1 : ℕ)) : ℚ) + 1/(((k+1 : ℕ)) : ℚ) - 3 := by
    have h := r2
    simp only [Nat.cast_one] at h
    linear_combination h
  have hqQ : (q : ℚ) = 2 * (((k+1 : ℕ)) : ℚ) := by
    rw [hq]; push_cast; ring
  rw [hqQ]
  exact key _ _ _ _ hr0 ht0 htr r1 r2'

noncomputable def Bmat (q k : ℕ) (hq : q = (k+1) + (k+1)) : Consolidation.SL :=
  familyMatrix q (2*(k+1)*(k+1) + 2*(k+1) + 1) (k+1) (2*k*k + 2*k + 1) (det_k q k hq)

theorem Bmat_mem (q k : ℕ) (hq : q = (k+1) + (k+1)) : Bmat q k hq ∈ family q :=
  familyMatrix_mem q (2*(k+1)*(k+1) + 2*(k+1) + 1) (k+1) (2*k*k + 2*k + 1)
    (det_k q k hq) (by omega) (by positivity) (by omega) (by positivity)

theorem psi_Bmat (q k : ℕ) (hq : q = (k+1) + (k+1)) :
    Consolidation.psi (Bmat q k hq) = -3 * (((k+1 : ℕ)) : ℚ) := by
  unfold Bmat
  rw [psi_familyMatrix]
  exact psi_B q k hq

/-! ## Coverage: 3ℤ/Q ⊆ Λ -/

theorem coverage (q : ℕ) (hq2 : 2 ≤ q) (k : ℕ) (hq : q = (k+1) + (k+1)) :
    GZ (q*q-1) 3 ⊆ Lambda59 q := by
  rintro x ⟨y, rfl⟩
  have hqq : 2*2 ≤ q*q := Nat.mul_le_mul hq2 hq2
  have hQpos : 0 < q*q-1 := by omega
  have hq0 : 0 < q := by omega
  have h1 := qq_one q (by omega)
  have hqc : ((q : ℕ) : ZMod (q*q-1))
      = ((k : ZMod (q*q-1)) + 1) + ((k : ZMod (q*q-1)) + 1) := by
    have := congrArg (Nat.cast : ℕ → ZMod (q*q-1)) hq
    push_cast at this
    exact this
  obtain ⟨n, hn⟩ := exists_pos_rep (q*q-1) hQpos ((2*y : ℤ) : ZMod (q*q-1))
  have hmem : (Bmat q k hq)^(n+1) ∈ family q :=
    ⟨positive_pow_succ (Bmat_mem q k hq).1 n, bal_pow q (Bmat_mem q k hq).2 (n+1)⟩
  obtain ⟨D, u, t, hD, hu, ht, hdet, hB⟩ := family_coordinates hmem
  have hpsi : psiMatrix24 q D u t = -3 * (((k+1 : ℕ)) : ℚ) * ((n + 1 : ℕ) : ℚ) := by
    rw [← psi_familyMatrix q D u t hdet, ← hB, psi_pow_succ (Bmat_mem q k hq).1 n,
      psi_Bmat]
    ring
  have hbridge := original_kural_label_bridge_23 q D u t ht hdet
  have hw := matrix_weight_paper_weight_24 q D u t hq0 hu ht hdet
  have hlab : originalKuralLabel23 q u t
      = (((3*q*(k+1)*(n+1) : ℕ) : ℤ) : ℚ) := by
    rw [hbridge, hw, hpsi]
    push_cast
    ring
  refine ⟨(((3*q*(k+1)*(n+1) : ℕ) : ℤ)), ?_, ((q * u : ℕ) : ℤ), t, ht, ?_, ?_, 0, ?_⟩
  · push_cast
    push_cast at hn
    linear_combination (3 * (q : ZMod (q*q-1)) * ((k : ZMod (q*q-1)) + 1)) * hn
      + (3 * (y : ZMod (q*q-1))) * h1
      - (3 * (y : ZMod (q*q-1)) * (q : ZMod (q*q-1))) * hqc
  · exact_mod_cast kural_divisibility_23 q D u t hdet
  · have hc := coprimalities_24 q D u t hdet
    have e : ((q * u : ℕ) : ℤ).natAbs = q * u := Int.natAbs_ofNat' (q * u)
    rw [e]
    exact Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨hc.2.symm, hc.1.symm⟩, hc.2.symm⟩
  · rw [label59_qu, hlab]
    simp

/-! ## Containment: Λ ⊆ 3ℤ/Q (every q ≥ 2) -/

theorem contained (q : ℕ) (hq2 : 2 ≤ q) : Lambda59 q ⊆ GZ (q*q-1) 3 := by
  intro x hx
  obtain ⟨r, hr, a, t, ht, hdiv, hcop, kk, hlabel⟩ := hx
  obtain ⟨D, u, hD, hu, det, j, hshift⟩ := label_normalize_60 q t a ht hdiv hcop
  have hq0 : 0 < q := by omega
  obtain ⟨z, hz⟩ := psi_matrix_integral_35 q D u t hq0 hu ht det
  have hbridge := original_kural_label_bridge_23 q D u t ht det
  have hw := matrix_weight_paper_weight_24 q D u t hq0 hu ht det
  have hlab : originalKuralLabel23 q u t = -(q : ℚ) * (z : ℚ) := by
    rw [hbridge, hw, hz]; ring
  have hrQ : (r : ℚ) = -(q : ℚ) * z - ((q : ℚ)^2 - 1) * ((kk : ℚ) + j) := by
    linear_combination hlab - hshift - hlabel
  have hrZ : r = -(q : ℤ) * z - ((q : ℤ)^2 - 1) * (kk + j) := by exact_mod_cast hrQ
  have h3 : ¬ 3 ∣ q → (3 : ℤ) ∣ z := by
    intro hq3
    have hpi := Lemma51Arithmetic.phase_identity (q*q) D u u t (Nat.mul_pos hq0 hq0) hu det
    have hdet' : D * t = u * (q*q*u) + 1 := by rw [det]; ring
    have tr := phi_transpose_clean_14 D u (q*q*u) t hu (by positivity) ht hdet'
    have e1 : phiPositive D (q*q*u) u t = 6 - phiPositive D u (q*q*u) t := by linarith
    have hP : phiPositive D u (q*q*u) t = (z : ℚ) + 3 := by
      unfold psiMatrix24 at hz; linarith
    rw [e1, hP] at hpi
    have eqZ : (t : ℤ)^2 * (-2 * z)
        = (t : ℤ) * ((q : ℤ) * q - 1) * ((u : ℤ) + u)
          + 12 * ((J52_R1 t u : ℤ) - (J52_R1 t (q*q*u) : ℤ)) := by
      have hQ : (t : ℚ)^2 * (-2 * (z : ℚ))
          = (t : ℚ) * (((q : ℚ) * q) - 1) * ((u : ℚ) + u)
            + 12 * ((J52_R1 t u : ℚ) - (J52_R1 t (q*q*u) : ℚ)) := by
        push_cast at hpi
        linear_combination hpi
      exact_mod_cast hQ
    have hc3 := congrArg (Int.cast : ℤ → ZMod 3) eqZ
    push_cast at hc3
    have hT : (t : ZMod 3) ≠ 0 := by
      intro h0
      have hd3 := congrArg (Nat.cast : ℕ → ZMod 3) det
      push_cast at hd3
      rw [h0, mul_zero] at hd3
      have sq : ∀ w : ZMod 3, w * w + 1 ≠ 0 := by decide
      exact sq ((q : ZMod 3) * (u : ZMod 3)) (by linear_combination -hd3)
    have hX : (q : ZMod 3) ≠ 0 := by
      intro h0
      exact hq3 ((CharP.cast_eq_zero_iff (ZMod 3) 3 q).mp h0)
    have hz3 : (z : ZMod 3) = 0 :=
      mod3_core (t : ZMod 3) (z : ZMod 3) (q : ZMod 3) (u : ZMod 3)
        (J52_R1 t u : ZMod 3) (J52_R1 t (q*q*u) : ZMod 3) hT hX
        (by linear_combination hc3)
    exact_mod_cast (CharP.intCast_eq_zero_iff (ZMod 3) 3 z).mp hz3
  have hex : ∃ s : ℤ, r = 3 * s - ((q : ℤ)^2 - 1) * (kk + j) := by
    by_cases h3q : 3 ∣ q
    · obtain ⟨q', hq'⟩ := h3q
      have hq'Z : (q : ℤ) = 3 * q' := by exact_mod_cast hq'
      exact ⟨-(q' : ℤ) * z, by linear_combination hrZ - z * hq'Z⟩
    · obtain ⟨z', hz'⟩ := h3 h3q
      exact ⟨-(q : ℤ) * z', by linear_combination hrZ - (q : ℤ) * hz'⟩
  obtain ⟨s, hs⟩ := hex
  have h1 := qq_one q (by omega)
  refine ⟨s, ?_⟩
  rw [← hr]
  have h := congrArg (Int.cast : ℤ → ZMod (q*q-1)) hs
  push_cast at h ⊢
  linear_combination (-1 : ZMod (q*q-1)) * h
    + ((kk : ZMod (q*q-1)) + j) * h1

/-! ## The target -/

theorem even_coverage (q : ℕ) (hq : 2 ≤ q) (he : Even q) :
    Lambda59 q = Gamma q := by
  obtain ⟨r, hr⟩ := he
  obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hq' : q = (k+1) + (k+1) := by omega
  have h1 := qq_one q (by omega)
  have hqc : ((q : ℕ) : ZMod (q*q-1))
      = ((k : ZMod (q*q-1)) + 1) + ((k : ZMod (q*q-1)) + 1) := by
    have := congrArg (Nat.cast : ℕ → ZMod (q*q-1)) hq'
    push_cast at this
    exact this
  have hm : ((((k+1 : ℕ) : ℤ) : ZMod (q*q-1)) + (((k+1 : ℕ) : ℤ) : ZMod (q*q-1))) *
      ((((k+1 : ℕ) : ℤ) : ZMod (q*q-1)) + (((k+1 : ℕ) : ℤ) : ZMod (q*q-1))) = 1 := by
    push_cast
    rw [← hqc]
    exact h1
  have h12 : Gamma12 q = GZ (q*q-1) 3 := by
    have : Gamma12 q = GZ (q*q-1) 12 := rfl
    rw [this]
    exact GZ12 _ ((k+1 : ℕ) : ℤ) hm
  have h24 : Gamma24_59 q = GZ (q*q-1) 3 := by
    have : Gamma24_59 q = GZ (q*q-1) 24 := rfl
    rw [this]
    exact GZ24 _ ((k+1 : ℕ) : ℤ) hm
  have hG : Gamma q = GZ (q*q-1) 3 := by
    by_cases hs : ∃ m : ℕ, q = m^2
    · rw [Gamma, ite_eq_left hs]; exact h24
    · rw [Gamma, ite_eq_right hs]; exact h12
  rw [hG]
  exact Set.Subset.antisymm (contained q hq) (coverage q hq k hq')

end FinalProof.CitadelEven
