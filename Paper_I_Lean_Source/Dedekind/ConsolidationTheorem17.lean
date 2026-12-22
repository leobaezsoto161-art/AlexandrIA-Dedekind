import Dedekind.ConsolidationMatrices

namespace FinalProof.Consolidation

private theorem positive_entry_cocycle
    (a b c d e f g h : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hx : a*d = b*c+1) (hy : e*h = f*g+1) :
    LogRademacher57B.phiSigned57 (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) =
      LogRademacher57B.phiSigned57 a b c d + LogRademacher57B.phiSigned57 e f g h - 3 := by
  lift a to ℕ using ha.le
  lift b to ℕ using hb.le
  lift c to ℕ using hc.le
  lift d to ℕ using hd.le
  lift e to ℕ using he.le
  lift f to ℕ using hf.le
  lift g to ℕ using hg.le
  lift h to ℕ using hh.le
  simp only [← Nat.cast_mul, ← Nat.cast_add, LogRademacher57B.phi_signed_nat57]
  exact phi_positive_product_law_21 a b c d e f g h
    (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast hd) (by exact_mod_cast hx)
    (by exact_mod_cast he) (by exact_mod_cast hf) (by exact_mod_cast hg) (by exact_mod_cast hh)
    (by exact_mod_cast hy)

/-- Paper I V2, Theorem 1.7, on actual SL₂(ℤ) multiplication. -/
theorem paperI_theorem_1_7 (X Y : SL) (hX : Positive X) (hY : Positive Y) :
    phi (X*Y) = phi X + phi Y - 3 ∧ psi (X*Y) = psi X + psi Y := by
  have hp : phi (X*Y) = phi X + phi Y - 3 := by
    unfold phi
    simp only [entry_mul]
    exact positive_entry_cocycle _ _ _ _ _ _ _ _
      (hX 0 0) (hX 0 1) (hX 1 0) (hX 1 1)
      (hY 0 0) (hY 0 1) (hY 1 0) (hY 1 1) (det_entries X) (det_entries Y)
  exact ⟨hp, by simp only [psi, hp]; ring⟩

end FinalProof.Consolidation
