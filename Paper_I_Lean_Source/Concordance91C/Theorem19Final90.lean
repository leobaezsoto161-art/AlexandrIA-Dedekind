import Concordance91C.NecessityV90

noncomputable section
namespace FinalProof.Batch90
open _root_.FinalProof.Concordance91C

/-- Frozen Paper I V2, Theorem 1.9, complete equivalence. -/
theorem paperI_theorem_1_9 : Theorem19Statement := by
  intro N hN r ell hl
  constructor
  · intro hf
    have hi := paperI_theorem_1_9_necessary_i N hN r ell hl hf
    obtain ⟨hii,hiii,hiv⟩ := necessary_ii_iii_iv ell hl N hN r hf
    exact ⟨hi,hii,hiii,hiv,paperI_theorem_1_9_necessary_v N hN r ell hl hf⟩
  · exact FinalProof.Batch87.sufficient_i_ii_iii_iv_v N hN r ell hl

end FinalProof.Batch90
