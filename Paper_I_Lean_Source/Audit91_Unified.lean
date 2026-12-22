import Citadel64FR2.PaperILemma32
import Citadel73.ManuscriptReconciliation
import Citadel73R2.ResidueCorrespondence
import Citadel74R1.Theorem16
import Citadel75G.Theorem15
import Citadel79.ParabolicCharacterR1
import Citadel83.Lemma53
import Citadel85G.Assembly
import Citadel86A.Interface
import Citadel86B.Root
import Concordance91C.NecessityI
import Concordance91C.Theorem19Final90
import Concordance91C.Theorem54
import Concordance91C.Theorem54Final
import Dedekind.ConsolidationLemma21
import Dedekind.ConsolidationLemma22
import Dedekind.ConsolidationLemma42
import Dedekind.ConsolidationTheorem12
import Dedekind.ConsolidationTheorem17
import Dedekind.PaperI_Consolidation58Lemma511
import Dedekind.PaperI_Consolidation58Lemma512
import Dedekind.PaperI_Consolidation58Lemma52
import Dedekind.PaperI_Consolidation58Lemma55
import Dedekind.PaperI_Containment60
import Dedekind.PaperI_ExactLogRademacher57B
import Dedekind.PaperI_Lemma59ExactMultiplier57C
import Dedekind.PaperI_Seed59
import Dedekind.PaperI_SquareClosure63
import Dedekind.PaperI_Theorem33
import Dedekind.PaperI_Theorem56Tau
import Dedekind.TransposeClean
import GaussLemma
import Newman.Lemma51CuspWidth
import Newman.NewmanTheorem

set_option pp.fullNames true
set_option pp.universes true

namespace FinalProof.FinalAudit91
/-- Supplementary proof-route receipt; not an additional ledger row. -/
theorem paperI_theorem_5_4_manuscript_route (m : ℕ) (hm : 1 < m)
    (hc : Nat.Coprime m 6) :
    FinalProof.Lemma53CuspR6.actualFixedChi55R6 m hm hc ≠ 1 :=
  FinalProof.Concordance91C.paperI_theorem_5_4_of_necessaryI
    FinalProof.Concordance91C.paperI_theorem_1_9_necessary_i m hm hc
end FinalProof.FinalAudit91

#check @FinalProof.Citadel73.paperI_theorem_1_1_exact
#print axioms FinalProof.Citadel73.paperI_theorem_1_1_exact
#check @FinalProof.Consolidation.paperI_theorem_1_2
#print axioms FinalProof.Consolidation.paperI_theorem_1_2
#check @FinalProof.Citadel73R2.paperI_theorem_1_3_complete
#print axioms FinalProof.Citadel73R2.paperI_theorem_1_3_complete
#check @FinalProof.Citadel73.paperI_theorem_1_4_coverage
#print axioms FinalProof.Citadel73.paperI_theorem_1_4_coverage
#check @FinalProof.Citadel73.paperI_theorem_1_4_numerators
#print axioms FinalProof.Citadel73.paperI_theorem_1_4_numerators
#check @FinalProof.Citadel75G.paperI_theorem_1_5
#print axioms FinalProof.Citadel75G.paperI_theorem_1_5
#check @FinalProof.Consolidation.paperI_theorem_1_7
#print axioms FinalProof.Consolidation.paperI_theorem_1_7
#check @FinalProof.Newman76T.paperI_theorem_1_8
#print axioms FinalProof.Newman76T.paperI_theorem_1_8
#check @FinalProof.Batch90.paperI_theorem_1_9
#print axioms FinalProof.Batch90.paperI_theorem_1_9
#check @FinalProof.Batch85G.paperI_theorem_1_10_analytic
#print axioms FinalProof.Batch85G.paperI_theorem_1_10_analytic
#check @FinalProof.Batch86.paperI_theorem_1_10_unit
#print axioms FinalProof.Batch86.paperI_theorem_1_10_unit
#check @FinalProof.GaussLemma.gauss_lemma_bounded_denominators
#print axioms FinalProof.GaussLemma.gauss_lemma_bounded_denominators
#check @FinalProof.LogRademacher57B.paper1_theorem_1_12
#print axioms FinalProof.LogRademacher57B.paper1_theorem_1_12
#check @FinalProof.LogRademacher57B.fixed_log_theorem_1_12
#print axioms FinalProof.LogRademacher57B.fixed_log_theorem_1_12
#check @FinalProof.Consolidation.paperI_lemma_2_1
#print axioms FinalProof.Consolidation.paperI_lemma_2_1
#check @FinalProof.Consolidation.paperI_lemma_2_2
#print axioms FinalProof.Consolidation.paperI_lemma_2_2
#check @FinalProof.Consolidation59.paperI_lemma_3_1_59
#print axioms FinalProof.Consolidation59.paperI_lemma_3_1_59
#check @FinalProof.Citadel64FR2.paperI_lemma_3_2
#print axioms FinalProof.Citadel64FR2.paperI_lemma_3_2
#check @FinalProof.Citadel.paperI_theorem_3_3
#print axioms FinalProof.Citadel.paperI_theorem_3_3
#check @FinalProof.Consolidation60.paperI_lemma_4_1_60
#print axioms FinalProof.Consolidation60.paperI_lemma_4_1_60
#check @FinalProof.Consolidation.paperI_lemma_4_2
#print axioms FinalProof.Consolidation.paperI_lemma_4_2
#check @FinalProof.Test77B.paperI_lemma_5_1_actual_width
#print axioms FinalProof.Test77B.paperI_lemma_5_1_actual_width
#check @FinalProof.Consolidation58.paper1_lemma_5_2_exact_58
#print axioms FinalProof.Consolidation58.paper1_lemma_5_2_exact_58
#check @FinalProof.Test83.paperI_lemma_5_3
#print axioms FinalProof.Test83.paperI_lemma_5_3
#check @FinalProof.Batch86.paperI_lemma_5_3_shared
#print axioms FinalProof.Batch86.paperI_lemma_5_3_shared
#check @FinalProof.Concordance91C.paperI_theorem_5_4
#print axioms FinalProof.Concordance91C.paperI_theorem_5_4
#check @FinalProof.Consolidation58.paper1_lemma_5_5_58
#print axioms FinalProof.Consolidation58.paper1_lemma_5_5_58
#check @FinalProof.ExternalBridge.paperI_theorem_5_6
#print axioms FinalProof.ExternalBridge.paperI_theorem_5_6
#check @FinalProof.Lemma59Exact57C.paper1_lemma_5_9
#print axioms FinalProof.Lemma59Exact57C.paper1_lemma_5_9
#check @FinalProof.phi_transpose_clean_14
#print axioms FinalProof.phi_transpose_clean_14
#check @FinalProof.Consolidation58.paper1_lemma_5_11_shared_58
#print axioms FinalProof.Consolidation58.paper1_lemma_5_11_shared_58
#check @FinalProof.Consolidation58.paper1_lemma_5_12_shared_58
#print axioms FinalProof.Consolidation58.paper1_lemma_5_12_shared_58
#check @FinalProof.SquareClosure63.paperI_theorem_5_13
#print axioms FinalProof.SquareClosure63.paperI_theorem_5_13
#check @FinalProof.Test79BR1.paperI_proposition_A_1
#print axioms FinalProof.Test79BR1.paperI_proposition_A_1
#check @FinalProof.Citadel74R1.paperI_theorem_1_6
#print axioms FinalProof.Citadel74R1.paperI_theorem_1_6
#check @FinalProof.FinalAudit91.paperI_theorem_5_4_manuscript_route
#print axioms FinalProof.FinalAudit91.paperI_theorem_5_4_manuscript_route

#print FinalProof.Concordance91C.Theorem19Statement
#print FinalProof.Concordance91C.IsMeromorphicModularFunctionX0
#print FinalProof.Concordance91C.genEta
#print FinalProof.Concordance91C.genEtaH
#print FinalProof.Concordance91C.CondI
#print FinalProof.Concordance91C.CondII
#print FinalProof.Concordance91C.CondIII
#print FinalProof.Concordance91C.CondIV
#print FinalProof.Concordance91C.CondV
