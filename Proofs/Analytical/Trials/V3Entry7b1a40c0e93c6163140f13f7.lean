import V3Entry1d17e366c6b7d79ca2177d9a
import V3Entrydced9e53fa5da48ee10f7380
import V3Entry29bd944bc80b7277df44bbf0
import V3Entry3edac8057ffcf90af5ec1085
import V3Entryfb9deb37b4625a158b0681b3
import V3Entry02a97fa67ce4dddfe4645ee9
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytic_table_a_tail_and_covered_of_all_ordered_trial_blocks : LongTargets.A_tail ∧ LongAudit.Covered (4/3) (1/3) 0 (67/2000) := by
    have tailProof : LongTargets.A_tail :=
      long_analytic_table_a_tail_of_trials_after_region_zero_prefix_eighteen
        (fun h c hh0 hh1 hc d S Y U hData hY hLift hRaw r hr hRegion j hj hRemaining hHolds => by
          have hRegions : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
          rcases hRegions with rfl | rfl | rfl | rfl
          · have hj18 : 18 ≤ j := hRemaining.resolve_left (fun hn => hn rfl)
            exact long_analytic_table_a_region_zero_j18_through_j24_ordered_trial_scores
              h c hh0 hh1 hc d S Y U hData hY hLift hRaw 0 hr hRegion j hj ⟨rfl, hj18⟩ hHolds
          · exact long_analytic_table_a_region_one_all_ordered_trial_scores
              h c hh0 hh1 hc d S Y U hData hY hLift hRaw 1 hr hRegion j hj rfl hHolds
          · exact long_analytic_table_a_region_two_all_ordered_trial_scores
              h c hh0 hh1 hc d S Y U hData hY hLift hRaw 2 hr hRegion j hj rfl hHolds
          · have hj29 : j ≤ 29 := hj
            rcases le_or_gt j 12 with hjEarly | hjLate
            · exact long_analytic_table_a_region_three_j0_through_j12_ordered_trial_scores
                h c hh0 hh1 hc d S Y U hData hY hLift hRaw 3 hr hRegion j hj
                ⟨rfl, Nat.zero_le j, hjEarly⟩ hHolds
            · exact long_analytic_table_a_region_three_j13_through_j29_ordered_trial_scores
                h c hh0 hh1 hc d S Y U hData hY hLift hRaw 3 hr hRegion j hj
                ⟨rfl, by omega, hj29⟩ hHolds)
    exact ⟨tailProof, LongTargets.coverA tailProof⟩
end Frankl.Literature


#print axioms Frankl.Literature.long_analytic_table_a_tail_and_covered_of_all_ordered_trial_blocks
#check Frankl.Literature.long_analytic_table_a_tail_and_covered_of_all_ordered_trial_blocks
