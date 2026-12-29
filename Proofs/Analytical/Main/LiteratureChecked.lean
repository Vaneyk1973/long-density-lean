import LongSevenRoute
import V3Entry840c761cb48b7cb8fbbc0a2a
import V3Entryfb543302d5ff444138e07a3d
import V3Entry10509f0ede06fb3b7026081d
import V3Entryb626969530719a75212f47bf
import V3Entryeff6a046a2d9e3aa0c12f861
import V3Entry566a6ea995684d972695c5e4
import V3Entry7b1a40c0e93c6163140f13f7
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
namespace V3
open LongTargets LongAudit
theorem discharge_seven {α : Type} [DecidableEq α] (I : Finset α) (D : Finset (Finset α))
    (K : Finset α → α → Finset (Finset α))
    (hD : ∀ X ∈ D, X ⊆ I) (hMeet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (hK : ∀ A k y, y ∈ K A k ↔ y ⊆ (I \ A).erase k ∧ ∃ X ∈ D, k ∉ X ∧ A ∪ y ⊆ X)
    (A R : Finset α) (i j : α) (E : Finset (Finset α)) (W : Finset α → ℝ)
    (S : ℝ → ℝ) (u v : ℝ)
    (hAI : A ⊆ I) (hR : R = (I \ A).erase i)
    (hi : i ∈ I \ A ∧ 3 * (K A i).card < 2 ^ ((I \ A).erase i).card ∧
        ∀ x ∈ I \ A, (K A i).card ≤ (K A x).card)
    (hNext : R.Nonempty → j ∈ R ∧
      (j ∈ I \ insert i A ∧ 3 * (K (insert i A) j).card < 2 ^ ((I \ insert i A).erase j).card ∧
        ∀ x ∈ I \ insert i A, (K (insert i A) j).card ≤ (K (insert i A) x).card))
    (hE : ∀ Y, Y ∈ E ↔ Y ⊆ R ∧ A ∪ Y ∈ D)
    (hp : ∀ X ∈ E, 0 < W X) (hw : ∀ X ∈ E, W X ≤ 1)
    (hd : ∀ X ∈ E, ∀ Y ∈ E, Y ⊆ X → W X ≤ W Y)
    (hs : ∀ a : ℝ, S a = (∑ X ∈ E, W X * (2 * (X.card : ℝ) - (R.card : ℝ) + a)) / (2 : ℝ) ^ R.card)
    (hu : u = ((K A i).card : ℝ) / (2 : ℝ) ^ R.card)
    (hv : v = ((K (insert i A) j).card : ℝ) / (2 : ℝ) ^ (R.erase j).card) :
    S (4 / 3) ≤ 67 / 2000 ∧ S (1 / 3) ≤ 1 / 100 ∧ S (7 / 3) ≤ 139 / 1000 ∧
      (7 / 24 ≤ v → S (1 / 3) ≤ 7 / 1000) ∧ (u ≤ 3 / 10 → S (7 / 3) ≤ 63 / 500) ∧
      (u ≤ 7 / 24 → 3 / 10 ≤ v → S (4 / 3) ≤ 11 / 400) := by
  exact weighted_seven_of_rows (Frankl.Literature.long_analytic_table_a_tail_and_covered_of_all_ordered_trial_blocks.2) (coverB (Frankl.Literature.long_analytical_table_b_tail)) (coverD ((Frankl.Literature.long_table_d_two_analytic_bit_sum_caps LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) LongAudit.Cap (fun _ _ _ _ => Iff.rfl)).1) ((Frankl.Literature.long_table_d_two_analytic_bit_sum_caps LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) LongAudit.Cap (fun _ _ _ _ => Iff.rfl)).2)) (coverG (Frankl.Literature.long_analytic_table_g_full_cap)) I D K hD hMeet hK A R i j E W S u v hAI hR hi hNext hE hp hw hd hs hu hv
end V3

namespace V3
open LongTargets LongAudit
theorem discharge_main {α : Type} [DecidableEq α]  (F : Finset (Finset α)) (hc : Frankl.UC F) (hpos : 1 ≤ (F.biUnion id).card) : ((3 * 2 ^ (F.biUnion id).card ≤ 50 * (F ∪ ({∅} : Finset (Finset α))).card) → ((∃ x ∈ (F.biUnion id), F.card < 2 * (F.filter (fun A => x ∈ A)).card) ∨ (∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))))) ∧ (∀ V : Finset α → ℝ, (∀ A ∈ F, 0 < V A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → V A ≤ V B) → V (F.biUnion id) = 1 → ((3 * (2 : ℝ) ^ (F.biUnion id).card ≤ 50 * (∑ A ∈ F, V A)) → ((∃ x ∈ (F.biUnion id), (∑ A ∈ F, V A) < 2 * (∑ A ∈ F.filter (fun A => x ∈ A), V A)) ∨ ((∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))) ∧ (∀ A ∈ F, ∀ B ∈ F, V A = V B))))) := by
  exact longMain (Frankl.Literature.long_analytic_table_a_tail_and_covered_of_all_ordered_trial_blocks.2) (coverB (Frankl.Literature.long_analytical_table_b_tail)) (coverD ((Frankl.Literature.long_table_d_two_analytic_bit_sum_caps LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) LongAudit.Cap (fun _ _ _ _ => Iff.rfl)).1) ((Frankl.Literature.long_table_d_two_analytic_bit_sum_caps LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) LongAudit.Cap (fun _ _ _ _ => Iff.rfl)).2)) (coverG (Frankl.Literature.long_analytic_table_g_full_cap)) F hc hpos
end V3

namespace V3
open LongTargets LongAudit
theorem discharge_margin {α : Type} [DecidableEq α] (F : Finset (Finset α)) (n m : ℕ) : UC F → (∀ x, x ∈ F.biUnion id → 2 * freq F x < F.card) → (F.biUnion id).card = n → 9 ≤ n → m = (F ∪ {∅}).card → (((m : ℚ) ≤ (5759 : ℚ) / 96000 * (2 : ℚ) ^ n - (4 * (n : ℚ) + (4 : ℚ) / 3 - 20 + Finset.sum (Finset.Icc 5 (n - 2)) (fun t : ℕ => (((4 : ℚ) / 3 + (t : ℚ) - 5) * ((2 ^ (n - t) % 3 : ℕ) : ℚ)))) / (3 * ((4 : ℚ) / 3)) - (((if m % 2 = 1 then (1 : ℚ) else 2) - 1) * ((n : ℚ) - 1)) / ((4 : ℚ) / 3)) ∧ ((n = 16 → m % 2 = 1 → m ≤ 3897) ∧ (n = 16 → m % 2 = 0 → m ≤ 3886))) := by
  exact longMargin (Frankl.Literature.long_analytic_table_a_tail_and_covered_of_all_ordered_trial_blocks.2) (coverB (Frankl.Literature.long_analytical_table_b_tail)) (coverD ((Frankl.Literature.long_table_d_two_analytic_bit_sum_caps LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) LongAudit.Cap (fun _ _ _ _ => Iff.rfl)).1) ((Frankl.Literature.long_table_d_two_analytic_bit_sum_caps LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) LongAudit.Cap (fun _ _ _ _ => Iff.rfl)).2)) (coverG (Frankl.Literature.long_analytic_table_g_full_cap)) F n m
end V3

namespace V3
open LongTargets LongAudit
theorem discharge_padding {α : Type} [DecidableEq α] (F : Finset (Finset α)) (s d : ℕ) (hUC : Frankl.UC F) (hGround : (F.biUnion id).Nonempty)
    (hs : s = F.card) (hMax : ∀ i ∈ F.biUnion id, Frankl.freq F i ≤ d)
    (hAttained : ∃ i ∈ F.biUnion id, Frankl.freq F i = d)
    (hStrict : ∀ i ∈ F.biUnion id, 2 * Frankl.freq F i < s) :
      192000 * (s - d) < 5759 * 2 ^ (F.biUnion id).card := by
  exact longPadding (Frankl.Literature.long_analytic_table_a_tail_and_covered_of_all_ordered_trial_blocks.2) (coverB (Frankl.Literature.long_analytical_table_b_tail)) (coverD ((Frankl.Literature.long_table_d_two_analytic_bit_sum_caps LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) LongAudit.Cap (fun _ _ _ _ => Iff.rfl)).1) ((Frankl.Literature.long_table_d_two_analytic_bit_sum_caps LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) LongAudit.Cap (fun _ _ _ _ => Iff.rfl)).2)) (coverG (Frankl.Literature.long_analytic_table_g_full_cap)) F s d hUC hGround hs hMax hAttained hStrict
end V3

end Frankl.Literature


#print axioms Frankl.Literature.small_cover_certificate_exists
#check Frankl.Literature.small_cover_certificate_exists

#print axioms Frankl.Literature.long_table_c_residual_pointwise_coefficient_bounds
#check Frankl.Literature.long_table_c_residual_pointwise_coefficient_bounds

#print axioms Frankl.Literature.long_cube_boundary_and_internal_edge_accounting
#check Frankl.Literature.long_cube_boundary_and_internal_edge_accounting

#print axioms Frankl.Literature.critical_pair_coatoms_on_missing_coordinates
#check Frankl.Literature.critical_pair_coatoms_on_missing_coordinates

#print axioms Frankl.Literature.critical_coatom_complete_theorem_four_one
#check Frankl.Literature.critical_coatom_complete_theorem_four_one

#print axioms Frankl.Literature.longcert_runrows_getd_strict_width_and_row_bounds
#check Frankl.Literature.longcert_runrows_getd_strict_width_and_row_bounds

#print axioms Frankl.Literature.long_analytical_table_g_trials_11_and_12_score_bounds
#check Frankl.Literature.long_analytical_table_g_trials_11_and_12_score_bounds

#print axioms Frankl.Literature.long_averaged_defect_of_signed_profile_lookup
#check Frankl.Literature.long_averaged_defect_of_signed_profile_lookup

#print axioms Frankl.Literature.long_g_scalar_profile_bounds_7_through_12
#check Frankl.Literature.long_g_scalar_profile_bounds_7_through_12

#print axioms Frankl.Literature.sum_card_eq_erase_image_add_membership_fiber_card
#check Frankl.Literature.sum_card_eq_erase_image_add_membership_fiber_card

#print axioms Frankl.Literature.poly_power_coeff_support_card_le_degree_mul
#check Frankl.Literature.poly_power_coeff_support_card_le_degree_mul

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_twelfth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_twelfth_trial_score_bound

#print axioms Frankl.Literature.five_private_critical_coordinates_residual_degree_lower_bound
#check Frankl.Literature.five_private_critical_coordinates_residual_degree_lower_bound

#print axioms Frankl.Literature.long_dyadic_boundary_affine_coefficient_above_five_twentyfourths
#check Frankl.Literature.long_dyadic_boundary_affine_coefficient_above_five_twentyfourths

#print axioms Frankl.Literature.long_table_d_two_analytic_bit_sum_caps
#check Frankl.Literature.long_table_d_two_analytic_bit_sum_caps

#print axioms Frankl.Literature.sawin_optimizer_three_point_marginal_mean
#check Frankl.Literature.sawin_optimizer_three_point_marginal_mean

#print axioms Frankl.Literature.long_analytic_table_a_region_two_all_ordered_trial_scores
#check Frankl.Literature.long_analytic_table_a_region_two_all_ordered_trial_scores

#print axioms Frankl.Literature.l_partitioned_slice_counts_bounded_by_choose
#check Frankl.Literature.l_partitioned_slice_counts_bounded_by_choose

#print axioms Frankl.Literature.long_ordered_knot_prefix_maximum_bounds_and_attains
#check Frankl.Literature.long_ordered_knot_prefix_maximum_bounds_and_attains

#print axioms Frankl.Literature.strict_deficit_parity_sum_lower_bound
#check Frankl.Literature.strict_deficit_parity_sum_lower_bound

#print axioms Frankl.Literature.dependent_member_and_insert_preserves_generated_union_closure
#check Frankl.Literature.dependent_member_and_insert_preserves_generated_union_closure

#print axioms Frankl.Literature.forces_support_winner_of_injective_image_subset
#check Frankl.Literature.forces_support_winner_of_injective_image_subset

#print axioms Frankl.Literature.prop21_hyper_share_partition_sum
#check Frankl.Literature.prop21_hyper_share_partition_sum

#print axioms Frankl.Literature.scaled_bad_set_count_reduction_for_partition_bound
#check Frankl.Literature.scaled_bad_set_count_reduction_for_partition_bound

#print axioms Frankl.Literature.long_g_scalar_profile_bounds_36_through_42
#check Frankl.Literature.long_g_scalar_profile_bounds_36_through_42

#print axioms Frankl.Literature.xy_le_x_sq_of_y_le_a_le_x
#check Frankl.Literature.xy_le_x_sq_of_y_le_a_le_x

#print axioms Frankl.Literature.long_dyadic_defect_of_signed_profile_interval_cover
#check Frankl.Literature.long_dyadic_defect_of_signed_profile_interval_cover

#print axioms Frankl.Literature.hypercube_projection_properties_and_hyper_share
#check Frankl.Literature.hypercube_projection_properties_and_hyper_share

#print axioms Frankl.Literature.long_table_a_first_range_coefficient_cap
#check Frankl.Literature.long_table_a_first_range_coefficient_cap

#print axioms Frankl.Literature.long_folded_profile_chord_on_exact_knot_grid
#check Frankl.Literature.long_folded_profile_chord_on_exact_knot_grid

#print axioms Frankl.Literature.long_analytical_table_g_trial_10_score_bound
#check Frankl.Literature.long_analytical_table_g_trial_10_score_bound

#print axioms Frankl.Literature.long_cube_increasing_families_attain_internal_edge_bound
#check Frankl.Literature.long_cube_increasing_families_attain_internal_edge_bound

#print axioms Frankl.Literature.long_seven_eight_section_aggregation_and_density_bound
#check Frankl.Literature.long_seven_eight_section_aggregation_and_density_bound

#print axioms Frankl.Literature.long_generator_class_regrouping_and_normalized_prefix_masses
#check Frankl.Literature.long_generator_class_regrouping_and_normalized_prefix_masses

#print axioms Frankl.Literature.longcert_a14_grid_slack_and_ratio_precondition
#check Frankl.Literature.longcert_a14_grid_slack_and_ratio_precondition

#print axioms Frankl.Literature.uc_member_containing_x_covers_at_most_one_member_omitting_x
#check Frankl.Literature.uc_member_containing_x_covers_at_most_one_member_omitting_x

#print axioms Frankl.Literature.long_ordering_stop_and_chosen_section_shadows
#check Frankl.Literature.long_ordering_stop_and_chosen_section_shadows

#print axioms Frankl.Literature.longcert_goodcuts_weight_total_and_normalized_mass
#check Frankl.Literature.longcert_goodcuts_weight_total_and_normalized_mass

#print axioms Frankl.Literature.separated_outside_coordinates_eq_singleton
#check Frankl.Literature.separated_outside_coordinates_eq_singleton

#print axioms Frankl.Literature.long_corollary_eight_from_local_six_row_law
#check Frankl.Literature.long_corollary_eight_from_local_six_row_law

#print axioms Frankl.Literature.joint_fc_nonfc_covering_iff_of_equal_generated_union_closure
#check Frankl.Literature.joint_fc_nonfc_covering_iff_of_equal_generated_union_closure

#print axioms Frankl.Literature.long_theorem_two_from_witnessed_real_section_bound
#check Frankl.Literature.long_theorem_two_from_witnessed_real_section_bound

#print axioms Frankl.Literature.union_closure_fibre_support_for_tilted_union
#check Frankl.Literature.union_closure_fibre_support_for_tilted_union

#print axioms Frankl.Literature.forces_support_winner_of_subset
#check Frankl.Literature.forces_support_winner_of_subset

#print axioms Frankl.Literature.long_simultaneous_dyadic_defect_of_signed_profile_residuals
#check Frankl.Literature.long_simultaneous_dyadic_defect_of_signed_profile_residuals

#print axioms Frankl.Literature.long_chosen_section_ideals_inherit_score_face_hypotheses
#check Frankl.Literature.long_chosen_section_ideals_inherit_score_face_hypotheses

#print axioms Frankl.Literature.dual_image_union_equality_reflects_index_union
#check Frankl.Literature.dual_image_union_equality_reflects_index_union

#print axioms Frankl.Literature.p3_fourth_derivative_sign_pattern
#check Frankl.Literature.p3_fourth_derivative_sign_pattern

#print axioms Frankl.Literature.long_actual_aligned_knot_analytical_cut_aggregate
#check Frankl.Literature.long_actual_aligned_knot_analytical_cut_aggregate

#print axioms Frankl.Literature.proposition7_farkas_six_row_infeasible
#check Frankl.Literature.proposition7_farkas_six_row_infeasible

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_fifth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_fifth_trial_score_bound

#print axioms Frankl.Literature.long_real_equation_nine_from_early_threshold_scores
#check Frankl.Literature.long_real_equation_nine_from_early_threshold_scores

#print axioms Frankl.Literature.long_single_leaf_real_score_le_knot_prefix_supremum
#check Frankl.Literature.long_single_leaf_real_score_le_knot_prefix_supremum

#print axioms Frankl.Literature.longcert_scan_getd_some_extracts_cell
#check Frankl.Literature.longcert_scan_getd_some_extracts_cell

#print axioms Frankl.Literature.pointwise_fc_indicator_union_closure_certificate
#check Frankl.Literature.pointwise_fc_indicator_union_closure_certificate

#print axioms Frankl.Literature.long_analytical_table_b_seventh_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_seventh_trial_compressed_score

#print axioms Frankl.Literature.long_table_d_analytic_strict_cut_contradiction
#check Frankl.Literature.long_table_d_analytic_strict_cut_contradiction

#print axioms Frankl.Literature.long_analytic_table_a_cap_and_tail_through_five_twentyfourths
#check Frankl.Literature.long_analytic_table_a_cap_and_tail_through_five_twentyfourths

#print axioms Frankl.Literature.long_popcount_prefix_parity_and_cube_split_bound
#check Frankl.Literature.long_popcount_prefix_parity_and_cube_split_bound

#print axioms Frankl.Literature.long_d_g_covered_from_five_scalar_caps
#check Frankl.Literature.long_d_g_covered_from_five_scalar_caps

#print axioms Frankl.Literature.long_real_weighted_late_aggregate_from_threshold_scores
#check Frankl.Literature.long_real_weighted_late_aggregate_from_threshold_scores

#print axioms Frankl.Literature.minimal_hitting_set_yields_all_universe_traces
#check Frankl.Literature.minimal_hitting_set_yields_all_universe_traces

#print axioms Frankl.Literature.long_analytic_table_a_twenty_one_knot_bit_sums
#check Frankl.Literature.long_analytic_table_a_twenty_one_knot_bit_sums

#print axioms Frankl.Literature.longcert_section8_split_witness_preserves_prefix_suffix_bounds
#check Frankl.Literature.longcert_section8_split_witness_preserves_prefix_suffix_bounds

#print axioms Frankl.Literature.long_analytic_normalized_integer_cut_list_combination
#check Frankl.Literature.long_analytic_normalized_integer_cut_list_combination

#print axioms Frankl.Literature.long_analytic_table_a_region_one_all_ordered_trial_scores
#check Frankl.Literature.long_analytic_table_a_region_one_all_ordered_trial_scores

#print axioms Frankl.Literature.long_analytical_table_b_first_trial_defect_line_transfer
#check Frankl.Literature.long_analytical_table_b_first_trial_defect_line_transfer

#print axioms Frankl.Literature.long_analytic_table_b_first_four_cut_integer_row_implication
#check Frankl.Literature.long_analytic_table_b_first_four_cut_integer_row_implication

#print axioms Frankl.Literature.binary_conditional_iid_zero_zero_formula
#check Frankl.Literature.binary_conditional_iid_zero_zero_formula

#print axioms Frankl.Literature.long_weighted_twin_erasure_mass_and_density_transport
#check Frankl.Literature.long_weighted_twin_erasure_mass_and_density_transport

#print axioms Frankl.Literature.longcert_a01_interval_width_getd_path_identity
#check Frankl.Literature.longcert_a01_interval_width_getd_path_identity

#print axioms Frankl.Literature.long_analytical_table_b_eighth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_eighth_trial_compressed_score

#print axioms Frankl.Literature.long_integer_knot_averaged_defect_interval_lift
#check Frankl.Literature.long_integer_knot_averaged_defect_interval_lift

#print axioms Frankl.Literature.long_seven_coordinate_first_section_triple_singleton_dichotomy
#check Frankl.Literature.long_seven_coordinate_first_section_triple_singleton_dichotomy

#print axioms Frankl.Literature.average_half_implies_ground_abundant
#check Frankl.Literature.average_half_implies_ground_abundant

#print axioms Frankl.Literature.long_optimal_half_cube_downset_omits_coordinate
#check Frankl.Literature.long_optimal_half_cube_downset_omits_coordinate

#print axioms Frankl.Literature.weighted_cube_truncation_direction_transfer
#check Frankl.Literature.weighted_cube_truncation_direction_transfer

#print axioms Frankl.Literature.long_analytical_table_b_eleventh_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_eleventh_trial_compressed_score

#print axioms Frankl.Literature.long_analytical_table_b_first_trial_signed_endpoint_bounds
#check Frankl.Literature.long_analytical_table_b_first_trial_signed_endpoint_bounds

#print axioms Frankl.Literature.uc_split_on_coordinate_closed_and_larger_omit_fiber
#check Frankl.Literature.uc_split_on_coordinate_closed_and_larger_omit_fiber

#print axioms Frankl.Literature.long_first_two_g_trials_scalar_profile_bounds
#check Frankl.Literature.long_first_two_g_trials_scalar_profile_bounds

#print axioms Frankl.Literature.long_analytical_table_g_second_trial_score_bound
#check Frankl.Literature.long_analytical_table_g_second_trial_score_bound

#print axioms Frankl.Literature.long_table_e_uniform_dyadic_tail_coefficient_bounds
#check Frankl.Literature.long_table_e_uniform_dyadic_tail_coefficient_bounds

#print axioms Frankl.Literature.joint_fc_nonfc_covering_all_of_irreducible
#check Frankl.Literature.joint_fc_nonfc_covering_all_of_irreducible

#print axioms Frankl.Literature.staircase_full_frequency_dominator
#check Frankl.Literature.staircase_full_frequency_dominator

#print axioms Frankl.Literature.long_weighted_coatom_pairing_and_saturation
#check Frankl.Literature.long_weighted_coatom_pairing_and_saturation

#print axioms Frankl.Literature.long_real_linear_defect_criterion_with_exact_finite_remainder
#check Frankl.Literature.long_real_linear_defect_criterion_with_exact_finite_remainder

#print axioms Frankl.Literature.pairwise_bounds_after_deleting_unique_cover_element
#check Frankl.Literature.pairwise_bounds_after_deleting_unique_cover_element

#print axioms Frankl.Literature.long_exact_table_b_three_dyadic_mixture_endpoint_caps
#check Frankl.Literature.long_exact_table_b_three_dyadic_mixture_endpoint_caps

#print axioms Frankl.Literature.average_rarity_implies_rare_vertex
#check Frankl.Literature.average_rarity_implies_rare_vertex

#print axioms Frankl.Literature.product_family_coordinatewise_intersection_closed
#check Frankl.Literature.product_family_coordinatewise_intersection_closed

#print axioms Frankl.Literature.long_g_scalar_profile_bounds_21_through_25
#check Frankl.Literature.long_g_scalar_profile_bounds_21_through_25

#print axioms Frankl.Literature.uc_iff_product_union_image_eq
#check Frankl.Literature.uc_iff_product_union_image_eq

#print axioms Frankl.Literature.fc_relative_share_certificate_yields_winner
#check Frankl.Literature.fc_relative_share_certificate_yields_winner

#print axioms Frankl.Literature.long_partition_algebra_self_complement_half_and_empty_set_correction
#check Frankl.Literature.long_partition_algebra_self_complement_half_and_empty_set_correction

#print axioms Frankl.Literature.long_uniform_late_section_raw_score_bound
#check Frankl.Literature.long_uniform_late_section_raw_score_bound

#print axioms Frankl.Literature.greedy_permutation_sieve_iso_representatives_and_basis
#check Frankl.Literature.greedy_permutation_sieve_iso_representatives_and_basis

#print axioms Frankl.Literature.longcert_tree_valid_inclusive_split_box_chain_coverage
#check Frankl.Literature.longcert_tree_valid_inclusive_split_box_chain_coverage

#print axioms Frankl.Literature.forces_support_winner_iff_permutation_image
#check Frankl.Literature.forces_support_winner_iff_permutation_image

#print axioms Frankl.Literature.long_three_analytic_unit_cut_coefficient_bounds
#check Frankl.Literature.long_three_analytic_unit_cut_coefficient_bounds

#print axioms Frankl.Literature.critical_coatom_height_two_double_avoidance_branch
#check Frankl.Literature.critical_coatom_height_two_double_avoidance_branch

#print axioms Frankl.Literature.long_analytical_table_g_first_trial_mixed_row_evaluation
#check Frankl.Literature.long_analytical_table_g_first_trial_mixed_row_evaluation

#print axioms Frankl.Literature.entropy_log_midpoint_concavity_step
#check Frankl.Literature.entropy_log_midpoint_concavity_step

#print axioms Frankl.Literature.long_complete_greedy_order_projected_section_geometry
#check Frankl.Literature.long_complete_greedy_order_projected_section_geometry

#print axioms Frankl.Literature.long_separated_weighted_cube_from_coatom_or_saturation_reduction
#check Frankl.Literature.long_separated_weighted_cube_from_coatom_or_saturation_reduction

#print axioms Frankl.Literature.card_le_two_of_fin_le_three_of_not_mem
#check Frankl.Literature.card_le_two_of_fin_le_three_of_not_mem

#print axioms Frankl.Literature.separating_degree_order_tail_sets_exists_and_distinct
#check Frankl.Literature.separating_degree_order_tail_sets_exists_and_distinct

#print axioms Frankl.Literature.minimal_counterexample_induced_lattice_has_external_interior_cover
#check Frankl.Literature.minimal_counterexample_induced_lattice_has_external_interior_cover

#print axioms Frankl.Literature.long_table_d_second_affine_defect_improvement
#check Frankl.Literature.long_table_d_second_affine_defect_improvement

#print axioms Frankl.Literature.long_p_threshold_complete_order_contradiction_from_summed_section_bound
#check Frankl.Literature.long_p_threshold_complete_order_contradiction_from_summed_section_bound

#print axioms Frankl.Literature.prop63_weighted_sum_from_entropy_square_bound
#check Frankl.Literature.prop63_weighted_sum_from_entropy_square_bound

#print axioms Frankl.Literature.long_popcount_quadratic_bound_and_seven_thirds_unit_cut
#check Frankl.Literature.long_popcount_quadratic_bound_and_seven_thirds_unit_cut

#print axioms Frankl.Literature.long_actual_profile_and_bit_sum_certificate_range_soundness
#check Frankl.Literature.long_actual_profile_and_bit_sum_certificate_range_soundness

#print axioms Frankl.Literature.stable_extension_inj_family_card_le
#check Frankl.Literature.stable_extension_inj_family_card_le

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_tenth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_tenth_trial_score_bound

#print axioms Frankl.Literature.long_signed_integer_endpoint_common_scaling_equality
#check Frankl.Literature.long_signed_integer_endpoint_common_scaling_equality

#print axioms Frankl.Literature.at_most_one_x_free_member_under_height_two_incomparability
#check Frankl.Literature.at_most_one_x_free_member_under_height_two_incomparability

#print axioms Frankl.Literature.long_dyadic_aggregate_cut_interpolation
#check Frankl.Literature.long_dyadic_aggregate_cut_interpolation

#print axioms Frankl.Literature.long_twin_erasure_intersection_order_bijection
#check Frankl.Literature.long_twin_erasure_intersection_order_bijection

#print axioms Frankl.Literature.long_analytical_table_b_tail_of_trials_from_thirteen
#check Frankl.Literature.long_analytical_table_b_tail_of_trials_from_thirteen

#print axioms Frankl.Literature.long_zero_truncation_fixed_prefix_column_bound_and_equality
#check Frankl.Literature.long_zero_truncation_fixed_prefix_column_bound_and_equality

#print axioms Frankl.Literature.long_table_b_g_shared_aligned_knots_scales_and_doubles
#check Frankl.Literature.long_table_b_g_shared_aligned_knots_scales_and_doubles

#print axioms Frankl.Literature.erase_equal_trace_preserves_uc_card_and_counterexample
#check Frankl.Literature.erase_equal_trace_preserves_uc_card_and_counterexample

#print axioms Frankl.Literature.private_cover_chain_card_bounds
#check Frankl.Literature.private_cover_chain_card_bounds

#print axioms Frankl.Literature.long_section8_cost_term_identity
#check Frankl.Literature.long_section8_cost_term_identity

#print axioms Frankl.Literature.padding_missing_proper_subsets_preserves_uc_and_half_degree
#check Frankl.Literature.padding_missing_proper_subsets_preserves_uc_and_half_degree

#print axioms Frankl.Literature.long_six_bit_first_section_four_set_branch_bound
#check Frankl.Literature.long_six_bit_first_section_four_set_branch_bound

#print axioms Frankl.Literature.max_freq_positive_below_half_of_not_winner
#check Frankl.Literature.max_freq_positive_below_half_of_not_winner

#print axioms Frankl.Literature.same_b_and_least_containers_union_repr_eq
#check Frankl.Literature.same_b_and_least_containers_union_repr_eq

#print axioms Frankl.Literature.missing_union_has_generator_blocking_point
#check Frankl.Literature.missing_union_has_generator_blocking_point

#print axioms Frankl.Literature.fc_cover_transfer_of_layer_count_dominance
#check Frankl.Literature.fc_cover_transfer_of_layer_count_dominance

#print axioms Frankl.Literature.long_theorem_two_sixteen_point_parity_arithmetic
#check Frankl.Literature.long_theorem_two_sixteen_point_parity_arithmetic

#print axioms Frankl.Literature.critical_pair_double_absence_eq_double_presence_card
#check Frankl.Literature.critical_pair_double_absence_eq_double_presence_card

#print axioms Frankl.Literature.long_analytic_table_a_first_trial_mixed_cut_row
#check Frankl.Literature.long_analytic_table_a_first_trial_mixed_cut_row

#print axioms Frankl.Literature.long_analytic_early_unit_cut_caps_for_tables_a_b_c_e
#check Frankl.Literature.long_analytic_early_unit_cut_caps_for_tables_a_b_c_e

#print axioms Frankl.Literature.long_analytical_table_b_fifteenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_fifteenth_trial_compressed_score

#print axioms Frankl.Literature.long_g_scalar_profile_bounds_26_through_30
#check Frankl.Literature.long_g_scalar_profile_bounds_26_through_30

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_sixth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_sixth_trial_score_bound

#print axioms Frankl.Literature.erase_member_union_card_in_algorithm_range
#check Frankl.Literature.erase_member_union_card_in_algorithm_range

#print axioms Frankl.Literature.long_table_c_and_e_early_unit_cut_caps
#check Frankl.Literature.long_table_c_and_e_early_unit_cut_caps

#print axioms Frankl.Literature.long_real_weighted_first_four_aggregate_from_threshold_scores
#check Frankl.Literature.long_real_weighted_first_four_aggregate_from_threshold_scores

#print axioms Frankl.Literature.uc_prev_union_sdiff_not_mem
#check Frankl.Literature.uc_prev_union_sdiff_not_mem

#print axioms Frankl.Literature.conditional_product_epsilon_fiber_count_identity
#check Frankl.Literature.conditional_product_epsilon_fiber_count_identity

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_fourth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_fourth_trial_score_bound

#print axioms Frankl.Literature.generator_containment_determines_filtered_union
#check Frankl.Literature.generator_containment_determines_filtered_union

#print axioms Frankl.Literature.tilted_union_conditional_support_card_le_fibre_card
#check Frankl.Literature.tilted_union_conditional_support_card_le_fibre_card

#print axioms Frankl.Literature.long_complete_ambient_order_to_finite_subtype_shadow_encoding
#check Frankl.Literature.long_complete_ambient_order_to_finite_subtype_shadow_encoding

#print axioms Frankl.Literature.four_set_unique_membership_lower_bound
#check Frankl.Literature.four_set_unique_membership_lower_bound

#print axioms Frankl.Literature.l12_union_upward_shade_identity_support
#check Frankl.Literature.l12_union_upward_shade_identity_support

#print axioms Frankl.Literature.long_weighted_complete_order_exclusion_from_early_threshold_inputs
#check Frankl.Literature.long_weighted_complete_order_exclusion_from_early_threshold_inputs

#print axioms Frankl.Literature.long_analytical_table_b_tenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_tenth_trial_compressed_score

#print axioms Frankl.Literature.long_aligned_cut_integer_row_evaluation
#check Frankl.Literature.long_aligned_cut_integer_row_evaluation

#print axioms Frankl.Literature.minimal_covers_incomparable
#check Frankl.Literature.minimal_covers_incomparable

#print axioms Frankl.Literature.long_four_section_three_case_scalar_total_bound
#check Frankl.Literature.long_four_section_three_case_scalar_total_bound

#print axioms Frankl.Literature.long_dyadic_boundary_three_and_nine_fourths_small_density_bounds
#check Frankl.Literature.long_dyadic_boundary_three_and_nine_fourths_small_density_bounds

#print axioms Frankl.Literature.long_table_d_stage_two_block_tightening
#check Frankl.Literature.long_table_d_stage_two_block_tightening

#print axioms Frankl.Literature.long_g01_witness_obligations_imply_covered_endpoint
#check Frankl.Literature.long_g01_witness_obligations_imply_covered_endpoint

#print axioms Frankl.Literature.longcert_a04_grid_ratio_exact
#check Frankl.Literature.longcert_a04_grid_ratio_exact

#print axioms Frankl.Literature.weighted_union_pushforward_mass_square
#check Frankl.Literature.weighted_union_pushforward_mass_square

#print axioms Frankl.Literature.long_shared_cap_of_ordered_aggregate_cut_bounds
#check Frankl.Literature.long_shared_cap_of_ordered_aggregate_cut_bounds

#print axioms Frankl.Literature.separating_degree_order_has_later_only_witness
#check Frankl.Literature.separating_degree_order_has_later_only_witness

#print axioms Frankl.Literature.long_table_c_four_region_scalar_score_bound
#check Frankl.Literature.long_table_c_four_region_scalar_score_bound

#print axioms Frankl.Literature.poonen_rational_certificate_iff_nat_extension_abundance
#check Frankl.Literature.poonen_rational_certificate_iff_nat_extension_abundance

#print axioms Frankl.Literature.long_analytical_table_g_first_trial_signed_endpoint_bound
#check Frankl.Literature.long_analytical_table_g_first_trial_signed_endpoint_bound

#print axioms Frankl.Literature.long_small_separated_weighted_family_has_one_or_two_point_coatom
#check Frankl.Literature.long_small_separated_weighted_family_has_one_or_two_point_coatom

#print axioms Frankl.Literature.long_analytical_table_b_fourteenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_fourteenth_trial_compressed_score

#print axioms Frankl.Literature.conditional_frequency_partition_for_dichotomy
#check Frankl.Literature.conditional_frequency_partition_for_dichotomy

#print axioms Frankl.Literature.long_exact_grouped_signed_test_implies_real_score_endpoint
#check Frankl.Literature.long_exact_grouped_signed_test_implies_real_score_endpoint

#print axioms Frankl.Literature.long_dyadic_boundary_complement_and_low_range_ratios
#check Frankl.Literature.long_dyadic_boundary_complement_and_low_range_ratios

#print axioms Frankl.Literature.long_finite_face_column_bound_and_equality
#check Frankl.Literature.long_finite_face_column_bound_and_equality

#print axioms Frankl.Literature.binomial_sum_lower_weight_step
#check Frankl.Literature.binomial_sum_lower_weight_step

#print axioms Frankl.Literature.exterior_fiber_share_aggregation_yields_support_abundant
#check Frankl.Literature.exterior_fiber_share_aggregation_yields_support_abundant

#print axioms Frankl.Literature.long_cert_scan_prefix_invariant
#check Frankl.Literature.long_cert_scan_prefix_invariant

#print axioms Frankl.Literature.union_closed_insert_of_immediate_predecessors
#check Frankl.Literature.union_closed_insert_of_immediate_predecessors

#print axioms Frankl.Literature.minimal_member_union_fiber_card_eq_one
#check Frankl.Literature.minimal_member_union_fiber_card_eq_one

#print axioms Frankl.Literature.long_increasing_event_upward_variation_bound_and_equality
#check Frankl.Literature.long_increasing_event_upward_variation_bound_and_equality

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_third_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_third_trial_score_bound

#print axioms Frankl.Literature.union_pair_single_pivot_fibre_count_strict_gain
#check Frankl.Literature.union_pair_single_pivot_fibre_count_strict_gain

#print axioms Frankl.Literature.left_modular_join_irreducible_pair_half_bound
#check Frankl.Literature.left_modular_join_irreducible_pair_half_bound

#print axioms Frankl.Literature.long_seven_coordinate_weighted_complete_order_density_bound
#check Frankl.Literature.long_seven_coordinate_weighted_complete_order_density_bound

#print axioms Frankl.Literature.vfc_base_weight_share_from_union_product_certificate
#check Frankl.Literature.vfc_base_weight_share_from_union_product_certificate

#print axioms Frankl.Literature.fc_nonfc_covering_subset_isomorphism_and_empty_erasure
#check Frankl.Literature.fc_nonfc_covering_subset_isomorphism_and_empty_erasure

#print axioms Frankl.Literature.distinct_union_apex_bounds_tent_intersection_card
#check Frankl.Literature.distinct_union_apex_bounds_tent_intersection_card

#print axioms Frankl.Literature.long_analytical_table_g_trial_4_score_bound
#check Frankl.Literature.long_analytical_table_g_trial_4_score_bound

#print axioms Frankl.Literature.long_strict_signs_force_complete_minimizing_order
#check Frankl.Literature.long_strict_signs_force_complete_minimizing_order

#print axioms Frankl.Literature.fc_and_nonfc_covering_preserve_the_claimed_status
#check Frankl.Literature.fc_and_nonfc_covering_preserve_the_claimed_status

#print axioms Frankl.Literature.long_analytic_table_a_region_three_j13_through_j29_ordered_trial_scores
#check Frankl.Literature.long_analytic_table_a_region_three_j13_through_j29_ordered_trial_scores

#print axioms Frankl.Literature.long_generator_class_omissions_eq_internal_edges_and_le_popcount
#check Frankl.Literature.long_generator_class_omissions_eq_internal_edges_and_le_popcount

#print axioms Frankl.Literature.projection_inside_nonfull_pair
#check Frankl.Literature.projection_inside_nonfull_pair

#print axioms Frankl.Literature.long_table_d_stage_zero_block_tightening
#check Frankl.Literature.long_table_d_stage_zero_block_tightening

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_first_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_first_trial_score_bound

#print axioms Frankl.Literature.long_small_downward_shadow_layer_bounds
#check Frankl.Literature.long_small_downward_shadow_layer_bounds

#print axioms Frankl.Literature.counterexample_top_has_two_lower_covers
#check Frankl.Literature.counterexample_top_has_two_lower_covers

#print axioms Frankl.Literature.strict_majority_after_erasing_empty_implies_abundant
#check Frankl.Literature.strict_majority_after_erasing_empty_implies_abundant

#print axioms Frankl.Literature.long_analytical_table_b_second_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_second_trial_compressed_score

#print axioms Frankl.Literature.minimal_counterexample_chain_card_le_principal_filter
#check Frankl.Literature.minimal_counterexample_chain_card_le_principal_filter

#print axioms Frankl.Literature.long_chosen_ideal_generator_classes_and_normalized_prefix_data
#check Frankl.Literature.long_chosen_ideal_generator_classes_and_normalized_prefix_data

#print axioms Frankl.Literature.iso_representing_collection_preserves_fc_nonfc_and_joint_cover
#check Frankl.Literature.iso_representing_collection_preserves_fc_nonfc_and_joint_cover

#print axioms Frankl.Literature.fc_iff_closure_fc
#check Frankl.Literature.fc_iff_closure_fc

#print axioms Frankl.Literature.projected_member_count_eq_freq_of_not_mem_removed
#check Frankl.Literature.projected_member_count_eq_freq_of_not_mem_removed

#print axioms Frankl.Literature.long_analytic_table_b_caps_and_covered_through_five_twentyfourths
#check Frankl.Literature.long_analytic_table_b_caps_and_covered_through_five_twentyfourths

#print axioms Frankl.Literature.longcert_runrows_arbitrary_width_bound
#check Frankl.Literature.longcert_runrows_arbitrary_width_bound

#print axioms Frankl.Literature.longcert_a02_grid_slack_and_ratio_exact
#check Frankl.Literature.longcert_a02_grid_slack_and_ratio_exact

#print axioms Frankl.Literature.doubly_irreducible_principal_filter_exact_half_plus_one
#check Frankl.Literature.doubly_irreducible_principal_filter_exact_half_plus_one

#print axioms Frankl.Literature.long_g01_inherited_ratio_profile_and_cap_interface
#check Frankl.Literature.long_g01_inherited_ratio_profile_and_cap_interface

#print axioms Frankl.Literature.long_ordered_affine_chain_rounds_to_knots
#check Frankl.Literature.long_ordered_affine_chain_rounds_to_knots

#print axioms Frankl.Literature.long_first_fitting_range_and_inherited_boundary_ratio
#check Frankl.Literature.long_first_fitting_range_and_inherited_boundary_ratio

#print axioms Frankl.Literature.nonprivate_basis_support_ge_two_and_coatom_identity
#check Frankl.Literature.nonprivate_basis_support_ge_two_and_coatom_identity

#print axioms Frankl.Literature.binary_entropy_qder_sign_cleared_integer
#check Frankl.Literature.binary_entropy_qder_sign_cleared_integer

#print axioms Frankl.Literature.long_missing_top_augmentation_makes_signs_strict
#check Frankl.Literature.long_missing_top_augmentation_makes_signs_strict

#print axioms Frankl.Literature.maximal_stable_ordered_pair_count_le_stable_pair_count
#check Frankl.Literature.maximal_stable_ordered_pair_count_le_stable_pair_count

#print axioms Frankl.Literature.long_seven_eight_complete_order_exclusion_from_thresholds
#check Frankl.Literature.long_seven_eight_complete_order_exclusion_from_thresholds

#print axioms Frankl.Literature.long_full_cube_compression
#check Frankl.Literature.long_full_cube_compression

#print axioms Frankl.Literature.sum_card_eq_support_sum_freq
#check Frankl.Literature.sum_card_eq_support_sum_freq

#print axioms Frankl.Literature.long_analytical_table_b_fifth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_fifth_trial_compressed_score

#print axioms Frankl.Literature.minimal_counterexample_at_most_one_doubly_irreducible
#check Frankl.Literature.minimal_counterexample_at_most_one_doubly_irreducible

#print axioms Frankl.Literature.missing_generator_three_collection_inclusion_exclusion
#check Frankl.Literature.missing_generator_three_collection_inclusion_exclusion

#print axioms Frankl.Literature.long_analytic_table_a_tail_and_covered_of_all_ordered_trial_blocks
#check Frankl.Literature.long_analytic_table_a_tail_and_covered_of_all_ordered_trial_blocks

#print axioms Frankl.Literature.recursive_incremental_enumeration_is_iso_basis
#check Frankl.Literature.recursive_incremental_enumeration_is_iso_basis

#print axioms Frankl.Literature.freq_sum_lower_bound_with_eq2_bound
#check Frankl.Literature.freq_sum_lower_bound_with_eq2_bound

#print axioms Frankl.Literature.long_analytical_table_b_first_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_first_trial_compressed_score

#print axioms Frankl.Literature.lemma15_failure_event_finset_cover_bound
#check Frankl.Literature.lemma15_failure_event_finset_cover_bound

#print axioms Frankl.Literature.long_scaled_integer_prefix_certificate_bounds_real_leaf
#check Frankl.Literature.long_scaled_integer_prefix_certificate_bounds_real_leaf

#print axioms Frankl.Literature.long_late_section_telescope_and_remainder_bound
#check Frankl.Literature.long_late_section_telescope_and_remainder_bound

#print axioms Frankl.Literature.long_weighted_row_sum_bound_of_relative_ideals
#check Frankl.Literature.long_weighted_row_sum_bound_of_relative_ideals

#print axioms Frankl.Literature.binomial_upper_tail_ge_half_bound
#check Frankl.Literature.binomial_upper_tail_ge_half_bound

#print axioms Frankl.Literature.long_finite_cut_average_and_tail_reduction
#check Frankl.Literature.long_finite_cut_average_and_tail_reduction

#print axioms Frankl.Literature.po_rational_weighted_frequency_iff_signed_balance
#check Frankl.Literature.po_rational_weighted_frequency_iff_signed_balance

#print axioms Frankl.Literature.long_g_scalar_profile_bounds_31_through_35
#check Frankl.Literature.long_g_scalar_profile_bounds_31_through_35

#print axioms Frankl.Literature.fc_chain_reachable_target_card_le
#check Frankl.Literature.fc_chain_reachable_target_card_le

#print axioms Frankl.Literature.minimal_counterexample_meet_irreducible_not_below_join_irreducible
#check Frankl.Literature.minimal_counterexample_meet_irreducible_not_below_join_irreducible

#print axioms Frankl.Literature.long_analytical_six_table_coverage_from_residual_ranges
#check Frankl.Literature.long_analytical_six_table_coverage_from_residual_ranges

#print axioms Frankl.Literature.long_analytic_table_e_caps_and_e_c_residual_tails
#check Frankl.Literature.long_analytic_table_e_caps_and_e_c_residual_tails

#print axioms Frankl.Literature.long_integer_knot_aggregate_cut_interpolation
#check Frankl.Literature.long_integer_knot_aggregate_cut_interpolation

#print axioms Frankl.Literature.minimal_counterexample_join_irreducible_below_majority_of_meet_irreducibles
#check Frankl.Literature.minimal_counterexample_join_irreducible_below_majority_of_meet_irreducibles

#print axioms Frankl.Literature.long_dyadic_popcount_and_truncated_coefficient_chord
#check Frankl.Literature.long_dyadic_popcount_and_truncated_coefficient_chord

#print axioms Frankl.Literature.long_dyadic_block_reciprocal_chord_summation
#check Frankl.Literature.long_dyadic_block_reciprocal_chord_summation

#print axioms Frankl.Literature.long_analytical_table_g_trial_3_score_bound
#check Frankl.Literature.long_analytical_table_g_trial_3_score_bound

#print axioms Frankl.Literature.long_gridnum_knot_membership_iff
#check Frankl.Literature.long_gridnum_knot_membership_iff

#print axioms Frankl.Literature.tail_weighted_prefix_sum_identity
#check Frankl.Literature.tail_weighted_prefix_sum_identity

#print axioms Frankl.Literature.long_analytic_table_a_tail_of_trials_after_region_zero_prefix_eighteen
#check Frankl.Literature.long_analytic_table_a_tail_of_trials_after_region_zero_prefix_eighteen

#print axioms Frankl.Literature.long_small_shadow_weighted_section_score_caps
#check Frankl.Literature.long_small_shadow_weighted_section_score_caps

#print axioms Frankl.Literature.long_analytical_table_g_second_trial_score_of_defect_lines
#check Frankl.Literature.long_analytical_table_g_second_trial_score_of_defect_lines

#print axioms Frankl.Literature.long_dyadic_defect_of_exact_affine_endpoint_tests
#check Frankl.Literature.long_dyadic_defect_of_exact_affine_endpoint_tests

#print axioms Frankl.Literature.negative_share_search_false_implies_nonnegative_share
#check Frankl.Literature.negative_share_search_false_implies_nonnegative_share

#print axioms Frankl.Literature.long_signed_threshold_chain_propagation
#check Frankl.Literature.long_signed_threshold_chain_propagation

#print axioms Frankl.Literature.two_support_rigidity_residual_count_ge_seven
#check Frankl.Literature.two_support_rigidity_residual_count_ge_seven

#print axioms Frankl.Literature.uc_coordinate_erase_image
#check Frankl.Literature.uc_coordinate_erase_image

#print axioms Frankl.Literature.long_table_d_first_affine_defect_improvement
#check Frankl.Literature.long_table_d_first_affine_defect_improvement

#print axioms Frankl.Literature.long_analytical_table_b_third_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_third_trial_compressed_score

#print axioms Frankl.Literature.ssn_false_nonnegative_share_of_fc_closed_uc_family
#check Frankl.Literature.ssn_false_nonnegative_share_of_fc_closed_uc_family

#print axioms Frankl.Literature.long_analytic_table_a_tail_of_remaining_ordered_trials
#check Frankl.Literature.long_analytic_table_a_tail_of_remaining_ordered_trials

#print axioms Frankl.Literature.long_real_mixture_coefficient_tail_cap_from_bit_sums
#check Frankl.Literature.long_real_mixture_coefficient_tail_cap_from_bit_sums

#print axioms Frankl.Literature.long_table_d_integer_cut_expansion
#check Frankl.Literature.long_table_d_integer_cut_expansion

#print axioms Frankl.Literature.section8_pointwise_cut_indicator_identity
#check Frankl.Literature.section8_pointwise_cut_indicator_identity

#print axioms Frankl.Literature.minimal_counterexample_incomparables_of_internal_element_not_chain
#check Frankl.Literature.minimal_counterexample_incomparables_of_internal_element_not_chain

#print axioms Frankl.Literature.long_dyadic_boundary_arithmetic_and_lower_bounds
#check Frankl.Literature.long_dyadic_boundary_arithmetic_and_lower_bounds

#print axioms Frankl.Literature.long_monotone_superlevel_variation_and_equality
#check Frankl.Literature.long_monotone_superlevel_variation_and_equality

#print axioms Frankl.Literature.long_theorem_two_from_local_six_row_law
#check Frankl.Literature.long_theorem_two_from_local_six_row_law

#print axioms Frankl.Literature.long_finite_cube_capped_boundary_sub_two_truncated_mass
#check Frankl.Literature.long_finite_cube_capped_boundary_sub_two_truncated_mass

#print axioms Frankl.Literature.separating_monotone_of_finset_subset
#check Frankl.Literature.separating_monotone_of_finset_subset

#print axioms Frankl.Literature.long_analytic_table_a_first_trial_defect_line_transfer
#check Frankl.Literature.long_analytic_table_a_first_trial_defect_line_transfer

#print axioms Frankl.Literature.psi_integer_normalization_eq_real_recurrence
#check Frankl.Literature.psi_integer_normalization_eq_real_recurrence

#print axioms Frankl.Literature.long_analytical_table_g_trials_8_and_9_score_bounds
#check Frankl.Literature.long_analytical_table_g_trials_8_and_9_score_bounds

#print axioms Frankl.Literature.long_real_equation_nine_from_local_threshold_scores
#check Frankl.Literature.long_real_equation_nine_from_local_threshold_scores

#print axioms Frankl.Literature.long_analytic_table_a_four_region_threshold_coverage
#check Frankl.Literature.long_analytic_table_a_four_region_threshold_coverage

#print axioms Frankl.Literature.closure_agreement_preserves_forces_support_winner
#check Frankl.Literature.closure_agreement_preserves_forces_support_winner

#print axioms Frankl.Literature.longcert_scan_output_getd_source_index
#check Frankl.Literature.longcert_scan_output_getd_source_index

#print axioms Frankl.Literature.five_private_coordinates_nonempty_on_member
#check Frankl.Literature.five_private_coordinates_nonempty_on_member

#print axioms Frankl.Literature.long_aligned_dyadic_block_popcount_identity_and_increment_bounds
#check Frankl.Literature.long_aligned_dyadic_block_popcount_identity_and_increment_bounds

#print axioms Frankl.Literature.long_analytical_table_b_tail_of_trials_from_twenty_four
#check Frankl.Literature.long_analytical_table_b_tail_of_trials_from_twenty_four

#print axioms Frankl.Literature.long_grouped_monotone_support_inequality
#check Frankl.Literature.long_grouped_monotone_support_inequality

#print axioms Frankl.Literature.union_representation_counts_positive_and_sum
#check Frankl.Literature.union_representation_counts_positive_and_sum

#print axioms Frankl.Literature.empty_erase_preserves_forces_support_winner
#check Frankl.Literature.empty_erase_preserves_forces_support_winner

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_ninth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_ninth_trial_score_bound

#print axioms Frankl.Literature.finite_iid_bar_product_expectation
#check Frankl.Literature.finite_iid_bar_product_expectation

#print axioms Frankl.Literature.long_actual_profile_and_bit_sum_certificate_leaf_soundness
#check Frankl.Literature.long_actual_profile_and_bit_sum_certificate_leaf_soundness

#print axioms Frankl.Literature.cov_all_of_irred_subfamily_same_closure
#check Frankl.Literature.cov_all_of_irred_subfamily_same_closure

#print axioms Frankl.Literature.long_analytic_table_a_twenty_block_aligned_grid
#check Frankl.Literature.long_analytic_table_a_twenty_block_aligned_grid

#print axioms Frankl.Literature.frankl_weighted_average_criterion
#check Frankl.Literature.frankl_weighted_average_criterion

#print axioms Frankl.Literature.long_analytical_table_g_trial_7_score_bound
#check Frankl.Literature.long_analytical_table_g_trial_7_score_bound

#print axioms Frankl.Literature.long_table_d_stage_one_block_tightening
#check Frankl.Literature.long_table_d_stage_one_block_tightening

#print axioms Frankl.Literature.generated_member_outside_assembles_subfamily_omitting_self
#check Frankl.Literature.generated_member_outside_assembles_subfamily_omitting_self

#print axioms Frankl.Literature.long_proposition_six_chosen_section_ideal_cut_bound
#check Frankl.Literature.long_proposition_six_chosen_section_ideal_cut_bound

#print axioms Frankl.Literature.hypercube_union_coverage_and_disjoint_bases
#check Frankl.Literature.hypercube_union_coverage_and_disjoint_bases

#print axioms Frankl.Literature.long_analytic_table_a_region_three_j0_through_j12_ordered_trial_scores
#check Frankl.Literature.long_analytic_table_a_region_three_j0_through_j12_ordered_trial_scores

#print axioms Frankl.Literature.critical_pair_missing_point_frequency_lower_bound
#check Frankl.Literature.critical_pair_missing_point_frequency_lower_bound

#print axioms Frankl.Literature.longcert_a02_first_left_box_and_scan_witness
#check Frankl.Literature.longcert_a02_first_left_box_and_scan_witness

#print axioms Frankl.Literature.cycle_member_proper_subsets_are_realized_intersections
#check Frankl.Literature.cycle_member_proper_subsets_are_realized_intersections

#print axioms Frankl.Literature.frankl_of_nonnegative_hyper_shares
#check Frankl.Literature.frankl_of_nonnegative_hyper_shares

#print axioms Frankl.Literature.long_complete_order_exclusion_from_local_six_row_law
#check Frankl.Literature.long_complete_order_exclusion_from_local_six_row_law

#print axioms Frankl.Literature.long_analytic_small_mass_caps_for_tables_d_g_b
#check Frankl.Literature.long_analytic_small_mass_caps_for_tables_d_g_b

#print axioms Frankl.Literature.long_dyadic_defect_nested_normalization
#check Frankl.Literature.long_dyadic_defect_nested_normalization

#print axioms Frankl.Literature.min_card_antichain_member_singleton_extension_in_min_upper_shade
#check Frankl.Literature.min_card_antichain_member_singleton_extension_in_min_upper_shade

#print axioms Frankl.Literature.generated_biunion_family_is_union_closed
#check Frankl.Literature.generated_biunion_family_is_union_closed

#print axioms Frankl.Literature.long_analytical_mixed_aligned_score_of_grouped_endpoints
#check Frankl.Literature.long_analytical_mixed_aligned_score_of_grouped_endpoints

#print axioms Frankl.Literature.long_six_bit_first_section_triple_count_bound
#check Frankl.Literature.long_six_bit_first_section_triple_count_bound

#print axioms Frankl.Literature.separating_iff_without_element_unions_ne
#check Frankl.Literature.separating_iff_without_element_unions_ne

#print axioms Frankl.Literature.forces_support_winner_iff_erase_empty
#check Frankl.Literature.forces_support_winner_iff_erase_empty

#print axioms Frankl.Literature.long_analytical_table_b_twelfth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_twelfth_trial_compressed_score

#print axioms Frankl.Literature.longcert_d_row_endpoint_ratio_precondition
#check Frankl.Literature.longcert_d_row_endpoint_ratio_precondition

#print axioms Frankl.Literature.lemma5_weighted_concavity_redistribution_core
#check Frankl.Literature.lemma5_weighted_concavity_redistribution_core

#print axioms Frankl.Literature.sublattice_member_eq_least_union_biUnion_least_containers
#check Frankl.Literature.sublattice_member_eq_least_union_biUnion_least_containers

#print axioms Frankl.Literature.long_table_d_fourth_affine_defect_improvement
#check Frankl.Literature.long_table_d_fourth_affine_defect_improvement

#print axioms Frankl.Literature.long_linear_defect_criterion_and_table_a_first_range
#check Frankl.Literature.long_linear_defect_criterion_and_table_a_first_range

#print axioms Frankl.Literature.long_dyadic_defect_lower_envelope_and_affine_interval
#check Frankl.Literature.long_dyadic_defect_lower_envelope_and_affine_interval

#print axioms Frankl.Literature.long_integer_block_reciprocal_chord_summation
#check Frankl.Literature.long_integer_block_reciprocal_chord_summation

#print axioms Frankl.Literature.long_analytic_integer_row_combination_cancellation_and_range_evaluation
#check Frankl.Literature.long_analytic_integer_row_combination_cancellation_and_range_evaluation

#print axioms Frankl.Literature.long_analytical_table_g_trials_5_and_6_score_bounds
#check Frankl.Literature.long_analytical_table_g_trials_5_and_6_score_bounds

#print axioms Frankl.Literature.long_normalized_integer_row_two_endpoint_score_principle
#check Frankl.Literature.long_normalized_integer_row_two_endpoint_score_principle

#print axioms Frankl.Literature.long_sum_sign_transfer_and_column_with_capped_boundary
#check Frankl.Literature.long_sum_sign_transfer_and_column_with_capped_boundary

#print axioms Frankl.Literature.long_table_g_cap_of_aligned_knot_strict_cut_contradiction
#check Frankl.Literature.long_table_g_cap_of_aligned_knot_strict_cut_contradiction

#print axioms Frankl.Literature.long_table_d_third_affine_defect_improvement
#check Frankl.Literature.long_table_d_third_affine_defect_improvement

#print axioms Frankl.Literature.long_zero_cross_transfer_forces_stopped_prefix_saturation
#check Frankl.Literature.long_zero_cross_transfer_forces_stopped_prefix_saturation

#print axioms Frankl.Literature.long_exact_signed_endpoints_imply_interpolated_score_bound
#check Frankl.Literature.long_exact_signed_endpoints_imply_interpolated_score_bound

#print axioms Frankl.Literature.minimal_hitting_set_card_power_bound
#check Frankl.Literature.minimal_hitting_set_card_power_bound

#print axioms Frankl.Literature.card_no_strict_subset_between_bounded_and_fixed_rank_families
#check Frankl.Literature.card_no_strict_subset_between_bounded_and_fixed_rank_families

#print axioms Frankl.Literature.long_dyadic_boundary_paired_fifth_density_bound
#check Frankl.Literature.long_dyadic_boundary_paired_fifth_density_bound

#print axioms Frankl.Literature.long_generator_mass_and_omission_aggregation
#check Frankl.Literature.long_generator_mass_and_omission_aggregation

#print axioms Frankl.Literature.finite_prefix_mixture_expectation_mem_unit_interval
#check Frankl.Literature.finite_prefix_mixture_expectation_mem_unit_interval

#print axioms Frankl.Literature.realised_intersections_closed_under_binary_inter
#check Frankl.Literature.realised_intersections_closed_under_binary_inter

#print axioms Frankl.Literature.longcert_node_inclusive_split_child_coverage
#check Frankl.Literature.longcert_node_inclusive_split_child_coverage

#print axioms Frankl.Literature.long_early_threshold_caps_from_local_six_row_law
#check Frankl.Literature.long_early_threshold_caps_from_local_six_row_law

#print axioms Frankl.Literature.getnfc_pending_computations_terminate
#check Frankl.Literature.getnfc_pending_computations_terminate

#print axioms Frankl.Literature.ideal_family_has_rare_vertex
#check Frankl.Literature.ideal_family_has_rare_vertex

#print axioms Frankl.Literature.positive_weighted_share_yields_support_abundant
#check Frankl.Literature.positive_weighted_share_yields_support_abundant

#print axioms Frankl.Literature.longcert_append_singleton_getd_below_length
#check Frankl.Literature.longcert_append_singleton_getd_below_length

#print axioms Frankl.Literature.long_executable_grouped_integer_support_with_shift
#check Frankl.Literature.long_executable_grouped_integer_support_with_shift

#print axioms Frankl.Literature.fiber_cover_excludes_a_problematic_member
#check Frankl.Literature.fiber_cover_excludes_a_problematic_member

#print axioms Frankl.Literature.irreducible_families_eq_of_equal_generated_union_closure
#check Frankl.Literature.irreducible_families_eq_of_equal_generated_union_closure

#print axioms Frankl.Literature.long_analytical_table_g_first_trial_score_bound
#check Frankl.Literature.long_analytical_table_g_first_trial_score_bound

#print axioms Frankl.Literature.long_integer_grouped_monotone_support_with_shift
#check Frankl.Literature.long_integer_grouped_monotone_support_with_shift

#print axioms Frankl.Literature.long_dyadic_endpoint_tests_bound_adjusted_cut_mixture
#check Frankl.Literature.long_dyadic_endpoint_tests_bound_adjusted_cut_mixture

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_eighth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_eighth_trial_score_bound

#print axioms Frankl.Literature.long_section8_cut_probability_cumulative_emix_identity
#check Frankl.Literature.long_section8_cut_probability_cumulative_emix_identity

#print axioms Frankl.Literature.long_aligned_endpoint_rate_shifts_and_increment_bounds
#check Frankl.Literature.long_aligned_endpoint_rate_shifts_and_increment_bounds

#print axioms Frankl.Literature.join_irreducible_remains_in_deleted_subposet
#check Frankl.Literature.join_irreducible_remains_in_deleted_subposet

#print axioms Frankl.Literature.longcert_a15_first_left_leaf_cut_evidence
#check Frankl.Literature.longcert_a15_first_left_leaf_cut_evidence

#print axioms Frankl.Literature.long_finite_boundary_layer_identity
#check Frankl.Literature.long_finite_boundary_layer_identity

#print axioms Frankl.Literature.long_pair_compression_oriented_square_contraction
#check Frankl.Literature.long_pair_compression_oriented_square_contraction

#print axioms Frankl.Literature.tilted_union_support_fibre_pair_counts
#check Frankl.Literature.tilted_union_support_fibre_pair_counts

#print axioms Frankl.Literature.long_single_coordinate_cube_compression
#check Frankl.Literature.long_single_coordinate_cube_compression

#print axioms Frankl.Literature.fixed_exterior_trace_admissible
#check Frankl.Literature.fixed_exterior_trace_admissible

#print axioms Frankl.Literature.long_analytical_table_b_fourth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_fourth_trial_compressed_score

#print axioms Frankl.Literature.minimal_two_good_realizes_every_trace
#check Frankl.Literature.minimal_two_good_realizes_every_trace

#print axioms Frankl.Literature.long_signed_profile_endpoint_scaling_soundness
#check Frankl.Literature.long_signed_profile_endpoint_scaling_soundness

#print axioms Frankl.Literature.long_analytical_table_b_tail
#check Frankl.Literature.long_analytical_table_b_tail

#print axioms Frankl.Literature.flexible_noncovered_member_trace_count_two_le
#check Frankl.Literature.flexible_noncovered_member_trace_count_two_le

#print axioms Frankl.Literature.maximal_independent_extension_injective_on_left_trace
#check Frankl.Literature.maximal_independent_extension_injective_on_left_trace

#print axioms Frankl.Literature.long_six_bit_row_count_identity_and_weighted_score_bound
#check Frankl.Literature.long_six_bit_row_count_identity_and_weighted_score_bound

#print axioms Frankl.Literature.hu_staircase_coordinate_avoiding_unions
#check Frankl.Literature.hu_staircase_coordinate_avoiding_unions

#print axioms Frankl.Literature.admissible_nat_share_certificate_yields_union_abundant
#check Frankl.Literature.admissible_nat_share_certificate_yields_union_abundant

#print axioms Frankl.Literature.long_dyadic_boundary_quarter_identities_and_c_e_ratios
#check Frankl.Literature.long_dyadic_boundary_quarter_identities_and_c_e_ratios

#print axioms Frankl.Literature.long_finite_threshold_score_lift_and_mass_sign_bridge
#check Frankl.Literature.long_finite_threshold_score_lift_and_mass_sign_bridge

#print axioms Frankl.Literature.minimal_separating_counterexample_card_odd
#check Frankl.Literature.minimal_separating_counterexample_card_odd

#print axioms Frankl.Literature.long_table_d_stage_three_block_tightening
#check Frankl.Literature.long_table_d_stage_three_block_tightening

#print axioms Frankl.Literature.dyadic_popcount_prefix_sum_identity
#check Frankl.Literature.dyadic_popcount_prefix_sum_identity

#print axioms Frankl.Literature.scaled_random_bipartite_bad_mass_le_tail
#check Frankl.Literature.scaled_random_bipartite_bad_mass_le_tail

#print axioms Frankl.Literature.long_table_c_residual_finite_cut_reduction_to_leading_masses
#check Frankl.Literature.long_table_c_residual_finite_cut_reduction_to_leading_masses

#print axioms Frankl.Literature.long_uniform_score_after_truncated_boundary_transfer
#check Frankl.Literature.long_uniform_score_after_truncated_boundary_transfer

#print axioms Frankl.Literature.generator_count_growth_on_adjunction
#check Frankl.Literature.generator_count_growth_on_adjunction

#print axioms Frankl.Literature.exists_negative_set_share_of_negative_frequency_share
#check Frankl.Literature.exists_negative_set_share_of_negative_frequency_share

#print axioms Frankl.Literature.long_a_b_c_e_covered_from_initial_caps_and_later_tails
#check Frankl.Literature.long_a_b_c_e_covered_from_initial_caps_and_later_tails

#print axioms Frankl.Literature.meet_image_injective_above_join_under_interval_modularity
#check Frankl.Literature.meet_image_injective_above_join_under_interval_modularity

#print axioms Frankl.Literature.singleton_absent_has_distinct_dominator
#check Frankl.Literature.singleton_absent_has_distinct_dominator

#print axioms Frankl.Literature.uniform_share_certificate_for_four_set_vfc
#check Frankl.Literature.uniform_share_certificate_for_four_set_vfc

#print axioms Frankl.Literature.prop5_fc_inequalities_valid_for_closed_support
#check Frankl.Literature.prop5_fc_inequalities_valid_for_closed_support

#print axioms Frankl.Literature.cor51_bx_disjoint_trace_threshold_lower_bound
#check Frankl.Literature.cor51_bx_disjoint_trace_threshold_lower_bound

#print axioms Frankl.Literature.saturated_boolean_fibers_from_five_private_coordinates
#check Frankl.Literature.saturated_boolean_fibers_from_five_private_coordinates

#print axioms Frankl.Literature.long_dyadic_averaged_defect_interval_lift
#check Frankl.Literature.long_dyadic_averaged_defect_interval_lift

#print axioms Frankl.Literature.long_projected_threshold_score_and_next_pivot_geometry
#check Frankl.Literature.long_projected_threshold_score_and_next_pivot_geometry

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_second_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_second_trial_score_bound

#print axioms Frankl.Literature.long_cut_tau_split_weight_identity
#check Frankl.Literature.long_cut_tau_split_weight_identity

#print axioms Frankl.Literature.square_le_of_le_nat_sqrt
#check Frankl.Literature.square_le_of_le_nat_sqrt

#print axioms Frankl.Literature.long_table_g_ordered_trial_boxes_imply_strict_cut_contradiction
#check Frankl.Literature.long_table_g_ordered_trial_boxes_imply_strict_cut_contradiction

#print axioms Frankl.Literature.chord_crossmul_forces_right_secant_le
#check Frankl.Literature.chord_crossmul_forces_right_secant_le

#print axioms Frankl.Literature.long_dyadic_profile_iff_increasing_event_bound
#check Frankl.Literature.long_dyadic_profile_iff_increasing_event_bound

#print axioms Frankl.Literature.uniform_prefix_fiber_card_of_coordinate_lift
#check Frankl.Literature.uniform_prefix_fiber_card_of_coordinate_lift

#print axioms Frankl.Literature.long_analytical_table_b_seventeenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_seventeenth_trial_compressed_score

#print axioms Frankl.Literature.long_bounded_half_interval_twice_popcount_sum_bound
#check Frankl.Literature.long_bounded_half_interval_twice_popcount_sum_bound

#print axioms Frankl.Literature.longcert_goodcuts_sparse_to_dense_normalized_sum
#check Frankl.Literature.longcert_goodcuts_sparse_to_dense_normalized_sum

#print axioms Frankl.Literature.family_share_eq_double_weight_minus_total_card
#check Frankl.Literature.family_share_eq_double_weight_minus_total_card

#print axioms Frankl.Literature.incremental_filtered_product_enumeration
#check Frankl.Literature.incremental_filtered_product_enumeration

#print axioms Frankl.Literature.long_table_e_exact_adjusted_tail_and_six_mass_reduction
#check Frankl.Literature.long_table_e_exact_adjusted_tail_and_six_mass_reduction

#print axioms Frankl.Literature.upper_interval_half_bound_of_top_join_card_le
#check Frankl.Literature.upper_interval_half_bound_of_top_join_card_le

#print axioms Frankl.Literature.long_seven_coordinate_chosen_first_section_score_bound
#check Frankl.Literature.long_seven_coordinate_chosen_first_section_score_bound

#print axioms Frankl.Literature.meet_closed_coat_union_low_frequency_witness
#check Frankl.Literature.meet_closed_coat_union_low_frequency_witness

#print axioms Frankl.Literature.long_analytical_table_g_trial_13_score_bound
#check Frankl.Literature.long_analytical_table_g_trial_13_score_bound

#print axioms Frankl.Literature.long_partition_conclusion_from_separated_weighted_cube_case
#check Frankl.Literature.long_partition_conclusion_from_separated_weighted_cube_case

#print axioms Frankl.Literature.long_shadow_generator_sign_and_truncation_antitone
#check Frankl.Literature.long_shadow_generator_sign_and_truncation_antitone

#print axioms Frankl.Literature.longcert_a01_scaled_cut_matrix_and_dp_bound
#check Frankl.Literature.longcert_a01_scaled_cut_matrix_and_dp_bound

#print axioms Frankl.Literature.long_table_e_six_mass_exact_linear_certificate
#check Frankl.Literature.long_table_e_six_mass_exact_linear_certificate

#print axioms Frankl.Literature.long_forcing_event_boundary_equality_gives_optimal_complement
#check Frankl.Literature.long_forcing_event_boundary_equality_gives_optimal_complement

#print axioms Frankl.Literature.long_table_d_stage_four_block_tightening
#check Frankl.Literature.long_table_d_stage_four_block_tightening

#print axioms Frankl.Literature.long_analytical_table_b_ninth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_ninth_trial_compressed_score

#print axioms Frankl.Literature.minimal_counterexample_meet_irreducible_has_exact_half_filter_below
#check Frankl.Literature.minimal_counterexample_meet_irreducible_has_exact_half_filter_below

#print axioms Frankl.Literature.long_analytic_table_a_tail_of_trials_after_region_zero_prefix_nine
#check Frankl.Literature.long_analytic_table_a_tail_of_trials_after_region_zero_prefix_nine

#print axioms Frankl.Literature.union_closed_union_point_slice
#check Frankl.Literature.union_closed_union_point_slice

#print axioms Frankl.Literature.long_twin_erasure_partition_algebra_lift
#check Frankl.Literature.long_twin_erasure_partition_algebra_lift

#print axioms Frankl.Literature.long_weighted_section_row_partition_identity
#check Frankl.Literature.long_weighted_section_row_partition_identity

#print axioms Frankl.Literature.long_terminal_cap_and_first_omitted_difference
#check Frankl.Literature.long_terminal_cap_and_first_omitted_difference

#print axioms Frankl.Literature.long_g_scalar_profile_bounds_13_through_20
#check Frankl.Literature.long_g_scalar_profile_bounds_13_through_20

#print axioms Frankl.Literature.longcert_a09_depth5_ratio_tightness_witness
#check Frankl.Literature.longcert_a09_depth5_ratio_tightness_witness

#print axioms Frankl.Literature.optimal_trace_intersection_singleton_and_full_union
#check Frankl.Literature.optimal_trace_intersection_singleton_and_full_union

#print axioms Frankl.Literature.three_trace_normal_form_on_missing_coordinates
#check Frankl.Literature.three_trace_normal_form_on_missing_coordinates

#print axioms Frankl.Literature.long_cube_coordinate_update_directional_variation
#check Frankl.Literature.long_cube_coordinate_update_directional_variation

#print axioms Frankl.Literature.long_analytic_table_g_full_cap
#check Frankl.Literature.long_analytic_table_g_full_cap

#print axioms Frankl.Literature.minimal_counterexample_join_irreducible_below_two_meet_irreducibles
#check Frankl.Literature.minimal_counterexample_join_irreducible_below_two_meet_irreducibles

#print axioms Frankl.Literature.d_farkas_dual_certificate_infeasible
#check Frankl.Literature.d_farkas_dual_certificate_infeasible

#print axioms Frankl.Literature.exists_irreducible_subfamily_same_generated_closure
#check Frankl.Literature.exists_irreducible_subfamily_same_generated_closure

#print axioms Frankl.Literature.ideal_deletion_preserves_ideal
#check Frankl.Literature.ideal_deletion_preserves_ideal

#print axioms Frankl.Literature.hyper_share_eq_projection_share_of_zero_on_base
#check Frankl.Literature.hyper_share_eq_projection_share_of_zero_on_base

#print axioms Frankl.Literature.finite_tail_union_strict_descent_of_uc
#check Frankl.Literature.finite_tail_union_strict_descent_of_uc

#print axioms Frankl.Literature.long_cert_scan_runrows_width_and_a01_getd
#check Frankl.Literature.long_cert_scan_runrows_width_and_a01_getd

#print axioms Frankl.Literature.longcert_a08_grid_slack_and_ratio_exact
#check Frankl.Literature.longcert_a08_grid_slack_and_ratio_exact

#print axioms Frankl.Literature.critical_pair_parity_and_double_presence_lower_bound
#check Frankl.Literature.critical_pair_parity_and_double_presence_lower_bound

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_fourteenth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_fourteenth_trial_score_bound

#print axioms Frankl.Literature.three_trace_layer_closure_and_exact_counts
#check Frankl.Literature.three_trace_layer_closure_and_exact_counts

#print axioms Frankl.Literature.long_unprefixed_column_estimate_all_truncations
#check Frankl.Literature.long_unprefixed_column_estimate_all_truncations

#print axioms Frankl.Literature.long_table_a_first_range_finite_cut_le_cap
#check Frankl.Literature.long_table_a_first_range_finite_cut_le_cap

#print axioms Frankl.Literature.long_ordered_real_chain_reaches_compatible_certificate_leaf
#check Frankl.Literature.long_ordered_real_chain_reaches_compatible_certificate_leaf

#print axioms Frankl.Literature.long_uniform_normalized_finite_cut_with_terminal_defect
#check Frankl.Literature.long_uniform_normalized_finite_cut_with_terminal_defect

#print axioms Frankl.Literature.long_capped_reciprocal_and_absolute_drop_layer_identities
#check Frankl.Literature.long_capped_reciprocal_and_absolute_drop_layer_identities

#print axioms Frankl.Literature.long_dyadic_boundary_coefficient_ratios
#check Frankl.Literature.long_dyadic_boundary_coefficient_ratios

#print axioms Frankl.Literature.cleared_denominator_exponential_eventually_crosses_fixed_threshold
#check Frankl.Literature.cleared_denominator_exponential_eventually_crosses_fixed_threshold

#print axioms Frankl.Literature.long_analytical_table_g_first_trial_averaged_defect_lines
#check Frankl.Literature.long_analytical_table_g_first_trial_averaged_defect_lines

#print axioms Frankl.Literature.long_theorem_two_reduction_to_actual_early_uniform_scores
#check Frankl.Literature.long_theorem_two_reduction_to_actual_early_uniform_scores

#print axioms Frankl.Literature.long_table_b_g_shared_knot_popcount_prefixes
#check Frankl.Literature.long_table_b_g_shared_knot_popcount_prefixes

#print axioms Frankl.Literature.lemma14_lower_layer_upward_shade_antichain
#check Frankl.Literature.lemma14_lower_layer_upward_shade_antichain

#print axioms Frankl.Literature.uniform_pair_union_frequency_count
#check Frankl.Literature.uniform_pair_union_frequency_count

#print axioms Frankl.Literature.minimal_subset_step_witness
#check Frankl.Literature.minimal_subset_step_witness

#print axioms Frankl.Literature.long_grouped_integer_row_residual_implies_scaled_endpoint
#check Frankl.Literature.long_grouped_integer_row_residual_implies_scaled_endpoint

#print axioms Frankl.Literature.merge_two_nonzero_support_points_decreases_card
#check Frankl.Literature.merge_two_nonzero_support_points_decreases_card

#print axioms Frankl.Literature.irreducible_unique_of_mutually_dependent_families
#check Frankl.Literature.irreducible_unique_of_mutually_dependent_families

#print axioms Frankl.Literature.iso_cover_filtered_product_of_incremented_count
#check Frankl.Literature.iso_cover_filtered_product_of_incremented_count

#print axioms Frankl.Literature.finite_chi_square_expansion_identity
#check Frankl.Literature.finite_chi_square_expansion_identity

#print axioms Frankl.Literature.deleting_element_leaves_lattice_iff_unique_cover
#check Frankl.Literature.deleting_element_leaves_lattice_iff_unique_cover

#print axioms Frankl.Literature.cube_z_bound_to_y_bound_tail
#check Frankl.Literature.cube_z_bound_to_y_bound_tail

#print axioms Frankl.Literature.long_weighted_complementation_mass_and_sign_transport
#check Frankl.Literature.long_weighted_complementation_mass_and_sign_transport

#print axioms Frankl.Literature.pair_union_image_card_le_of_union_closed
#check Frankl.Literature.pair_union_image_card_le_of_union_closed

#print axioms Frankl.Literature.long_concrete_zero_truncation_stopped_prefix_and_empty_equality
#check Frankl.Literature.long_concrete_zero_truncation_stopped_prefix_and_empty_equality

#print axioms Frankl.Literature.height_two_union_closed_extremal_bound
#check Frankl.Literature.height_two_union_closed_extremal_bound

#print axioms Frankl.Literature.long_aligned_rate_correction_and_affine_multiplier_chord
#check Frankl.Literature.long_aligned_rate_correction_and_affine_multiplier_chord

#print axioms Frankl.Literature.longcert_rows_getd_mem_take_of_lt_le
#check Frankl.Literature.longcert_rows_getd_mem_take_of_lt_le

#print axioms Frankl.Literature.large_single_trace_fiber_two_members_differ_outside_special_point
#check Frankl.Literature.large_single_trace_fiber_two_members_differ_outside_special_point

#print axioms Frankl.Literature.long_six_covered_ranges_imply_local_score_law
#check Frankl.Literature.long_six_covered_ranges_imply_local_score_law

#print axioms Frankl.Literature.minimal_counterexample_internal_element_has_three_incomparables
#check Frankl.Literature.minimal_counterexample_internal_element_has_three_incomparables

#print axioms Frankl.Literature.longcert_a06_first_left_leaf_cut_evidence
#check Frankl.Literature.longcert_a06_first_left_leaf_cut_evidence

#print axioms Frankl.Literature.longcert_runrows_bridge_last_index
#check Frankl.Literature.longcert_runrows_bridge_last_index

#print axioms Frankl.Literature.cor_4_1_threshold_count_combination
#check Frankl.Literature.cor_4_1_threshold_count_combination

#print axioms Frankl.Literature.long_zero_truncation_raw_transfer_row_bound
#check Frankl.Literature.long_zero_truncation_raw_transfer_row_bound

#print axioms Frankl.Literature.averaging_bound_from_bounded_high_left_traces
#check Frankl.Literature.averaging_bound_from_bounded_high_left_traces

#print axioms Frankl.Literature.long_finite_profile_endpoint_tests_certify_dyadic_ratio
#check Frankl.Literature.long_finite_profile_endpoint_tests_certify_dyadic_ratio

#print axioms Frankl.Literature.integer_weighted_markov_high_parameter_mass_le_tenth
#check Frankl.Literature.integer_weighted_markov_high_parameter_mass_le_tenth

#print axioms Frankl.Literature.long_analytical_table_b_tail_of_remaining_ordered_trials
#check Frankl.Literature.long_analytical_table_b_tail_of_remaining_ordered_trials

#print axioms Frankl.Literature.minimal_counterexample_join_irreducible_two_cover_extension
#check Frankl.Literature.minimal_counterexample_join_irreducible_two_cover_extension

#print axioms Frankl.Literature.long_analytic_table_c_full_cap_and_covered
#check Frankl.Literature.long_analytic_table_c_full_cap_and_covered

#print axioms Frankl.Literature.antichain_member_disjoint_from_level_upper_shade
#check Frankl.Literature.antichain_member_disjoint_from_level_upper_shade

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_thirteenth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_thirteenth_trial_score_bound

#print axioms Frankl.Literature.four_member_private_cover_six_chain_dichotomy
#check Frankl.Literature.four_member_private_cover_six_chain_dichotomy

#print axioms Frankl.Literature.long_actual_dyadic_cut_aggregate_bound
#check Frankl.Literature.long_actual_dyadic_cut_aggregate_bound

#print axioms Frankl.Literature.long_saturated_projection_preserves_weighted_induction_hypotheses
#check Frankl.Literature.long_saturated_projection_preserves_weighted_induction_hypotheses

#print axioms Frankl.Literature.incremental_relation_preserved_by_injective_image
#check Frankl.Literature.incremental_relation_preserved_by_injective_image

#print axioms Frankl.Literature.doubly_irreducible_has_doubly_reducible_above
#check Frankl.Literature.doubly_irreducible_has_doubly_reducible_above

#print axioms Frankl.Literature.p38_even_family_union_closed
#check Frankl.Literature.p38_even_family_union_closed

#print axioms Frankl.Literature.uc_union_outcomes_card_le
#check Frankl.Literature.uc_union_outcomes_card_le

#print axioms Frankl.Literature.h_minimal_counterexample_avoiding_set_properties
#check Frankl.Literature.h_minimal_counterexample_avoiding_set_properties

#print axioms Frankl.Literature.closure_eq_self_nonempty_filter_union_iff_mem
#check Frankl.Literature.closure_eq_self_nonempty_filter_union_iff_mem

#print axioms Frankl.Literature.height_five_critical_pair_setup_no_four_chain
#check Frankl.Literature.height_five_critical_pair_setup_no_four_chain

#print axioms Frankl.Literature.longcert_a01_knot_and_slack_exact
#check Frankl.Literature.longcert_a01_knot_and_slack_exact

#print axioms Frankl.Literature.sum_left_freq_eq_sum_inter_card
#check Frankl.Literature.sum_left_freq_eq_sum_inter_card

#print axioms Frankl.Literature.long_dual_partition_conclusion_from_complete_order_exclusion
#check Frankl.Literature.long_dual_partition_conclusion_from_complete_order_exclusion

#print axioms Frankl.Literature.long_analytic_dyadic_knot_doubled_four_bit_prefix
#check Frankl.Literature.long_analytic_dyadic_knot_doubled_four_bit_prefix

#print axioms Frankl.Literature.singleton_member_iff_two_le_freq_of_ideal_family
#check Frankl.Literature.singleton_member_iff_two_le_freq_of_ideal_family

#print axioms Frankl.Literature.exists_positive_subhalf_pivot_under_no_winner
#check Frankl.Literature.exists_positive_subhalf_pivot_under_no_winner

#print axioms Frankl.Literature.long_actual_chosen_ideal_arrays_satisfy_all_range_cuts
#check Frankl.Literature.long_actual_chosen_ideal_arrays_satisfy_all_range_cuts

#print axioms Frankl.Literature.long_aligned_reciprocal_chord_for_actual_cut_coefficient
#check Frankl.Literature.long_aligned_reciprocal_chord_for_actual_cut_coefficient

#print axioms Frankl.Literature.long_table_e_exact_dyadic_boundary_defect_lines
#check Frankl.Literature.long_table_e_exact_dyadic_boundary_defect_lines

#print axioms Frankl.Literature.acc_uc_iff_biUnion_mem
#check Frankl.Literature.acc_uc_iff_biUnion_mem

#print axioms Frankl.Literature.long_exact_d_g_b_dyadic_mixture_endpoint_caps
#check Frankl.Literature.long_exact_d_g_b_dyadic_mixture_endpoint_caps

#print axioms Frankl.Literature.long_empty_stopped_prefix_boundary_equality_forces_twins
#check Frankl.Literature.long_empty_stopped_prefix_boundary_equality_forces_twins

#print axioms Frankl.Literature.long_uniform_late_section_score_bound
#check Frankl.Literature.long_uniform_late_section_score_bound

#print axioms Frankl.Literature.long_cube_internal_edge_bound_and_exact_face_split
#check Frankl.Literature.long_cube_internal_edge_bound_and_exact_face_split

#print axioms Frankl.Literature.long_two_primal_clauses_from_dual_partition_conclusion
#check Frankl.Literature.long_two_primal_clauses_from_dual_partition_conclusion

#print axioms Frankl.Literature.long_table_e_six_mass_three_defect_cut_reduction
#check Frankl.Literature.long_table_e_six_mass_three_defect_cut_reduction

#print axioms Frankl.Literature.certificate_transport_under_universe_bijection
#check Frankl.Literature.certificate_transport_under_universe_bijection

#print axioms Frankl.Literature.long_analytical_table_b_sixteenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_sixteenth_trial_compressed_score

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_j18_through_j24_ordered_trial_scores
#check Frankl.Literature.long_analytic_table_a_region_zero_j18_through_j24_ordered_trial_scores

#print axioms Frankl.Literature.long_aligned_block_integer_normalization
#check Frankl.Literature.long_aligned_block_integer_normalization

#print axioms Frankl.Literature.injective_point_image_of_nonmember_preserves_card_subset_and_nonmembership
#check Frankl.Literature.injective_point_image_of_nonmember_preserves_card_subset_and_nonmembership

#print axioms Frankl.Literature.single_maximal_stable_membership_forces_unstable_count
#check Frankl.Literature.single_maximal_stable_membership_forces_unstable_count

#print axioms Frankl.Literature.long_finite_greedy_shadow_order_exists
#check Frankl.Literature.long_finite_greedy_shadow_order_exists

#print axioms Frankl.Literature.subsets_lt_card_le_pow_right_card
#check Frankl.Literature.subsets_lt_card_le_pow_right_card

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_seventh_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_seventh_trial_score_bound

#print axioms Frankl.Literature.long_folded_profile_minorizes_dyadic_boundary
#check Frankl.Literature.long_folded_profile_minorizes_dyadic_boundary

#print axioms Frankl.Literature.uc_exists_largest_member_avoiding_point
#check Frankl.Literature.uc_exists_largest_member_avoiding_point

#print axioms Frankl.Literature.up_compression_inverse_preserves_chain
#check Frankl.Literature.up_compression_inverse_preserves_chain

#print axioms Frankl.Literature.long_shared_mixed_aligned_score_integer_row
#check Frankl.Literature.long_shared_mixed_aligned_score_integer_row

#print axioms Frankl.Literature.long_averaged_defect_of_signed_profile_assignments
#check Frankl.Literature.long_averaged_defect_of_signed_profile_assignments

#print axioms Frankl.Literature.longcert_a03_grid_ratio_and_boundary_slack_exact
#check Frankl.Literature.longcert_a03_grid_ratio_and_boundary_slack_exact

#print axioms Frankl.Literature.long_mixture_linear_defect_criterion_with_exact_finite_remainder
#check Frankl.Literature.long_mixture_linear_defect_criterion_with_exact_finite_remainder

#print axioms Frankl.Literature.corollary1_maxfreq_dominating_S_freq_m_minus_one
#check Frankl.Literature.corollary1_maxfreq_dominating_S_freq_m_minus_one

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_eleventh_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_eleventh_trial_score_bound

#print axioms Frankl.Literature.technical_subcube_doubled_weight_le_second_max
#check Frankl.Literature.technical_subcube_doubled_weight_le_second_max

#print axioms Frankl.Literature.long_analytical_table_b_sixth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_sixth_trial_compressed_score

#print axioms Frankl.Literature.long_analytical_table_b_thirteenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_thirteenth_trial_compressed_score

#print axioms Frankl.Literature.uc_singleton_member_abundant
#check Frankl.Literature.uc_singleton_member_abundant

#print axioms Frankl.Literature.long_first_fitting_range_supplies_actual_chosen_ideal_cuts
#check Frankl.Literature.long_first_fitting_range_supplies_actual_chosen_ideal_cuts

#print axioms Frankl.Literature.lemma1_second_triple_through_missing_point
#check Frankl.Literature.lemma1_second_triple_through_missing_point

#print axioms Frankl.Literature.V3.discharge_seven
#check Frankl.Literature.V3.discharge_seven

#print axioms Frankl.Literature.V3.discharge_main
#check Frankl.Literature.V3.discharge_main

#print axioms Frankl.Literature.V3.discharge_margin
#check Frankl.Literature.V3.discharge_margin

#print axioms Frankl.Literature.V3.discharge_padding
#check Frankl.Literature.V3.discharge_padding
