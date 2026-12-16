/-
Prints the axioms that the audited theorems of the project depend on.
Run with:  lake env lean Aard/Axioms.lean

Lean project of the report "Preservation, loss and recovery under parameterized transformations".
This analysis was produced using Claude to execute and run the generator architecture built by
Kareem Ibrahem.
-/
import Aard.Counting
import Aard.Linear
import Aard.Spectrum
import Aard.Pairs
import Aard.Inheritance
import Aard.Inversion
import Aard.Cost
import Aard.Shift
import Aard.Orbit
import Aard.Combine
import Aard.Windows
import Aard.Reduced
import Aard.Generic
import Aard.Family
import Aard.SkolemBridge
import Aard.Paths
import Aard.Words
import Aard.Periods
import Aard.Signs
import Aard.Instances
#print axioms Aard.first_moment_exchange
#print axioms Aard.union_bound
#print axioms Aard.fiber_card_eq_ker_card
#print axioms Aard.card_eq_ker_mul_image
#print axioms Aard.kill_events_correlate
#print axioms Aard.regular_family_identity
#print axioms Aard.failing_multipliers_bound
#print axioms Aard.q_bonferroni
#print axioms Aard.orthogonal_map_of_adjoint
#print axioms Aard.index_formula
#print axioms Aard.duality_index
#print axioms Aard.duality_fail_iff
#print axioms Aard.two_sided_rank
#print axioms Aard.two_sided_matrix_rank
#print axioms Aard.flag_union_bound
#print axioms Aard.flag_bound_arith
#print axioms Aard.no_merged_invariant
#print axioms Aard.stack_ker
#print axioms Aard.recover_by_stacking
#print axioms Aard.rank_le_hall
#print axioms Aard.adjacent_sum_of_line_balance
#print axioms Aard.complement_eigen
#print axioms Aard.mean_product_of_eigen
#print axioms Aard.cov_signs
#print axioms Aard.failure_inherits
#print axioms Aard.extension_preserved_iff
#print axioms Aard.det_pencil
#print axioms Aard.pencil_two_failures
#print axioms Aard.pencil_rest_preserved
#print axioms Aard.shadow_energy_le
#print axioms Aard.cov_sign_pos
#print axioms Aard.cov_sign_neg
#print axioms Aard.q_binomial
#print axioms Aard.inverse_coefficient
#print axioms Aard.stack_gain_antitone
#print axioms Aard.price_bound
#print axioms Aard.q_binomial_hom
#print axioms Aard.full_inverse_coefficient
#print axioms Aard.full_inverse_coefficient_zero
#print axioms Aard.shift_transform
#print axioms Aard.shift_transform_ne_zero
#print axioms Aard.gb_eq_one_add
#print axioms Aard.level_transform_valuation
#print axioms Aard.level_transform_ne_zero
#print axioms Aard.reduced_weight
#print axioms Aard.orbit_bad_count
#print axioms Aard.exists_eval_ne_zero_of_totalDegree_lt
#print axioms Aard.homogeneous_eval_ne_zero
#print axioms Aard.serre_affine
#print axioms Aard.transfer_choice
#print axioms Aard.submodule_dim_bound
#print axioms Aard.flattest_le_iff
#print axioms Aard.orbit_transform_factor
#print axioms Aard.two_root_criterion
#print axioms Aard.bilinSeq_recurrence
#print axioms Aard.bilinSeq_eq_zero_of_first
#print axioms Aard.bilinSeq_eq_zero_of_run
#print axioms Aard.class_identity_test
#print axioms Aard.bilinSeq_kronecker
#print axioms Aard.simultaneous_identity_test
#print axioms Aard.family_identity_test
#print axioms Aard.sym_power_count
#print axioms Aard.class_nondegenerate
#print axioms Aard.progression_modulus_bound
#print axioms Aard.window_gap
#print axioms Aard.dominant_sum_ne_zero
#print axioms Aard.general_sketch_no_window
#print axioms Aard.reduced_eval_ne_zero
#print axioms Aard.carry_free_eval_ne_zero
#print axioms Aard.class_sums_vanish
#print axioms Aard.generic_fail_count
#print axioms Aard.curve_fail_count
#print axioms Aard.exists_good_on_curve
#print axioms Aard.nonzero_roots_le_width
#print axioms Aard.conservation_floor
#print axioms Aard.kill_law
#print axioms Aard.card_killSet
#print axioms Aard.rho_eq_finrank_range
#print axioms Aard.krylov_kill_card
#print axioms Aard.rho_krylov_subspace
#print axioms Aard.krylov_kill_law
#print axioms Aard.card_fiber_eq_sum_mu
#print axioms Aard.kernel_law_fiber
#print axioms Aard.kernel_law
#print axioms Aard.kernel_law_rel
#print axioms Aard.krylov_preservation_law
#print axioms Aard.SkolemBridge.primrec_factorial
#print axioms Aard.SkolemBridge.primrec_pow
#print axioms Aard.SkolemBridge.primrec_skolemPeriod
#print axioms Aard.SkolemBridge.skolemPeriod_pos
#print axioms Aard.SkolemBridge.hypothesisS_of_parts
#print axioms Aard.path_card
#print axioms Aard.path_empty
#print axioms Aard.terminal_card
#print axioms Aard.terminal_determined_iff
#print axioms Aard.terminal_determined_iff_rank
#print axioms Aard.stack_kill_card
#print axioms Aard.uniform_loss
#print axioms Aard.joint_fiber_card
#print axioms Aard.card_inf_mul_card_sup
#print axioms Aard.overlap_lift
#print axioms Aard.submodular_card
#print axioms Aard.index_inf_mul_index_sup
#print axioms Aard.interface_card
#print axioms Aard.wordVec_nil
#print axioms Aard.wordVec_cons
#print axioms Aard.words_vanish_iff
#print axioms Aard.reach_mono
#print axioms Aard.mem_reach_zero
#print axioms Aard.map_mem_reach
#print axioms Aard.wordVec_mem_of_stable
#print axioms Aard.reach_finrank_growth
#print axioms Aard.reach_le_span
#print axioms Aard.wordVec_zero
#print axioms Aard.exists_reach_stable
#print axioms Aard.reach_pred_eq_span
#print axioms Aard.word_length_bound_reach
#print axioms Aard.powProd_cons
#print axioms Aard.box_test
#print axioms Aard.pencil_det_linear
#print axioms Aard.pencil_fail_twice_iff
#print axioms Aard.residue_certificate
#print axioms Aard.purePower_window
#print axioms Aard.purePower_fails_iff
#print axioms Aard.purePower_three_solutions
#print axioms Aard.lattice_window
#print axioms Aard.lattice_fails_iff
#print axioms Aard.quotient_witness
#print axioms Aard.orderOf_pow_part
#print axioms Aard.power_reduction
#print axioms Aard.affine_commutator
#print axioms Aard.affine_iterate
#print axioms Aard.order_lift
#print axioms Aard.spaceFilling_vanishes
#print axioms Aard.f2_form_vanishes
#print axioms Aard.defect_three
#print axioms Aard.weakAlt_mono
#print axioms Aard.exists_step_nonneg_aux
#print axioms Aard.weakAlt_diff
#print axioms Aard.weakAlt_mul_pos
#print axioms Aard.not_weakAlt_of_pos
#print axioms Aard.weakAlt_of_zeros
#print axioms Aard.weakAlt_of_zero_set
#print axioms Aard.expSum_scale_diff
#print axioms Aard.weakAlt_expSum_step
#print axioms Aard.expSum_not_weakAlt
#print axioms Aard.expSum_card_zeros_lt
#print axioms Aard.expSum_collect
#print axioms Aard.expSum_zero_or_few_zeros
#print axioms Aard.expSum_eq_zero_iff
#print axioms Aard.expSum_zeros_exhausted
#print axioms Aard.expSum_parity_class
#print axioms Aard.signChanges_lt
#print axioms Aard.descartes_aux
#print axioms Aard.descartes_zeros
#print axioms Aard.descartes_no_zero
#print axioms Aard.dominant_sign
#print axioms Aard.alternating_three_det
#print axioms Aard.blowUp_mul_inv
#print axioms Aard.blowUp_isUnit_det
#print axioms Aard.return_shared_count
#print axioms Aard.return_fresh_count
#print axioms Aard.word_length_bound
#print axioms Aard.exists_step_nonneg
#print axioms Aard.overlap_eq
#print axioms Aard.overlap_lift_family
#print axioms Aard.order_eight_witness
