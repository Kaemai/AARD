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
