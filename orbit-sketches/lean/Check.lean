import OrbitSketch

/-!
Axiom audit.  Every line printed by this file should read
`... depends on axioms: [propext, Classical.choice, Quot.sound]`
(or a subset of these three).  Run with `lake env lean Check.lean`.
-/

-- Counting.lean (1)
#print axioms OrbitSketch.card_bad_le

-- Poly.lean (3)
#print axioms OrbitSketch.isUnit_aeval_of_isCoprime
#print axioms OrbitSketch.aeval_ofFn
#print axioms OrbitSketch.isUnit_sum_smul_pow

-- Sketch.lean (10)
#print axioms OrbitSketch.card_orthogonal_seeds
#print axioms OrbitSketch.krylov_linearIndependent
#print axioms OrbitSketch.exact_separation
#print axioms OrbitSketch.exact_separation_charpoly
#print axioms OrbitSketch.vecMul_sketchMatrix
#print axioms OrbitSketch.exists_coeff_of_det_eq_zero
#print axioms OrbitSketch.det_sketchMatrix_eq_zero_of_relation
#print axioms OrbitSketch.one_sided_bound
#print axioms OrbitSketch.card_left_kernel
#print axioms OrbitSketch.one_sided_bound_charpoly

-- TwoSided.lean (9)
#print axioms OrbitSketch.seedOp_smul
#print axioms OrbitSketch.seedOp_bijective
#print axioms OrbitSketch.card_ker_mulVecLin
#print axioms OrbitSketch.twoSided_apply
#print axioms OrbitSketch.secondSide_mulVec
#print axioms OrbitSketch.rank_secondSide_transpose
#print axioms OrbitSketch.sum_ite_const_eq
#print axioms OrbitSketch.two_sided_bound
#print axioms OrbitSketch.two_sided_bound_charpoly

-- Minors.lean (21)
#print axioms OrbitSketch.expFunctional_monomial_one
#print axioms OrbitSketch.prod_X_perm_pow
#print axioms OrbitSketch.expFunctional_alternant
#print axioms OrbitSketch.expFunctional_alternant_eq_det
#print axioms OrbitSketch.det_sum_smul_rows
#print axioms OrbitSketch.map_sketchMinor
#print axioms OrbitSketch.vecMul_seed_pow
#print axioms OrbitSketch.specialized_relation
#print axioms OrbitSketch.exists_perm_of_card_fiber_eq
#print axioms OrbitSketch.coeff_comp_perm_of_isSymmetric
#print axioms OrbitSketch.sum_coeff_mul_eq_zero_of_isSymmetric
#print axioms OrbitSketch.expFunctional_alternant_eq_zero_of_strictAnti
#print axioms OrbitSketch.expFunctional_alternant_eq_zero
#print axioms OrbitSketch.sum_mul_det_eq_zero_of_relation
#print axioms OrbitSketch.det_mul_eq_sum_prod_mul_det_submatrix_right
#print axioms OrbitSketch.det_mul_eq_zero_of_det_sketchRows_mul_eq_zero
#print axioms OrbitSketch.det_one_submatrix_strictMono
#print axioms OrbitSketch.isUnit_det_cyclic
#print axioms OrbitSketch.linearIndependent_sketchMinor
#print axioms OrbitSketch.det_sketchRows_mul_ne_zero
#print axioms OrbitSketch.det_two_sided_ne_zero

-- Linear.lean (4)
#print axioms OrbitSketch.twoSided_submatrix_castLE
#print axioms OrbitSketch.card_exists_le_sum
#print axioms OrbitSketch.linear_bound_charpoly
#print axioms OrbitSketch.exact_separation_of_charpoly_eq_pow

-- Krylov.lean (11)
#print axioms OrbitSketch.pow_mulVec_mem_krylov
#print axioms OrbitSketch.krylov_le_succ
#print axioms OrbitSketch.krylov_le_all
#print axioms OrbitSketch.krylov_succ_le_sup
#print axioms OrbitSketch.finrank_krylov_le
#print axioms OrbitSketch.finrank_krylov_succ_le
#print axioms OrbitSketch.krylovAll_le_of_mem
#print axioms OrbitSketch.finrank_krylov
#print axioms OrbitSketch.separation_law
#print axioms OrbitSketch.det_sketchMatrix_eq_zero_of_minpoly
#print axioms OrbitSketch.natDegree_minpoly_eq_of_cyclic

-- Probability.lean (11)
#print axioms OrbitSketch.sketchMatrix_eq_sketchRows_mul
#print axioms OrbitSketch.secondSide_eq_mul_transpose
#print axioms OrbitSketch.map_sketchRows
#print axioms OrbitSketch.eval_det_sketchRows_mul
#print axioms OrbitSketch.totalDegree_det_le_of_entries
#print axioms OrbitSketch.totalDegree_det_sketchRows_mul_le
#print axioms OrbitSketch.one_sided_schwartz_zippel
#print axioms OrbitSketch.exists_det_ne_zero_of_le
#print axioms OrbitSketch.two_sided_schwartz_zippel
#print axioms OrbitSketch.sum_two_mul_succ
#print axioms OrbitSketch.leading_minors_schwartz_zippel

-- General.lean (9)
#print axioms OrbitSketch.card_bad_le_card_pairs
#print axioms OrbitSketch.card_vecMul_mem_le
#print axioms OrbitSketch.card_bad_seedOp_le
#print axioms OrbitSketch.one_sided_bound_rank_ker
#print axioms OrbitSketch.one_sided_bound_rank
#print axioms OrbitSketch.two_sided_bound_rank
#print axioms OrbitSketch.le_rank_aeval_of_cyclic
#print axioms OrbitSketch.sub_rank_aeval_le_natDegree_gcd
#print axioms OrbitSketch.one_sided_bound_gcd

-- Injectivity.lean (5)
#print axioms OrbitSketch.le_sketchKer_iff
#print axioms OrbitSketch.card_orthogonal_submodule
#print axioms OrbitSketch.card_le_sketchKer
#print axioms OrbitSketch.sum_mobius_le
#print axioms OrbitSketch.card_injective_eq_sum

-- Companion.lean (5)
#print axioms OrbitSketch.companion_pow_mulVec_single
#print axioms OrbitSketch.linearIndependent_vecMul_companion_transpose
#print axioms OrbitSketch.charpoly_companion_transpose
#print axioms OrbitSketch.linearIndependent_sketchMinor_companion
#print axioms OrbitSketch.exact_separation_companion

-- Design.lean (4)
#print axioms OrbitSketch.isHomogeneous_det_of_entries
#print axioms OrbitSketch.isHomogeneous_det_sketchRows_mul
#print axioms OrbitSketch.leading_minors_schwartz_zippel_companion
#print axioms OrbitSketch.linear_bound_companion

-- GeneralPosition.lean (10)
#print axioms OrbitSketch.card_ne_zero
#print axioms OrbitSketch.card_generalPosition_pairs
#print axioms OrbitSketch.generalPosition_bound
#print axioms OrbitSketch.generalPosition_lower
#print axioms OrbitSketch.generalPosition_lower'
#print axioms OrbitSketch.card_bad_of_line
#print axioms OrbitSketch.not_disjoint_ker_range_mul_iff
#print axioms OrbitSketch.nilpotent_blocks_bound
#print axioms OrbitSketch.disjoint_ker_range_iff_ker_sq
#print axioms OrbitSketch.scattered_ratio_fixed

-- Solver.lean (13)
#print axioms OrbitSketch.aeval_eq_mul_divX_add
#print axioms OrbitSketch.solution_of_annihilator
#print axioms OrbitSketch.aeval_apply_pow_apply
#print axioms OrbitSketch.mem_range_pow_of_annihilator
#print axioms OrbitSketch.exists_annihilator_of_mem_range_pow
#print axioms OrbitSketch.mem_range_pow_finrank_iff
#print axioms OrbitSketch.not_disjoint_of_invariant_le_ker
#print axioms OrbitSketch.not_disjoint_of_invariant_le_range
#print axioms OrbitSketch.card_sampler_fiber
#print axioms OrbitSketch.sampler_mem_ker
#print axioms OrbitSketch.no_solution_of_certificate
#print axioms OrbitSketch.card_ker_functional
#print axioms OrbitSketch.card_missing_certificates

-- Library theorems used as black boxes (TauCeti and Mathlib)
#print axioms TauCeti.diagramSchurPoly_mul_alternant
#print axioms TauCeti.sum_submodule_le_neg_pow_mul_pow_choose
#print axioms Polynomial.charpoly_companion
#print axioms Matrix.det_mul_eq_sum_prod_mul_det_submatrix
#print axioms MvPolynomial.schwartz_zippel_totalDegree
