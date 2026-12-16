# Theorems of the Lean project

Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

All 208 theorems of the project, in the order of the files. 'Supports' names the result of the report that the theorem checks or whose core it is.
'Library theorems called' lists the distinctive Mathlib theorems that occur in the compiled proof, directly or through other theorems of this project;
it is produced from the proof terms by scripts/Deps.lean, and general lemmas of algebra, order and finite sets are left out.
No file of the AARD archive is imported: every statement here is proved from Mathlib v4.36.0 alone.
The file SkolemBridge copies the definitions of three parts of one statement file of that archive and takes those parts as a hypothesis;
nothing of the archive is proved or checked there.

| Theorem | File, line | Supports | Library theorems called |
|---|---|---|---|
| first_moment_exchange | Counting.lean, 27 | R3 | none beyond general lemmas |
| union_bound | Counting.lean, 36 | R3 | none beyond general lemmas |
| fiber_card_eq_ker_card | Counting.lean, 51 | P1, R1; the step of R76 | none beyond general lemmas |
| card_eq_ker_mul_image | Counting.lean, 59 | P1, R1 | none beyond general lemmas |
| kill_events_correlate | Counting.lean, 75 | R18; R77 names its factor by the overlap | AddSubgroup.card_mul_index, AddSubgroup.index_inf_le, AddSubgroup.index_ne_zero_of_finite |
| regular_family_identity | Counting.lean, 98 | R10 | none beyond general lemmas |
| failing_multipliers_bound | Counting.lean, 141 | R10 | none beyond general lemmas |
| flag_union_bound | Counting.lean, 174 | R22 | none beyond general lemmas |
| flag_bound_arith | Counting.lean, 190 | R22 | none beyond general lemmas |
| gb_succ_succ | Counting.lean, 216 | R3 (sandwich; the Gaussian binomials gb) | none beyond general lemmas |
| tri_succ | Counting.lean, 220 | R3 (sandwich; the Gaussian binomials gb) | none beyond general lemmas |
| q_bonferroni | Counting.lean, 225 | R3 (sandwich; the Gaussian binomials gb); the identity of R70 for every j | none beyond general lemmas |
| orthogonal_map_of_adjoint | Linear.lean, 26 | R9 | LinearMap.BilinForm.mem_orthogonal_iff |
| orthogonal_sup | Linear.lean, 50 | R9 | LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.orthogonal_le, Submodule.mem_sup |
| index_formula | Linear.lean, 68 | R9 | LinearMap.BilinForm.finrank_orthogonal, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.orthogonal_le, Submodule.finrank_le, Submodule.finrank_sup_add_finrank_inf_eq, Submodule.mem_sup |
| duality_index | Linear.lean, 80 | R9 | LinearEquiv.finrank_map_eq, LinearMap.BilinForm.finrank_orthogonal, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.orthogonal_le, Submodule.finrank_le, Submodule.finrank_sup_add_finrank_inf_eq, Submodule.mem_sup |
| duality_fail_iff | Linear.lean, 91 | R9 | LinearEquiv.finrank_map_eq, LinearMap.BilinForm.finrank_orthogonal, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.orthogonal_le, Submodule.finrank_eq_zero, Submodule.finrank_le, Submodule.finrank_sup_add_finrank_inf_eq, Submodule.mem_sup, instIsTorsionFreeOfIsDomainOfNoZeroSMulDivisors |
| range_comp_eq_of_finrank_eq | Linear.lean, 106 | R21 | Submodule.eq_of_le_of_finrank_eq |
| two_sided_rank | Linear.lean, 116 | R21 | Submodule.eq_of_le_of_finrank_eq, Submodule.finrank_map_le, Submodule.finrank_mono |
| two_sided_matrix_rank | Linear.lean, 143 | R21 | Matrix.mulVecLin_mul, Submodule.eq_of_le_of_finrank_eq, Submodule.finrank_map_le, Submodule.finrank_mono |
| no_merged_invariant | Spectrum.lean, 22 | R25 | none beyond general lemmas |
| stack_ker | Spectrum.lean, 156 | R26 | LinearMap.ker_pi |
| recover_by_stacking | Spectrum.lean, 162 | R26 | Submodule.finrank_lt_finrank_of_lt, finrank_top |
| rank_le_hall | Spectrum.lean, 202 | R24 | FiniteDimensional.instSubtypeMemSubmoduleMap, Submodule.exists_isCompl, Submodule.finrank_add_eq_of_isCompl, Submodule.finrank_add_le_finrank_add_finrank, Submodule.finrank_map_le |
| adjacent_sum_of_line_balance | Pairs.lean, 26 | R29 | none beyond general lemmas |
| complement_eigen | Pairs.lean, 78 | R29 | none beyond general lemmas |
| mean_product_of_eigen | Pairs.lean, 96 | R29 | none beyond general lemmas |
| cov_signs | Pairs.lean, 112 | R29 | none beyond general lemmas |
| failure_inherits | Inheritance.lean, 37 | R30 | none beyond general lemmas |
| extension_preserved_iff | Inheritance.lean, 43 | R30 | Submodule.mem_span_singleton, Submodule.mem_sup, Submodule.subset_span |
| det_pencil | Inheritance.lean, 80 | R30 | Matrix.det_updateCol_add, Matrix.det_updateCol_smul |
| pencil_two_failures | Inheritance.lean, 86 | R30 | none beyond general lemmas |
| pencil_rest_preserved | Inheritance.lean, 100 | R30 | none beyond general lemmas |
| shadow_energy_le | Inheritance.lean, 115 | R32 | none beyond general lemmas |
| cov_sign_pos | Inheritance.lean, 154 | R32 | none beyond general lemmas |
| cov_sign_neg | Inheritance.lean, 161 | R32 | none beyond general lemmas |
| gb_eq_zero_of_lt | Inversion.lean, 25 | R34 | none beyond general lemmas |
| q_binomial | Inversion.lean, 33 | R34 | none beyond general lemmas |
| inverse_coefficient | Inversion.lean, 66 | R34 | none beyond general lemmas |
| q_binomial_hom | Inversion.lean, 80 | R37 | none beyond general lemmas |
| full_inverse_coefficient | Inversion.lean, 125 | R37 | none beyond general lemmas |
| full_inverse_coefficient_zero | Inversion.lean, 133 | R37 | none beyond general lemmas |
| stack_gain_antitone | Cost.lean, 33 | R36 | Submodule.finrank_mono, Submodule.finrank_sup_add_finrank_inf_eq |
| price_bound | Cost.lean, 43 | R36 | none beyond general lemmas |
| tri_add | Shift.lean, 26 | R38 | none beyond general lemmas |
| prod_pow_shift | Shift.lean, 34 | R38 | none beyond general lemmas |
| shift_transform | Shift.lean, 46 | R38 | none beyond general lemmas |
| two_le_pow | Shift.lean, 76 | R38 | none beyond general lemmas |
| shift_transform_ne_zero | Shift.lean, 89 | R38 | none beyond general lemmas |
| gb_zero_right | Shift.lean, 109 | R38 | none beyond general lemmas |
| gb_eq_one_add | Shift.lean, 113 | R38 | none beyond general lemmas |
| tri_le | Shift.lean, 131 | R38 | none beyond general lemmas |
| level_exponent | Shift.lean, 139 | R38 | none beyond general lemmas |
| level_transform_valuation | Shift.lean, 157 | R38 | none beyond general lemmas |
| level_transform_ne_zero | Shift.lean, 189 | R38 | none beyond general lemmas |
| reduced_weight | Orbit.lean, 23 | R39 | none beyond general lemmas |
| orbit_bad_count | Orbit.lean, 31 | R39 | none beyond general lemmas |
| exists_eval_ne_zero_of_totalDegree_lt | Combine.lean, 35 | R41 | MvPolynomial.eq_zero_of_eval_eq_zero, MvPolynomial.le_totalDegree, MvPolynomial.mem_restrictDegree |
| sum_support_eq (private) | Combine.lean, 54 | R41 | not listed (private) |
| eq_single_of (private) | Combine.lean, 65 | R41 | not listed (private) |
| homogeneous_eval_ne_zero | Combine.lean, 75 | R41 | MvPolynomial.eq_zero_of_eval_eq_zero, MvPolynomial.mem_restrictDegree |
| serre_affine | Combine.lean, 138 | R41 | none beyond general lemmas |
| transfer_choice | Combine.lean, 145 | R42 | none beyond general lemmas |
| submodule_dim_bound | Combine.lean, 153 | R42 | none beyond general lemmas |
| flattest_le_iff | Combine.lean, 165 | R42 | none beyond general lemmas |
| orbit_transform_factor | Combine.lean, 170 | R43 | none beyond general lemmas |
| two_root_criterion | Combine.lean, 177 | R43 | none beyond general lemmas |
| dot_sum_smul (private) | Windows.lean, 58 | R46, R48 | not listed (private) |
| bilinSeq_recurrence | Windows.lean, 68 | R46, R48 | Matrix.aeval_self_charpoly, Matrix.charpoly_natDegree_eq_dim |
| bilinSeq_eq_zero_of_first | Windows.lean, 84 | R46, R48 | Matrix.aeval_self_charpoly, Matrix.charpoly_monic, Matrix.charpoly_natDegree_eq_dim |
| bilinSeq_shift | Windows.lean, 109 | R46, R48 | none beyond general lemmas |
| bilinSeq_eq_zero_of_run | Windows.lean, 115 | R46, R48 | Matrix.aeval_self_charpoly, Matrix.charpoly_monic, Matrix.charpoly_natDegree_eq_dim |
| bilinSeq_class | Windows.lean, 125 | R46, R48 | none beyond general lemmas |
| class_identity_test | Windows.lean, 131 | R46, R48 | Matrix.aeval_self_charpoly, Matrix.charpoly_monic, Matrix.charpoly_natDegree_eq_dim |
| kronecker_pow' | Windows.lean, 142 | R46 | Matrix.kroneckerMap_one_one, Matrix.mul_kronecker_mul |
| kronecker_mulVec_prod | Windows.lean, 149 | R46 | none beyond general lemmas |
| dotProduct_prod | Windows.lean, 158 | R46 | none beyond general lemmas |
| bilinSeq_kronecker | Windows.lean, 165 | R46 | Matrix.kroneckerMap_one_one, Matrix.mul_kronecker_mul |
| simultaneous_identity_test | Windows.lean, 173 | R46 | Matrix.aeval_self_charpoly, Matrix.charpoly_monic, Matrix.charpoly_natDegree_eq_dim, Matrix.kroneckerMap_one_one, Matrix.mul_kronecker_mul |
| bilinSeq_reindex | Windows.lean, 193 | R46 | none beyond general lemmas |
| IsWindowSeq.mul | Windows.lean, 207 | R46 | Matrix.kroneckerMap_one_one, Matrix.mul_kronecker_mul |
| IsWindowSeq.one | Windows.lean, 216 | R46 | none beyond general lemmas |
| IsWindowSeq.eq_zero_of_first | Windows.lean, 219 | R46 | Matrix.aeval_self_charpoly, Matrix.charpoly_monic, Matrix.charpoly_natDegree_eq_dim |
| IsWindowSeq.list_prod | Windows.lean, 229 | R46 | Matrix.kroneckerMap_one_one, Matrix.mul_kronecker_mul |
| family_identity_test | Windows.lean, 240 | R46 | Matrix.aeval_self_charpoly, Matrix.charpoly_monic, Matrix.charpoly_natDegree_eq_dim, Matrix.kroneckerMap_one_one, Matrix.mul_kronecker_mul |
| sym_power_count | Windows.lean, 248 | R47 | Sym.card_sym_eq_multichoose |
| class_nondegenerate | Windows.lean, 253 | R48 | none beyond general lemmas |
| progression_modulus_bound | Windows.lean, 263 | R49 (and A30) | none beyond general lemmas |
| window_gap | Windows.lean, 306 | R49 (and A30) | none beyond general lemmas |
| dominant_sum_ne_zero | Windows.lean, 323 | R50 | none beyond general lemmas |
| general_sketch_no_window | Windows.lean, 335 | R46 to R50, the instance outside the Krylov family | Matrix.det_fin_two |
| reduced_eval_ne_zero | Reduced.lean, 29 | R51 | MvPolynomial.eq_zero_of_eval_eq_zero, MvPolynomial.mem_restrictDegree |
| carry_free_eval_ne_zero | Reduced.lean, 40 | R51 | MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support, MvPolynomial.IsHomogeneous.totalDegree, MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero |
| class_sums_vanish | Reduced.lean, 55 | R52 | Matrix.det_vandermonde_ne_zero_iff, Matrix.eq_zero_of_vecMul_eq_zero |
| generic_fail_count | Generic.lean, 31 | the count after R12 (A5(i), A6, A13(3)) | MvPolynomial.schwartz_zippel_totalDegree |
| curve_fail_count | Generic.lean, 43 | the count for one parameter (A16, A17) | Polynomial.card_roots', Polynomial.mem_roots |
| exists_good_on_curve | Generic.lean, 55 | the count for one parameter (A16, A17) | Polynomial.card_roots', Polynomial.mem_roots |
| nonzero_roots_le_width | Generic.lean, 67 | R54 | Polynomial.card_roots', Polynomial.coeff_eq_zero_of_lt_natTrailingDegree, Polynomial.mem_roots, Polynomial.natDegree_X_pow, Polynomial.natDegree_mul |
| conservation_floor | Generic.lean, 93 | R15, R16, R27 (the averaging step) | none beyond general lemmas |
| mem_killSet | Family.lean, 66 | Setting (relative kernels and kill sets) | none beyond general lemmas |
| le_relKer_iff | Family.lean, 71 | Setting (relative kernels and kill sets) | none beyond general lemmas |
| relKer_eq_bot_iff | Family.lean, 81 | Setting (relative kernels and kill sets) | none beyond general lemmas |
| ker_evalMap | Family.lean, 105 | R1, the kill law, stated in full | none beyond general lemmas |
| rho_eq_finrank_range | Family.lean, 118 | R1, the kill law, stated in full | LinearMap.finrank_range_add_finrank_ker |
| kill_law | Family.lean, 128 | R1, the kill law, stated in full | Module.natCard_eq_pow_finrank, Submodule.finrank_le |
| card_killSet | Family.lean, 138 | R1, the kill law, stated in full | Module.natCard_eq_pow_finrank, Submodule.finrank_le |
| killSet_anti | Family.lean, 147 | Setting (relative kernels and kill sets); monotonicity in R56 | none beyond general lemmas |
| killSet_sup | Family.lean, 153 | Setting (relative kernels and kill sets); the step of submodularity in R56 | Submodule.mem_sup |
| krylov_apply | Family.lean, 182 | R1 for the Krylov family, one vector (A1(i)) | none beyond general lemmas |
| mem_killSet_krylov | Family.lean, 192 | R1 for the Krylov family, one vector (A1(i)) | Submodule.mem_span_singleton, Submodule.mem_span_singleton_self |
| killSet_krylov_eq_ker | Family.lean, 206 | R1 for the Krylov family, one vector (A1(i)) | Matrix.mulVecLin_apply, Submodule.mem_span_singleton, Submodule.mem_span_singleton_self |
| rho_krylov | Family.lean, 224 | R1 for the Krylov family, one vector (A1(i)) | LinearMap.finrank_range_add_finrank_ker, Matrix.mulVecLin_apply, Matrix.rank_eq_finrank_span_row, Submodule.mem_span_singleton, Submodule.mem_span_singleton_self |
| krylov_kill_card | Family.lean, 240 | R1 for the Krylov family, one vector (A1(i)) | LinearMap.finrank_range_add_finrank_ker, Matrix.mulVecLin_apply, Matrix.rank_eq_finrank_span_row, Module.natCard_eq_pow_finrank, Submodule.finrank_le, Submodule.mem_span_singleton, Submodule.mem_span_singleton_self |
| mem_killSet_krylov_iff | Family.lean, 258 | R1 for the Krylov family, a subspace (A1(i)), stated in full | Submodule.iSup_induction, Submodule.mem_dualAnnihilator, dotProductEquiv_apply_apply |
| rho_krylov_subspace | Family.lean, 283 | R1 for the Krylov family, a subspace (A1(i)), stated in full | LinearEquiv.finrank_eq, Module.finrank_fin_fun, Submodule.iSup_induction, Submodule.mem_dualAnnihilator, Subspace.finrank_add_finrank_dualAnnihilator_eq, dotProductEquiv_apply_apply |
| krylov_kill_law | Family.lean, 301 | R1 for the Krylov family, a subspace (A1(i)), stated in full | LinearEquiv.finrank_eq, Module.finrank_fin_fun, Module.natCard_eq_pow_finrank, Submodule.finrank_le, Submodule.iSup_induction, Submodule.mem_dualAnnihilator, Subspace.finrank_add_finrank_dualAnnihilator_eq, dotProductEquiv_apply_apply |
| card_fiber_eq_sum_mu | Family.lean, 330 | P2 (Möbius inversion for the fibres of a map) | IncidenceAlgebra.moebius_inversion_top |
| kernel_law_fiber_moebius | Family.lean, 370 | R2, the kernel law, stated in full for W = X | IncidenceAlgebra.moebius_inversion_top |
| kernel_law_fiber | Family.lean, 385 | R2, the kernel law, stated in full for W = X | IncidenceAlgebra.moebius_inversion_top, Module.natCard_eq_pow_finrank, Submodule.finrank_le |
| kernel_law | Family.lean, 402 | R2, the kernel law, stated in full for W = X | IncidenceAlgebra.moebius_inversion_top, Module.natCard_eq_pow_finrank, Submodule.finrank_le |
| restrictFamily_apply | Family.lean, 414 | R2 (restriction of a family to a subspace) | none beyond general lemmas |
| relKer_restrictFamily | Family.lean, 418 | R2 (restriction of a family to a subspace) | none beyond general lemmas |
| killSet_restrictFamily | Family.lean, 424 | R2 (restriction of a family to a subspace) | none beyond general lemmas |
| rho_restrictFamily | Family.lean, 435 | R2 (restriction of a family to a subspace) | none beyond general lemmas |
| relKer_eq_map_iff | Family.lean, 443 | R2 (restriction of a family to a subspace) | none beyond general lemmas |
| kernel_law_rel | Family.lean, 458 | R2, the kernel law with relative kernels, stated in full | IncidenceAlgebra.moebius_inversion_top, Module.natCard_eq_pow_finrank, Submodule.finrank_le |
| krylov_preservation_law | Family.lean, 475 | R2 for the Krylov family (the preservation law), stated in full | IncidenceAlgebra.moebius_inversion_top, LinearEquiv.finrank_eq, Module.finrank_fin_fun, Module.natCard_eq_pow_finrank, Submodule.finrank_le, Submodule.iSup_induction, Submodule.mem_dualAnnihilator, Subspace.finrank_add_finrank_dualAnnihilator_eq, dotProductEquiv_apply_apply |
| primrec_factorial | SkolemBridge.lean, 84 | R84 (the factorial is primitive recursive) | Primrec.nat_rec₁, Primrec.nat_mul, Primrec.succ |
| primrec_pow | SkolemBridge.lean, 92 | R84 (powers are primitive recursive) | Nat.Primrec.pow, Primrec₂.unpaired' |
| primrec_skolemPeriod | SkolemBridge.lean, 95 | R84: the period function of item C32 of list C is primitive recursive | Nat.Primrec.pow, Primrec.nat_rec₁, Primrec.nat_mul, Primrec₂.unpaired' |
| skolemPeriod_pos | SkolemBridge.lean, 104 | R84 (the period is at least 1) | Nat.factorial_pos |
| hypothesisS_of_parts | SkolemBridge.lean, 111 | R84: Hypothesis S (item C0) from three parts of item C32 of list C. The three parts enter as a hypothesis, so the theorem is conditional on list C | Nat.Primrec.pow, Nat.factorial_pos, Primrec.nat_rec₁, Primrec.to_comp |
| path_card | Paths.lean, 43 | R92, the branch law: a path that occurs holds q^(d − rank A) parameters | LinearMap.finrank_range_add_finrank_ker, Module.natCard_eq_pow_finrank |
| path_empty | Paths.lean, 55 | R92: a path whose system has no solution does not occur | none beyond general lemmas |
| terminal_card | Paths.lean, 62 | R92: along a path the terminal quantity is uniform on its values, q^(d − rank (A; B)) parameters for each | LinearMap.finrank_range_add_finrank_ker, Module.natCard_eq_pow_finrank |
| terminal_determined_iff | Paths.lean, 74 | R92, the criterion: the terminal quantity is determined on a path exactly when ker A ≤ ker B | none beyond general lemmas |
| terminal_determined_iff_rank | Paths.lean, 91 | R92, the criterion as rank (A; B) = rank A | LinearMap.finrank_range_add_finrank_ker, LinearMap.ker_prod, Submodule.eq_of_le_of_finrank_eq, Submodule.finrank_mono |
| stack_kill_card | Paths.lean, 112 | R62, R68: the kill law for read-outs of one parameter, and so for rows with gaps | LinearMap.finrank_range_add_finrank_ker, Module.natCard_eq_pow_finrank |
| uniform_loss | Paths.lean, 126 | R17, stated in full as a count | none beyond general lemmas |
| joint_fiber_card | Paths.lean, 146 | R76, R83: every feasible pair of outputs comes from as many parameters as the pair (0, 0) | none beyond general lemmas |
| card_inf_mul_card_sup | Paths.lean, 156 | R65, R83: the orders of H ∩ K and HK multiply to the orders of H and K | Subgroup.relIndex_mul_card, Subgroup.relIndex_sup_right |
| overlap_lift | Paths.lean, 175 | R78, R83, R100: the lift of a shared parameter over a fresh one is the index of HK | Subgroup.card_mul_index, Subgroup.relIndex_mul_card, Subgroup.relIndex_sup_right |
| submodular_card | Paths.lean, 186 | R65: the submodular inequality for kill sets over Z/N | Subgroup.card_le_of_le, Subgroup.relIndex_mul_card, Subgroup.relIndex_sup_right |
| index_inf_mul_index_sup | Paths.lean, 192 | R80, R83: the indices of the meet and the join | Subgroup.card_mul_index, Subgroup.relIndex_mul_card, Subgroup.relIndex_sup_right |
| interface_card | Paths.lean, 213 | R80, R83, R100: values of the past times values of the future equal the joint values times the order of the interface | MonoidHom.ker_prod, Subgroup.card_mul_index, Subgroup.index_ker, Subgroup.relIndex_mul_card, Subgroup.relIndex_sup_right |
| overlap_eq | Paths.lean, 231 | R77: the overlap of two subspaces of inputs, dim (E(A) ∩ E(B)) + ρ(A + B) = ρ(A) + ρ(B), stated for every linear family | Submodule.dualAnnihilator_sup_eq, Submodule.finrank_le, Submodule.finrank_sup_add_finrank_inf_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq |
| overlap_lift_family | Paths.lean, 248 | R77: the parameters that kill A and B number q to the overlap times what independence would give | Module.natCard_eq_pow_finrank, Submodule.dualAnnihilator_sup_eq, Submodule.finrank_sup_add_finrank_inf_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq |
| wordVec_nil | Words.lean, 36 | R94: the vector of the empty word | none beyond general lemmas |
| wordVec_cons | Words.lean, 39 | R94: the vector of a word with one more letter in front | none beyond general lemmas |
| words_vanish_iff | Words.lean, 45 | R94, the criterion: Δ vanishes on every word exactly when u vanishes on the reachable space | none beyond general lemmas |
| reach_mono | Words.lean, 59 | R94: the reachable spaces grow with the length | none beyond general lemmas |
| mem_reach_zero | Words.lean, 65 | R94: the starting vector is reachable | none beyond general lemmas |
| map_mem_reach | Words.lean, 69 | R94: a letter raises the level by one | none beyond general lemmas |
| wordVec_mem_of_stable | Words.lean, 80 | R94: once the reachable spaces stop growing they hold every word | none beyond general lemmas |
| reach_finrank_growth | Words.lean, 89 | R94: while they grow, the dimension grows by one at each level | Submodule.finrank_lt_finrank_of_lt, finrank_bot |
| reach_le_span | Words.lean, 108 | R94: the reachable spaces lie in the span of all words | none beyond general lemmas |
| wordVec_zero | Words.lean, 114 | R94: the zero vector | none beyond general lemmas |
| exists_reach_stable | Words.lean, 121 | R94: the growth stops before the level d | Submodule.finrank_lt_finrank_of_lt, Submodule.finrank_mono, finrank_bot |
| reach_pred_eq_span | Words.lean, 135 | R94: L_∞ = L_(d−1) | Submodule.finrank_lt_finrank_of_lt, Submodule.finrank_mono, finrank_bot |
| word_length_bound_reach | Words.lean, 150 | R94: the words of length at most d − 1 decide | Submodule.finrank_lt_finrank_of_lt, Submodule.finrank_mono, finrank_bot |
| word_length_bound | Words.lean, 168 | R94: the bound N − 1 | Submodule.finrank_le, Submodule.finrank_lt_finrank_of_lt, Submodule.finrank_mono, finrank_bot |
| powProd_cons | Words.lean, 184 | R89: the product of powers, one multiplier more | none beyond general lemmas |
| box_test | Words.lean, 191 | R89, the box test, for any list of multipliers over a commutative ring | Matrix.aeval_self_charpoly, Matrix.charpoly_monic, Matrix.charpoly_natDegree_eq_dim |
| pencil_det_linear | Words.lean, 234 | R91: the window is linear along a pencil of subspaces | Matrix.det_updateCol_add, Matrix.det_updateCol_smul |
| pencil_fail_twice_iff | Words.lean, 242 | R91: two shifts share their failing member exactly when F = 0 | none beyond general lemmas |
| residue_certificate | Words.lean, 262 | R50, R88: a residue certificate excludes every zero at the shifts m ≥ 0 | none beyond general lemmas |
| purePower_window | Words.lean, 288 | R98: the window with pure powers is a^m₁ + b^m₂ − c^m₃ | none beyond general lemmas |
| purePower_fails_iff | Words.lean, 298 | R98: it fails exactly at the solutions of a^x + b^y = c^z | none beyond general lemmas |
| purePower_three_solutions | Words.lean, 305 | R98: the three solutions for the bases 3, 5 and c = 2 | none beyond general lemmas |
| lattice_window | Words.lean, 312 | R89: the window of the example is 4^m₁ − 2^m₂ | none beyond general lemmas |
| lattice_fails_iff | Words.lean, 321 | R89: it fails exactly on the line m₂ = 2m₁ | none beyond general lemmas |
| quotient_witness | Periods.lean, 30 | R96, the witness: 1 + ζ = ζ(1 + 1/ζ) | none beyond general lemmas |
| order_eight_witness | Periods.lean, 37 | R96: equality for two roots that are not conjugate, the quotient of 1 + i by √2 has order 8 | none beyond general lemmas |
| orderOf_pow_part | Periods.lean, 60 | R96: the order of a power, for the reduction to a prime power | orderOf_pow' |
| power_reduction | Periods.lean, 64 | R96: the reduction to a prime power | orderOf_pow' |
| affine_commutator | Periods.lean, 71 | R96: the commutator of two affine maps, a step of the case p = 2 | none beyond general lemmas |
| affine_iterate | Periods.lean, 77 | R96: the iterates of one affine map, a step of the case of odd p | geom_sum_mul |
| order_lift | Periods.lean, 88 | R96: the order of an element of a quotient divides the order of a preimage | orderOf_map_dvd |
| spaceFilling_vanishes | Periods.lean, 99 | R97, step 1 in the direction that needs no ideal theory: x^(q)·A·x with A alternating vanishes on F_q^n | FiniteField.pow_card, Fintype.sum_prod_type' |
| f2_form_vanishes | Periods.lean, 124 | R97: the form h(0)h(1)(h(0) + h(1)) vanishes over F₂ | none beyond general lemmas |
| defect_three | Periods.lean, 138 | R101, step 2: the defect under a combination of three maps is at most the sum of the three defects | Submodule.finrank_mono, Submodule.finrank_sup_add_finrank_inf_eq |
| weakAlt_mono | Signs.lean, 44 | R28, R99: fewer weak sign changes | none beyond general lemmas |
| exists_step_nonneg_aux | Signs.lean, 49 | R28, R99: a step between two values, by induction | none beyond general lemmas |
| exists_step_nonneg | Signs.lean, 72 | R28, R99: a difference of two values that is ≥ 0 has a step between that is ≥ 0 | none beyond general lemmas |
| weakAlt_diff | Signs.lean, 81 | R28, R99: the step in place of Rolle's theorem, differences lose one weak sign change | none beyond general lemmas |
| weakAlt_mul_pos | Signs.lean, 114 | R28, R99: a positive factor keeps the weak sign changes | none beyond general lemmas |
| not_weakAlt_of_pos | Signs.lean, 123 | R28, R99: a sequence of one strict sign has none | none beyond general lemmas |
| weakAlt_of_zeros | Signs.lean, 158 | R28, R99: D zeros give D weak sign changes | none beyond general lemmas |
| weakAlt_of_zero_set | Signs.lean, 182 | R28, R99: the same for a finite set of zeros | Finset.orderEmbOfFin_mem |
| expSum_scale_diff | Signs.lean, 200 | R28, R99: dividing by ρ^m and taking differences | none beyond general lemmas |
| weakAlt_expSum_step | Signs.lean, 213 | R28, R99: the step of the induction | none beyond general lemmas |
| expSum_not_weakAlt | Signs.lean, 227 | R99: D terms with distinct positive bases have fewer than D weak sign changes | none beyond general lemmas |
| expSum_card_zeros_lt | Signs.lean, 277 | R99: at most D − 1 failing shifts among all integers, stated in full for a sum of exponential terms | Finset.orderEmbOfFin_mem |
| expSum_collect | Signs.lean, 290 | R99: terms with equal bases are collected | none beyond general lemmas |
| expSum_zero_or_few_zeros | Signs.lean, 310 | R99: with positive bases that may coincide the sum vanishes at every integer or at fewer than D | Finset.orderEmbOfFin_mem |
| expSum_eq_zero_iff | Signs.lean, 336 | R99: a class fails entirely exactly when its combined coefficients vanish | Finset.orderEmbOfFin_mem |
| expSum_zeros_exhausted | Signs.lean, 373 | R99 with R46: D − 1 failing shifts leave no other | Finset.orderEmbOfFin_mem |
| expSum_parity_class | Signs.lean, 391 | R99: products of both signs, each parity class fails entirely or at fewer than D shifts | Finset.orderEmbOfFin_mem |
| signChanges_lt | Signs.lean, 416 | R28, R99: the sign changes of D coefficients are at most D − 1 | none beyond general lemmas |
| descartes_aux | Signs.lean, 424 | R28, R99: the rule of signs for weak sign changes | none beyond general lemmas |
| descartes_zeros | Signs.lean, 543 | R28, R99: the rule of signs at the integers, stated in full for a sum of exponential terms | Finset.orderEmbOfFin_mem |
| descartes_no_zero | Signs.lean, 553 | R28: coefficients of one sign, no failing shift | Finset.orderEmbOfFin_mem |
| dominant_sign | Signs.lean, 566 | R87: the sign at a dominant term | none beyond general lemmas |
| alternating_three_det | Instances.lean, 23 | R61: every alternating 3 × 3 matrix is singular | Matrix.det_fin_three |
| blowUp_mul_inv | Instances.lean, 48 | R61: the inverse of the blow-up by I, E₁₂ and E₂₁ | none beyond general lemmas |
| blowUp_isUnit_det | Instances.lean, 55 | R61: the blow-up is invertible over every commutative ring | Matrix.isUnit_det_of_right_inverse |
| return_shared_count | Instances.lean, 65 | R79, one parameter: a^k = 1 has gcd(q − 1, k) solutions in a field with q elements | IsCyclic.card_powMonoidHom_ker, Nat.card_units |
| return_fresh_count | Instances.lean, 90 | R79, fresh parameters: the k-tuples with product 1 in a finite commutative group G number the (k − 1)-th power of the order of G | MonoidHom.range_eq_top, Subgroup.card_mul_index, Subgroup.card_top, Subgroup.index_ker |
