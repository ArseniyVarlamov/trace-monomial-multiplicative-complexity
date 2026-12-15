import TraceMonomialMC

/-!
# Axiom Audit for All Main Theorems

Running `lake env lean VerifyAxioms.lean` prints the exact set of Lean axioms
used by every main theorem in `TraceMonomialMC`. Every theorem depends strictly
on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
`sorryAx` and no custom axioms.
-/

-- Circuit lower-bound machinery
#print axioms QuarticTraceMC.AndXorCircuit.two_point_affine_restriction
#print axioms QuarticTraceMC.AndXorCircuit.directional_disperser_mc_lower_bound
#print axioms QuarticTraceMC.AndXorCircuit.sink_gate_mc_lower_bound
#print axioms GeneralDegreeTraceOre.depth_D_sink_gate_mc_lower_bound

-- Degree-3 sharpness wall
#print axioms QuarticTraceMC.quad_exists_const_affine_subspace
#print axioms QuarticTraceMC.cubic_not_directionalDisperser
#print axioms QuarticTraceMC.cubic_directional_disperser_capped_at_n_sub_one

-- Minimal degree-4 single monomial Tr(x^15)
#print axioms QuarticTraceMC.cyclic_gap_unique_weight3_triple
#print axioms QuarticTraceMC.exists_surjective_linPoly_with_gap
#print axioms QuarticTraceMC.tr15_isDirectionalAffineResistant
#print axioms QuarticTraceMC.tr15_multiplicative_complexity_ge_eleven_tenths
#print axioms QuarticTraceMC.tr15_sink_gate_lower_bound
#print axioms QuarticTraceMC.tr15_all_n_ge_33_lower_bound
#print axioms QuarticTraceMC.friendly_thug_52_bound

-- Skew polynomial Ore iteration and general-degree trace monomials
#print axioms GeneralDegreeTraceOre.rightIdeal_ore_iteration
#print axioms GeneralDegreeTraceOre.short_window_full_rank
#print axioms GeneralDegreeTraceOre.greedy_sliding_window_basis
#print axioms GeneralDegreeTraceOre.tr_mersenne_isDirectionalDegResistant
#print axioms GeneralDegreeTraceOre.prime_n_single_monomial_three_halves_minus_n_three_fourths
#print axioms GeneralDegreeTraceOre.const_degree_single_monomial_approaches_three_halves
