/-
  AuditAxioms.lean
  Axiom audit for every main theorem in CongruenceRigidity.lean.
  Run with: lean -DwarningAsError=true AuditAxioms.lean
-/
import CongruenceRigidity

open CongruenceRigidity

#print axioms quadForm_congr
#print axioms posDef_congr_iff
#print axioms negDef_congr_iff
#print axioms crossRatio_congr
#print axioms four_mul_A_one_sub_B
#print axioms four_mul_B_one_sub_A
#print axioms hopf_algebraic_master
#print axioms hopf_dobrushin_sq
#print axioms hopf_dobrushin_bound_mu
#print axioms hopf_dobrushin_equality_forces_balance
#print axioms stochastic_oscillation_contraction
#print axioms hopf_eigenpair_bound
#print axioms perron_upper_of_rowSum
#print axioms concentrate_block_eq
#print axioms concentrate_off_le
#print axioms fluctuation_witness_orth
#print axioms fluctuation_witness_normSq
#print axioms fluctuation_witness_quad_identity
#print axioms subdiag_explicit_eps
#print axioms superdiag_perron_diff_identity
#print axioms mixed_counterexample_psd_decomp
#print axioms mixed_amgm_bound
#print axioms attainment_gamma_eq_one
#print axioms exchangeable_const_eigen
#print axioms exchangeable_fluct_eigen
#print axioms exchangeable_ratio_strict_anti
#print axioms domain_wall_factorization
#print axioms antipodal_ising_exponents
#print axioms rat_model_exists
#print axioms mixed_strict_separation_rational
