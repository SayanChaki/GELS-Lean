import GELS

/-! Prints the axioms each main result depends on. Expected: only the three standard
axioms `propext`, `Classical.choice`, `Quot.sound`. Anything else (in particular
`sorryAx`) means a proof is incomplete. -/

#print axioms GELS.local_equivariant_iff
#print axioms GELS.weighted_mean_minimizes
#print axioms GELS.posteriorMean_optimal
#print axioms GELS.risk_symE_of_invariant
#print axioms GELS.minimizer_transfer
#print axioms GELS.minimizer_invariant_of_unique
#print axioms GELS.exists_invariant_minimizer
#print axioms GELS.gels_eq_els_augmented
#print axioms GELS.ddim_sampler_equivariant
#print axioms GELS.strict_of_unique
#print axioms GELS.run_aug
#print axioms GELS.empirical_risk_aug
#print axioms GELS.gram_aug_eq_kronecker
