# Guide to the proof

Theorem numbers as in version 2 of the [paper](https://doi.org/10.5281/zenodo.25771235). The library contains Theorems 2.1 to 2.5 and Lemma 4.1. The results that version 2 added are not in Lean: Theorems 2.6, 2.7, 2.8 and 2.10, Corollaries 2.9 and 8.5 and Proposition 10.1, with Sections 8 to 10. Names are relative to the namespace `BoltzmannRelaxation`. File names without a path are in the folder `BoltzmannRelaxation/Proofs`. The [claim map](CLAIM_MAP.tsv) lists the compared statements.

## Start with the statements

[Statements](BoltzmannRelaxation/Paper/Statements.lean) has one theorem for each result. [Defs](BoltzmannRelaxation/Defs.lean) has the notions behind them:

- velocities `Vec3`, the tori `Torus1` and `Torus3`, the weight `ang v` = (1 + |v|²)^(1/2), the hard-sphere operator `Q` with the uniform probability measure on the sphere, and the Maxwellians `maxwellian m0 u temp`,
- the norms `weightedNorm1D` and `weightedNorm3D`, which are essential suprema,
- planar solutions `IsMildPlanarSol` with data `PlanarDatum`, and solutions in three dimensions `IsMild3DSol`,
- the nine results of others that the theorems assume.

Some points for the comparison with the paper:

- A solution is bounded in the weighted norm on bounded time intervals. Its real-valued norm is therefore finite at every time.
- In `thm_A` the constant is chosen before the solution. It depends only on p, H₀, the mass, the mean velocity and the temperature.
- In `thm_B` the rate is chosen before the solution, and the constant after it. In `thm_C` the rate is a function of the mass, the mean velocity and the temperature of the perturbed datum. This function depends only on p, since it is chosen before the planar solution. In `thm_D` the constants C and λ are chosen before the time function T.
- `GLPS3DL2` asks for L² bounds of the sequence and of its limit, and localizes in time by a cutoff. The bound for the limit is a part of the hypothesis, because an integral that does not converge has the value zero in Lean.
- In `DHMInput` the flow of the spheres is a parameter. The library does not define the dynamics. Of the flow itself only the preservation of the full volume is required. The field `corr_def` gives the correlation functions by the flow as in Definition 1.3 of Deng, Hani and Ma, and `thm1` is their theorem for these functions. The intended example is the Newtonian flow of hard spheres for positive and negative times, extended by the identity off the admissible configurations. The correlation functions at the time t use it at the time −t. That this flow keeps the admissible set is not a separate requirement.
- The sums in `corr_def` are finite. They end at a number of spheres above which no configuration is admissible, since only finitely many spheres of a fixed diameter fit into the torus. The existence of this number is a part of the assumption.
- The theorem of Deng, Hani and Ma is assumed only for smooth solutions whose datum has integral one. The passage to profiles with a weak derivative is proved.
- `thm_D` also has the hypothesis `PlanarDatum 12 n0 1 u temp`. Its bound in the norm with p = 12 follows from the Gaussian bound, so it excludes no profile of the printed theorem.

## How the proof goes

1. **Basic estimates.** [Elementary](BoltzmannRelaxation/Proofs/Elementary.lean) and [SphereGeometry](BoltzmannRelaxation/Proofs/SphereGeometry.lean) contain lemmas on absolutely continuous functions, weights and spherical coordinates.
2. **The barrier.** [Barrier](BoltzmannRelaxation/Proofs/Barrier.lean) proves Lemma 4.1.
3. **The uniform bound.** [PartA_H_K](BoltzmannRelaxation/Proofs/PartA_H_K.lean) proves the balance of the entropy and the bound for the collisions. [PartA_Flux_Loss](BoltzmannRelaxation/Proofs/PartA_Flux_Loss.lean) has the flux identity and the loss along characteristics (Lemma 3.4), for solutions with mean velocity zero. The constants of this lemma may depend also on p here, which the printed lemma does not need. Theorem 2.1 allows it. [PartA_Main](BoltzmannRelaxation/Proofs/PartA_Main.lean) combines them to Theorem 2.1.
4. **The Gaussian bound.** [PartG](BoltzmannRelaxation/Proofs/PartG.lean) proves Theorem 2.4.
5. **Convergence without a rate.** [PartB_L1](BoltzmannRelaxation/Proofs/PartB_L1.lean) proves Proposition 5.1, and [PartB_Core](BoltzmannRelaxation/Proofs/PartB_Core.lean) proves Proposition 5.2, the stability in L¹ and the bound of the gain term at large velocities.
6. **The spectral gap.** [PartB_NearBase](BoltzmannRelaxation/Proofs/PartB_NearBase.lean) proves for Lemma 5.5 (Grad) the representation of K by a kernel, its approximation by bounded kernels with compact support, and the gap for functions with vanishing moments. It also solves the nonlinear equation near a Maxwellian on a bounded time interval. The projection on the collision invariants comes in the next step.
7. **The linear flow.** [PartB_Linear](BoltzmannRelaxation/Proofs/PartB_Linear.lean) and [PartB_LinearDecayBase](BoltzmannRelaxation/Proofs/PartB_LinearDecayBase.lean) construct it, with its energy identity and conservation laws. The second file applies the gap to g − Pg, where P is the projection on the collision invariants, for the bounded functions that the linear flow needs. [PartB_LinearContraction](BoltzmannRelaxation/Proofs/PartB_LinearContraction.lean) shows by velocity averaging that it contracts in L²(1/M) for data with zero moments. [PartB_LinearVidav](BoltzmannRelaxation/Proofs/PartB_LinearVidav.lean) improves this to the weighted supremum norm. Together this is Lemma 5.6.
8. **Data with polynomial decay.** [PartB_LinearMild](BoltzmannRelaxation/Proofs/PartB_LinearMild.lean) solves linear equations with a gain term that the damping dominates. [PartB_LinearGain](BoltzmannRelaxation/Proofs/PartB_LinearGain.lean) shows that the parts of the collision operator have this property. [PartB_LinearDecay](BoltzmannRelaxation/Proofs/PartB_LinearDecay.lean) concludes that the weighted norm loses half of its size over one time window. [PartB_Near](BoltzmannRelaxation/Proofs/PartB_Near.lean) iterates this to Proposition 5.7 and proves Theorem 2.2.
9. **Three dimensions.** [PartC](BoltzmannRelaxation/Proofs/PartC.lean) proves Theorem 2.3.
10. **Newtonian spheres.** [PartD](BoltzmannRelaxation/Proofs/PartD.lean) proves Theorem 2.5.

## Where the formal proof differs from the printed one

The proofs of the linear decay take another way in some places:

- **Lemma 5.6, first step.** The contraction is proved by contradiction over one unit of time. A limit of normalized solutions has no dissipation, so for almost every t and x it is M times a collision invariant, possibly with both signs. It is carried by free transport. On the torus this makes its coefficients constant in t and x, and then the vanishing moments force it to be zero.
- **Lemma 5.6, second step.** Duhamel's formula is used twice, as an inequality between integrals of nonnegative functions. An a priori constant improves by the factor one half, and iterating this gives the decay.
- **Proposition 5.7.** The perturbation is compared with two linear solutions over one long time window. The first contains only the gain at large velocities and decays by itself. The second has the source that remains and starts from zero. It is followed from one integer time to the next, and at each step its part with zero moments is separated from a part that does not move. The conservation laws control the latter at the end of the window.

## Reading the checks

The signatures of the compared theorems contain all hypotheses, and the [README](README.md) lists the results of others among them. All comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

The statement file [RegistryChallenge](RegistryChallenge.lean) imports only Mathlib and repeats the definitions that the six statements need. Comparator checks that the six proved declarations match it. Lean checks the proofs and reports the axioms behind them, which are only the three standard axioms of Lean. Whether the Lean statements say the same as the paper is a question that a reader has to answer from the definitions.

The library uses Lean 4.37.1 and Mathlib v4.37.1. The command in the [README](README.md) includes the comparison.
