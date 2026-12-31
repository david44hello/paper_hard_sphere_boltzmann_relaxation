<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Lean proves all ten main results in Section 2 of version 2, Lemma 4.1, both cases of Corollary 8.5 and Proposition 10.1 given the explicit hypotheses listed below. All fourteen statements are conditional. The outside results on collisions, velocity averaging and particle dynamics are not proved here. Lean derives three special forms of velocity averaging from one of those hypotheses. The library introduces no custom Lean axioms.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The proof library builds and its terms pass Lean's kernel. | Passed |
| nanoda | An independent checker verified the exported proofs of the fourteen compared theorems. | Passed |
| Comparator | All fourteen compared theorems match their stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_sphere_boltzmann_relaxation/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# Hard-Sphere Boltzmann Gases Varying in One Direction Relax Exponentially Fast, However Far From Equilibrium They Start

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation).

## What is proved

The gas consists of hard spheres on the torus. The angular measure in the collision operator is the uniform probability dσ/(4π) on the unit sphere. For planar data the state depends on one space variable x ∈ 𝕋 = ℝ/ℤ, on the time and on the velocity v ∈ ℝ³. The norm ‖g‖ₚ is the essential supremum of (1 + |v|²)^(p/2) |g|, always with p > 6. Unless another class is specified, the datum f₀ is nonnegative and measurable, with ‖f₀‖ₚ < ∞ and with positive mass and temperature. M in the planar decay formula is the Maxwellian with its mass, momentum and energy. In the weak perturbation and tube results M instead denotes a norm bound. A mild solution is nonnegative and measurable, bounded in this norm on each [0,T] with T ≥ 0, and along almost every free path the collision term is integrable on each [0,t]. The value at time t on that path is the initial value plus the integral of the collision term. Uniqueness below refers to this class, up to a null set at each t ≥ 0.

Each of the fourteen results is conditional. The declarations use the namespace `BoltzmannRelaxation`. The independent [statement file](RegistryChallenge.lean) has fourteen open proof bodies. The [solution](RegistrySolution.lean) imports their proofs. The last column names the assumed results, which are listed in the next section.

| Printed result | Lean declaration | Conclusion | Assumes |
|---|---|---|---|
| Theorem 2.1 | `thm_A` | ‖f(t)‖ₚ ≤ C (1 + ‖f₀‖ₚ) for all t ≥ 0. C depends only on p, a bound H₀ ≥ 0 for the entropy of f₀ relative to M, and the moments of f₀. | 1 to 4 |
| Theorem 2.2 | `thm_B` | ‖f(t) − M‖ₚ ≤ C exp(−λt) for all t ≥ 0. The rate λ > 0 depends only on p and M, and C depends on the solution. | 1 to 8 |
| Theorem 2.3 | `thm_C` | Every measurable h₀ ≥ 0 on 𝕋³ × ℝ³ in a sufficiently small ‖·‖ₚ ball around a lifted planar datum has a global solution in three dimensions. It is unique up to null sets among the solutions that are bounded in ‖·‖ₚ on each [0,T] with T ≥ 0, and it converges to its Maxwellian in ‖·‖ₚ at an exponential rate. The rate depends only on p and this Maxwellian. | 1 to 8 |
| Theorem 2.4 | `thm_G` | If f₀ ≤ K₀ exp(−β₀\|v\|²) almost everywhere, with K₀ > 0 and β₀ > 0, then there are K > 0 and 0 < β ≤ β₀ such that for every t ≥ 0 f(t) ≤ K exp(−β\|v\|²) almost everywhere. | 1 to 4 |
| Theorem 2.5 | `thm_D` | Fix α > 0 and a nonnegative measurable planar profile of integral one with a measurable weak spatial derivative. Both have Gaussian bounds. Hard spheres of diameter ε start from the grand canonical ensemble with this profile, with activity α ε⁻² on the unit three-torus. Let T(ε) → ∞ with T(ε) = o((log \|log ε\|)^(1/2)). For all small ε, 0 ≤ t ≤ T(ε) and integers 1 ≤ s ≤ \|log ε\|, the L¹ distance of the ordered s-particle correlation function multiplied by (ε²/α)ˢ to the product of s unit-mass Maxwellians with the moments of the profile is at most ε^θ + C s exp(−λt). The constants C, λ and θ are positive. θ is absolute, and C and λ do not depend on the function T. For each fixed integer s ≥ 1 the distance at the time T(ε) tends to zero. | 1 to 9 |
| Theorem 2.6 | `PartII.thm_weak` | Fix M > 0 and a nonnegative measurable datum on 𝕋³ of finite weighted norm, positive mass and positive temperature with a global mild solution converging to its Maxwellian in ‖·‖ₚ. For nonnegative measurable data of positive mass with ‖h₀‖ₚ ≤ M, closeness to the reference datum in finitely many compactly supported continuous tests gives a unique global solution and an exponential estimate in ‖·‖ₚ for every t ≥ 0. The tests, tolerance and exponential constants depend only on p, M and the reference datum. | 2, 3, 6, 7, 8, 10 |
| Theorem 2.7 | `PartII.thm_tube` | Fix M, m₀ > 0. There are ε₀, C, λ > 0 depending only on p, M and m₀. On square periodic tubes 𝕋 × (ε𝕋)² with 0 < ε ≤ ε₀, nonnegative measurable data with weighted norm at most M and mean density at least m₀ give a unique global solution. In coordinates (x₁,x₂/ε,x₃/ε), its distance to equilibrium in ‖·‖ₚ is at most C exp(−λt) for t ≥ 0. | 1 to 4, 6, 7, 11 |
| Theorem 2.8 | `PartII.thm_small` | Fix κ ≥ 1. For a nonnegative measurable datum of positive mass, if the amplitude a = ‖h₀‖ₚ is sufficiently small in terms of p and κ and a ≤ κ times the mass, the solution on 𝕋³ is global and unique up to null sets at each t ≥ 0. Its distance to equilibrium in ‖·‖ₚ is at most C a exp(−r a t) for t ≥ 0, with C and r depending only on p and κ. | 1 to 8, 10 |
| Corollary 2.9 | `PartII.cor_planar` | A common positive upper bound on the weighted norm and a common positive lower bound on mass give uniform exponential constants for all planar data and their three-dimensional lifts at all t ≥ 0. | 1 to 8, 10 |
| Lemma 4.1 | `lem_barrier` | For R ≥ R₂, measurable h with 0 ≤ h ≤ Ψ, and \|v\| ≥ R the estimate is Q⁺(h, h)(v) ≤ ½ ν_h(v) Ψ(v) + C C₊ R⁻⁸ Ψ(v). Here Ψ is the piecewise barrier defined below, C₊ ≥ 0, and R₂ ≥ 1 and C > 0 are absolute constants. | 3 |
| Theorem 2.10 | `PartII.thm_newton` | The same estimate and limit as in Theorem 2.5 for a nonnegative measurable three-dimensional profile n₀ of mass one with positive temperature. The profile and its measurable weak spatial gradient have Gaussian bounds. With the collision operator normalized by dσ/(4π), assume the solution starting at παn₀ is global and converges to its Maxwellian in the weighted norm for some p > 6. The exponent θ is independent of the profile and α. | 2, 3, 7, 8, 9 |
| Corollary 8.5 | `PartII.finite_unit_torus` | Let a mild solution be given on [0,T], T > 0. For nonnegative measurable data converging weakly to its datum with a uniform weighted bound, the solutions exist and are uniformly bounded on [0,T] for all sufficiently large indices. They converge weakly at each time to the given solution. | 2, 3, 6, 10 |
| Corollary 8.5 | `PartII.finite_varying` | The same conclusion for a convergent sequence aₙ ∈ [1,2] of common speed factors in both transverse directions, with longitudinal factor 1, when the limiting datum is planar with positive mass. | 2, 3, 4, 6, 11 |
| Proposition 10.1 | `PartII.prop_gauss` | On the three-torus, a solution with f(0) ≤ K₀ exp(−β₀\|v\|²) almost everywhere for K₀, β₀ > 0 that converges in a weighted norm for p > 6 to a Maxwellian of positive mass and temperature satisfies f(t) ≤ K exp(−β\|v\|²) almost everywhere at every t ≥ 0, for K > 0 and 0 < β ≤ β₀. | 2, 3 |

**Barrier in Lemma 4.1.** For ‖v‖ ≤ R put Ψ(v) = C₊(1 + ‖v‖²)⁻⁶. For ‖v‖ > R put Ψ(v) = C₊(1 + R²)⁻⁶ (‖v‖/R)⁻³ exp(−6(‖v‖²/R² − 1)). The gain Q⁺ uses uniform probability dσ/(4π) on the unit sphere, and ν_h(v) is the integral of ‖v − w‖ h(w) over w.

## What is assumed

Each row names a hypothesis in one or more of the compared theorems. The estimates are conditional on the cited results. Items 5, 8 and 10 also follow in Lean from item 11. The definitions are in [Defs](BoltzmannRelaxation/Defs.lean).

| No. | Hypothesis | Source |
|---|---|---|
| 1 | `ZhuCollisionBoundZ2` | [Zhu (2026)](https://arxiv.org/abs/2612.02164v1), Lemma 3.2, a bound for the collisions of the part of a planar solution above a fixed Gaussian |
| 2 | `ZhuGainLossZ4` | Zhu, Lemma 4.1 and its proof, the gain term with the weight ⟨v⟩ᵖ is at most the weighted norm times a sum of two terms, the collision frequency with a factor below one and an integral over large velocities |
| 3 | `ZhuCarlemanZ5` | Zhu, equation (4.1), Carleman's representation of the gain term |
| 4 | `ZhuExpGrowthZ6` | Zhu, Theorem 1.1 and Corollary 1.2, planar solutions exist for all times, with a bound on each finite time interval |
| 5 | `GLPSPlanar` | Golse, Lions, Perthame and Sentis 1988, Theorem 1, velocity averaging for free transport in one space variable |
| 6 | `BDGainCompactness` | Bouchut and Desvillettes 1998, Theorem 2.1, the gain term gains one derivative in L² |
| 7 | `CIPChapter3` | Cercignani, Illner and Pulvirenti 1994, Sections 3.1 and 3.2, equations (1.13), (1.14) and (2.6), measurable additive collision invariants have the classical form, and positive measurable integrable solutions of the multiplicative collision identity with finite energy are Maxwellians |
| 8 | `GLPS3DL2` | Golse, Lions, Perthame and Sentis 1988, Theorem 1, velocity averaging in L² on 𝕋³, for sources that tend to zero |
| 9 | `DHMInput` | [Deng, Hani and Ma](https://arxiv.org/abs/2503.01800), Definitions 1.1 and 1.3, Proposition 1.2 and Theorem 1, a flow that preserves the volume, the correlation functions that it gives, and the Boltzmann–Grad limit for smooth solutions with integral one |
| 10 | `GLPSLocalBounded` | [Golse, Lions, Perthame and Sentis, Theorem 1](https://www.cmls.polytechnique.fr/perso/golse.francois/Articles/FGLionsPerthameSentis1988.pdf#page=3), in local compactness form for bounded profiles and sources |
| 11 | `GLPSFixedMoments` | The same theorem for ordinary transport with velocities in a fixed ball and bounded L² norms of the profile and its transport derivative. Weak convergence of the densities gives strong local L² and L¹ convergence. |

Item 9 is a structure containing data and hypotheses. All other inputs are propositions. The structure contains the flow as a parameter, the definition of the correlation functions by the flow, and the theorem. Lean proves that a finite packing cutoff exists and derives the planar norm bound at weight twelve from Gaussian decay. The library does not define the dynamics of the spheres. The [proof guide](WHAT_TO_READ.md) says more about this.

## Scope of the checks

The named hypotheses include the standard local forms of velocity averaging used on the torus. The [guide](WHAT_TO_READ.md) explains the fixed-speed estimates that are assumed. Lean proves their extensions to varying diagonal velocities, the contraction, the passage to the weak limit and the uniform constants for the nonlinear equation. The fourteen comparisons cover the results in the table. They do not separately certify every auxiliary statement or physical interpretation in the paper.

[Witness](BoltzmannRelaxation/Witness.lean) shows that the standard Maxwellian, constant in x and t, is a planar solution in the sense of the definitions. [Equilibria](BoltzmannRelaxation/Proofs/Equilibria.lean) verifies every Maxwellian of positive mass and temperature in the planar and stretched equations. The constants and the rates are not explicit.

## How to read it

The [proof guide](WHAT_TO_READ.md) leads through the files and says where the formal proof differs from the printed one. The [claim map](CLAIM_MAP.tsv) lists the compared statements and their assumptions.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash and Python 3. Use a Linux environment that supports Lake's comparator sandbox. In this directory run

```sh
bash scripts/check.sh
```

The script checks the source hashes, builds the proof library with the pinned toolchain and Mathlib, prints the fourteen theorem types and their axiom dependencies, and runs Lake Comparator. On success it ends with `PASS: 14 proofs match the 14 Lean statements.` The expected placeholder warnings concern only the fourteen comparison statements.

Copyright (C) Dave Goel 2026–now. All rights reserved.
