<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Theorems 2.1 to 2.5 and Lemma 4.1 of the paper are proved from named results of others, which appear as explicit hypotheses. There are no custom Lean axioms. The results that version 2 of the paper added are not in Lean: Theorems 2.6, 2.7, 2.8 and 2.10, Corollaries 2.9 and 8.5 and Proposition 10.1, with Sections 8 to 10.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The proof library builds and its terms pass Lean's kernel. | Passed |
| nanoda | An independent checker verified the exported proofs of the six compared theorems. | Passed |
| Comparator | All six compared theorems match the stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_sphere_boltzmann_relaxation/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# Hard-Sphere Boltzmann Gases Varying in One Direction Relax Exponentially Fast, However Far From Equilibrium They Start

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation).

## What is proved

The gas consists of hard spheres on the torus. For planar data the state depends on one space variable x ∈ 𝕋 = ℝ/ℤ, on the time and on the velocity v ∈ ℝ³. The norm ‖g‖ₚ is the essential supremum of (1 + |v|²)^(p/2) |g|, always with p > 6. The datum f₀ is nonnegative and measurable, with ‖f₀‖ₚ < ∞ and with positive mass and temperature. M is the Maxwellian with its mass, momentum and energy. A solution is nonnegative and measurable, bounded in this norm on bounded time intervals, and along almost every free path its value at the time t is its initial value plus the integral of the collision term from 0 to t.

The six declarations below are in the namespace `BoltzmannRelaxation`. The independent [statement file](RegistryChallenge.lean) has six open proof bodies. The [solution](RegistrySolution.lean) imports their proofs. The last column names the assumed results, which are listed in the next section.

| Printed result | Lean declaration | Conclusion | Assumes |
|---|---|---|---|
| Theorem 2.1 | `thm_A` | ‖f(t)‖ₚ ≤ C (1 + ‖f₀‖ₚ) for all t ≥ 0. C depends only on p, a bound H₀ ≥ 0 for the entropy of f₀ relative to M, and the moments of f₀. | 1 to 4 |
| Theorem 2.2 | `thm_B` | ‖f(t) − M‖ₚ ≤ C exp(−λt) for all t ≥ 0. The rate λ > 0 depends only on p and M, and C depends on the solution. | 1 to 8 |
| Theorem 2.3 | `thm_C` | Every measurable h₀ ≥ 0 on 𝕋³ × ℝ³ in a small ball around a planar datum has a global solution in three dimensions. It is unique up to null sets among the solutions that are bounded in ‖·‖ₚ on bounded time intervals, and it converges to its Maxwellian in ‖·‖ₚ at an exponential rate. The rate depends only on p and this Maxwellian. | 1 to 8 |
| Theorem 2.4 | `thm_G` | If f₀ ≤ K₀ exp(−β₀\|v\|²) almost everywhere, with K₀ > 0 and β₀ > 0, then there are K > 0 and 0 < β ≤ β₀ such that for every t ≥ 0 f(t) ≤ K exp(−β\|v\|²) almost everywhere. | 1 to 4 |
| Theorem 2.5 | `thm_D` | Fix α > 0 and a nonnegative measurable planar profile of integral one with a measurable weak spatial derivative. Both have Gaussian bounds. Hard spheres of diameter ε start from the grand canonical ensemble with this profile, in the scaling E(N) ε² ≈ α. Let T(ε) → ∞ with T(ε) = o((log \|log ε\|)^(1/2)). For all small ε, 0 ≤ t ≤ T(ε) and integers 1 ≤ s ≤ \|log ε\|, the L¹ distance of the rescaled s-particle correlation function to the product of s Maxwellians is at most ε^θ + C s exp(−λt). The constants C, λ and θ are positive. θ is absolute, and C and λ do not depend on the function T. For each fixed integer s ≥ 1 the distance at the time T(ε) tends to zero. | 1 to 9 |
| Lemma 4.1 | `lem_barrier` | For R ≥ R₂, measurable h with 0 ≤ h ≤ Ψ, and \|v\| ≥ R: Q⁺(h, h)(v) ≤ ½ ν_h(v) Ψ(v) + C C₊ R⁻⁸ Ψ(v). Here Ψ is the Gaussian barrier with the constant C₊ ≥ 0, and R₂ ≥ 1 and C > 0 are absolute constants. | 3 |

## What is assumed

Each of these results of others is a named hypothesis of the theorems that use it. None of them is proved here. The definitions are in [Defs](BoltzmannRelaxation/Defs.lean).

| No. | Hypothesis | Source |
|---|---|---|
| 1 | `ZhuCollisionBoundZ2` | [Zhu](https://arxiv.org/abs/2612.02164), Lemma 3.2: a bound for the collisions of the part of a planar solution above a fixed Gaussian |
| 2 | `ZhuGainLossZ4` | Zhu, Lemma 4.1: the gain term with the weight ⟨v⟩ᵖ is at most the weighted norm times a sum of two terms, the collision frequency with a factor below one and an integral over large velocities |
| 3 | `ZhuCarlemanZ5` | Zhu, equation (4.1): Carleman's representation of the gain term |
| 4 | `ZhuExpGrowthZ6` | Zhu, Theorem 1.1 and Corollary 1.2: planar solutions exist for all times, with a bound on each finite time interval |
| 5 | `GLPSPlanar` | Golse, Lions, Perthame and Sentis 1988: velocity averaging for free transport in one space variable |
| 6 | `BDGainCompactness` | Bouchut and Desvillettes 1998, Theorem 2.1: the gain term gains one derivative in L² |
| 7 | `CIPChapter3` | Cercignani, Illner and Pulvirenti 1994, Chapter 3: measurable collision invariants are the classical ones |
| 8 | `GLPS3DL2` | Golse, Lions, Perthame and Sentis 1988: velocity averaging in L² on 𝕋³, for sources that tend to zero |
| 9 | `DHMInput` | [Deng, Hani and Ma](https://arxiv.org/abs/2503.01800), Definitions 1.1 and 1.3 and Theorem 1: a flow that preserves the volume, the correlation functions that it gives, and the Boltzmann–Grad limit for smooth solutions with integral one |

The first eight are propositions. The last one is a structure. It contains the flow as a parameter, the definition of the correlation functions by the flow, and the theorem. The library does not define the dynamics of the spheres. The [proof guide](WHAT_TO_READ.md) says more about this.

## What is not in Lean

Version 2 of the paper added results on weak perturbations, with their proofs in Sections 8 to 10. This library contains nothing of these sections. Their main results are:

- Theorem 2.6: global existence and convergence are stable under weak perturbations,
- Theorem 2.7: data without symmetry in thin periodic tubes,
- Theorem 2.8: data on 𝕋³ with small norm,
- Corollary 2.9: a rate for planar data that depends only on p, an upper bound of the norm and a positive lower bound of the mass,
- Theorem 2.10: Newtonian hard spheres with three-dimensional profiles,
- Corollary 8.5: weak convergence on finite time intervals, where the limit need not be global,
- Proposition 10.1: a Gaussian bound that is uniform in time for data with Gaussian velocity decay, planar or not, whose solutions are global and converge to equilibrium. Theorem 2.4 is the planar case.

[Witness](BoltzmannRelaxation/Witness.lean) shows that the standard Maxwellian, constant in x and t, is a planar solution in the sense of the definitions. The constants and the rates are not explicit.

## How to read it

The [proof guide](WHAT_TO_READ.md) leads through the files and says where the formal proof differs from the printed one. The [claim map](CLAIM_MAP.tsv) lists the compared statements and the omissions.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash and Python 3. Use a Linux environment that supports Lake's comparator sandbox. In this directory run

```sh
bash scripts/check.sh
```

The script checks the source hashes, builds the proof library with the pinned toolchain and Mathlib, prints the six theorem types and their axiom dependencies, and runs Lake Comparator. On success it ends with `PASS: six proofs match the six Lean statements.` The expected placeholder warnings concern only the six comparison statements.

Copyright (C) Dave Goel 2026–now. All rights reserved.
