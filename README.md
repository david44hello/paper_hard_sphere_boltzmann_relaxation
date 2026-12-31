# Hard-Sphere Boltzmann Gases Varying in One Direction Relax Exponentially Fast, However Far From Equilibrium They Start

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/ZFVCH.ZNZDB  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25771235  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25767899

## Abstract

We prove that solutions of the hard-sphere Boltzmann equation on the torus converge exponentially fast to equilibrium, however far from equilibrium they start, if the data are planar, that is, if they depend on one space variable and on all three velocity variables. The same holds for arbitrary three-dimensional data, without any symmetry or smoothness, in periodic tubes whose cross-section is thin, depending only on the order of velocity decay, the size and the mean density of the data. In both cases the data are nonnegative and bounded, with positive mass and with velocity decay of order greater than six. They may be arbitrarily large and discontinuous, and may contain vacuum. The convergence to the Maxwellian holds in the weighted supremum norm of the data, and this norm stays bounded uniformly in time. To our knowledge, for inhomogeneous data convergence with a rate far from equilibrium was known before only for data close to spatially homogeneous states, for data whose deviation from equilibrium is small in some integral sense, or under bounds assumed for all time along the solution. The result on tubes follows from a general principle: global existence together with convergence to equilibrium is stable under weak perturbations. If the solution with datum f_0 on T^3 has both properties, then so does, for any given number M, the solution of every datum of norm at most M for which finitely many suitable averages are close to those of f_0. The perturbation can be much larger than f_0 if it oscillates. The principle also covers all data on T^3 whose norm is small, depending only on the order of decay and on the ratio of norm and mass, however far from equilibrium they are. If a datum f_0 as in the principle has Gaussian velocity decay, we prove a Gaussian bound uniform in time. If its space gradient has Gaussian velocity decay as well, the theorem of Deng, Hani and Ma then gives relaxation for a gas of Newtonian hard spheres started from this profile, normalized to unit mass, at the corresponding collision rate, and for planar data at every collision rate. In the Boltzmann–Grad limit its correlation functions of each fixed order approach the tensor powers of the Maxwellian along times that tend slowly to infinity. The key step for planar data is the bound uniform in time. The total entropy dissipation is finite. So if time is divided into windows of a fixed length, collisions nearly balance on all but finitely many of them. There a one-dimensional flux identity and a comparison of gain and loss make the norm contract up to an additive constant. A weak perturbation is carried by a damped free flow. It need not be small in the supremum norm, but its velocity averages are small in L^2 on bounded time intervals.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation/tree/main/lean (checked with Lean 4, lake comparator, and nanoda).

The Lean 4 formalization proves all 10 main results in Section 2 of version 2 (Theorems 2.1–2.8, Corollary 2.9, and Theorem 2.10), plus Lemma 4.1, both cases of Corollary 8.5, and Proposition 10.1 (`14` compared declarations in `RegistryChallenge.lean`: `0` unconditional and `14` conditional on cited external results assumed as explicit typed hypotheses, with no custom Lean axioms and no unproved steps of this paper's own proof assumed). The `11` cited external results (`8` jointly sufficient, since Lean proves `GLPSPlanar`, `GLPS3DL2`, and `GLPSLocalBounded` from `GLPSFixedMoments`) are not proved in Lean: `ZhuCollisionBoundZ2`, `ZhuGainLossZ4`, `ZhuCarlemanZ5`, and `ZhuExpGrowthZ6` (Zhu, arXiv:2612.02164); `GLPSPlanar`, `GLPS3DL2`, `GLPSLocalBounded`, and `GLPSFixedMoments` (Golse, Lions, Perthame, and Sentis, 1988); `BDGainCompactness` (Bouchut and Desvillettes, 1998); `CIPChapter3` (Cercignani, Illner, and Pulvirenti, 1994); and `DHMInput` (Deng, Hani, and Ma, arXiv:2503.01800, with the hard-sphere flow as an external parameter). Not formalized in Lean: the 11 cited external results above and auxiliary remarks or physical interpretations outside the 14 compared declarations. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_sphere_boltzmann_relaxation/

## Contents

- `paper/hard_sphere_boltzmann_relaxation_v2.pdf`: the paper (v2, 33 pages).
- `paper/hard_sphere_boltzmann_relaxation_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- `lean/`: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies listed in `lean/lake-manifest.json` retain their respective licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 20:40:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982211** (`2026-12-29 20:56:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:50:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982221** (`2026-12-29 23:16:08 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (38 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 18:04:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982337** (`2026-12-30 18:18:21 UTC`)
- **`lean_v2_2`** — [`timestamps/lean_v2_2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation/blob/main/timestamps/lean_v2_2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2_2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_boltzmann_relaxation/blob/main/timestamps/lean_v2_2/SHA256SUMS.txt) (170 files: lean/) | RFC 3161 (DigiCert): `2026-12-31 14:54:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982480** (`2026-12-31 15:56:53 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
