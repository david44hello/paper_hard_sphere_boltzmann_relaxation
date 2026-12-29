# Hard-Sphere Boltzmann Gases Varying in One Direction Relax Exponentially Fast, However Far From Equilibrium They Start

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/ZFVCH.ZNZDB  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25767900  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25767899

## Abstract

We prove that solutions of the hard-sphere Boltzmann equation on the torus converge exponentially fast to equilibrium, however far from equilibrium they start, if the data are planar, that is, if they depend on one space variable and on all three velocity variables. The data are nonnegative and bounded, with positive mass and with velocity decay of order greater than six. They may be arbitrarily large and discontinuous, and may contain vacuum. The convergence to the Maxwellian holds in the weighted supremum norm of the data, and this norm stays bounded uniformly in time. To our knowledge, for inhomogeneous data convergence with a rate far from equilibrium was known before only for data close to spatially homogeneous states, for data whose deviation from equilibrium is small in some integral sense, or under bounds assumed for all time along the solution. Each planar datum as above also has a neighborhood of nonnegative, fully three-dimensional data whose solutions are global and converge exponentially. If the planar datum has Gaussian velocity decay, we prove a Gaussian bound uniform in time. If its spatial derivative has Gaussian velocity decay as well, the theorem of Deng, Hani and Ma then gives relaxation for a gas of Newtonian hard spheres started from this profile, normalized to unit mass. In the Boltzmann–Grad limit its correlation functions of each fixed order approach the tensor powers of the Maxwellian along times that tend slowly to infinity. The key step is the bound uniform in time. The total entropy dissipation is finite. So if time is divided into windows of a fixed length, collisions nearly balance on all but finitely many of them. There a one-dimensional flux identity and a comparison of gain and loss make the norm contract up to an additive constant.

## Contents

- `paper/hard_sphere_boltzmann_relaxation_v1.pdf`: the paper (v1, 23 pages).
- `paper/hard_sphere_boltzmann_relaxation_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 20:40:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982211** (`2026-12-29 20:56:07 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
