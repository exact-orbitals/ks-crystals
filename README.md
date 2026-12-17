# Exact Kohn–Sham representability for ideal crystals

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25337238.svg)](https://doi.org/10.5281/zenodo.25337238)

For ideal three-dimensional Coulomb crystals, at every positive temperature and in the ground state, every thermodynamic-limit electron density is reproduced exactly by non-interacting electrons in a periodic Kohn–Sham potential. The potential is in the Kato class, and in the ground state it is unique up to a constant. No potential in $L^3$ can do this. Both theorems are checked in Lean with no unproved input.

An ideal crystal here is a fixed motif of clamped point nuclei repeated over a Bravais lattice, with enough electrons in each primitive cell to make it neutral, and no defects. These densities are thermodynamic limits of the densities of supercell states: Gibbs states at positive temperature, and translation-invariant ground-state ensembles in the ground state. At least one such limit exists; it is not known whether the limit is unique, and every statement holds for every limit. Each limit density is continuous, has a positive lower bound and lies in $W^{2,2}$, and the representing potential is also in weak $L^3$. In the ground state the potential is unique almost everywhere up to an additive constant; at positive temperature, uniqueness of the representing potential is not proved and remains open. [STATEMENT.md](STATEMENT.md) gives the exact hypotheses and [SCOPE.md](SCOPE.md) the Lean theorem for each claim.

In density functional theory (DFT) the question answered here is non-interacting v-representability, also called the Kohn–Sham inverse problem: is the density-to-potential map of the Kohn–Sham system defined at the densities of these crystals, and is it single-valued? At positive temperature the setting is Mermin's finite-temperature Kohn–Sham theory, with Fermi–Dirac occupations. In the ground state, occupations at the Fermi level may be fractional, so the question there is ensemble v-representability. Uniqueness of the potential would be a Hohenberg–Kohn theorem for the Kohn–Sham system of a crystal: it is proved in the ground state, almost everywhere up to an additive constant, and is open at positive temperature.

This repository states each result, gives a written proof, and checks it in Lean. Each release is archived on Zenodo with its own DOI.

| Path | Content |
| --- | --- |
| [STATEMENT.md](STATEMENT.md) | The question, the setting, the theorems proved and the open problems |
| [SCOPE.md](SCOPE.md) | Each claim, its Lean theorem, and what is not claimed |
| [proofs/](proofs/) | A complete written proof of each theorem, opening with its relation to prior work |
| [lean/](lean/) | The standalone Lean project, with build steps; `AXIOMS.md` lists the axioms used |
| [CHANGELOG.md](CHANGELOG.md) | Theorems added, changed or withdrawn in each release |

To report an error, open an issue with the error-report form. Corrections appear as new tagged releases.

## Acknowledgments

We thank [Mateus Amin](https://github.com/MateusAmin) for his infrastructure support, which helped accelerate this project.

## Licence

Proofs and text are licensed under [CC BY 4.0](LICENSE). The Lean code in [lean/](lean/) is licensed under [Apache-2.0](lean/LICENSE).

The files in `lean/ThermalCrystals/ContinuumTargetBrouwer/` are adapted from [vltanh/lean4-fixed-point](https://github.com/vltanh/lean4-fixed-point) (Copyright (c) 2026 The-Anh Vu-Le, Apache-2.0); each keeps its original copyright header and names the upstream source and commit.
