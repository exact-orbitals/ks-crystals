# Every Ideal Crystal Has a Kohn–Sham Potential

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25337238.svg)](https://doi.org/10.5281/zenodo.25337238) [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000208.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000208)

[Paper (PDF)](paper/ks-crystals.pdf) · [Statement](STATEMENT.md) · [Scope and Lean theorems](SCOPE.md) · [Challenge.lean](lean/Challenge.lean) · [Build](lean/README.md)

Kohn–Sham theory replaces the interacting electrons of a solid with noninteracting electrons that have the same density. The replacement is exact only if some potential gives them this density, and whether one exists has remained open. We prove that every ideal crystal has such a potential. The crystal is neutral, with point nuclei fixed on a three-dimensional lattice and electrons that repel one another with the full Coulomb interaction. A density of the crystal is a limit of the densities of larger and larger periodic pieces. Such limits exist, and each of them, in the ground state and at every positive temperature, is exactly the density of noninteracting electrons in a periodic potential, whether the crystal is a metal or an insulator. Among periodic potentials in the Kato class, this potential is unique up to a constant. The exact exchange–correlation potential therefore exists for every crystal, and its cube is integrable, so it has no $1/r$ term at a nucleus.

The proof rests on a general theorem: every periodic density with square-integrable second derivatives and no zeros has a Kohn–Sham potential. For a crystal, the first property follows from comparing energies when one electron moves a short distance, while the second has two origins: thermal motion at positive temperature and, in the ground state, the nuclei. With one electron near a zero, the density of the others would vanish at every other nucleus, and that costs too much energy. The whole proof is checked in Lean.

**Read the paper: [Every Ideal Crystal Has a Kohn–Sham Potential](paper/ks-crystals.pdf).** We welcome questions, comments, and critical feedback on the paper. We plan to post it on arXiv in mathematical physics (math-ph) and are looking for an endorser. If you have feedback, or if you have read the paper and would be willing to endorse it, please write to [victor.amin@ncis.org](mailto:victor.amin@ncis.org).

![Periodic pieces of a crystal, a limit of their densities, and a periodic potential with the same density](figures/theorems.png)

*What the theorems say (schematic).* (a) Periodic pieces of a crystal, drawn in two dimensions. Filled circles are nuclei, and open circles are electrons that repel one another. (b) A limit of the densities of these pieces, averaged over their cells, along the line through two nuclei. It has a cusp at each nucleus and a positive minimum. (c) A periodic potential in which electrons that do not interact have the same density, with its bands, which are filled up to the Fermi level in the ground state. The crystal drawn here is a metal. The theorems hold for insulators as well.

## Why a density might have no potential

For one electron, the density $n$ gives the potential by a formula, $v-e=\Delta\sqrt n/(2\sqrt n)$, where $e$ is the energy of the orbital. It recovers the attraction of a nucleus, $-Z/r$, from the cusp of the density there. Because the formula divides by the density, however, it fails at a zero, where it gives a barrier that grows like $1/r^2$ and lies outside the Kato class. It also takes two derivatives, so it fails at a crease as well: there it gives a delta function, which is not a potential in the ordinary sense.

![A cusp, a zero, and a crease of a one-electron density, and the potentials they give](figures/one-electron.png)

*What a density can do to its potential, for one electron.* Top row, the orbital $\sqrt n$ along a line; bottom row, the potential that the formula gives, in atomic units. The cubes show where the orbital has its cusp, zero, or crease: at a point in (a) and (b), and on a plane in (c).

Two electrons of opposite spin in one orbital obey the same formula. As soon as a second orbital is occupied, however, the orbitals can no longer be read from the density alone, and there is no such formula. Surprisingly, a periodic density with two derivatives and no zeros still has a potential, for any number of electrons per cell, and the density of a crystal has both properties.

## In the language of density functional theory

In density functional theory (DFT), the question is whether the density of a crystal is noninteracting *v*-representable, that is, whether it is also the density of noninteracting electrons in some potential. We show that it is. At positive temperature the noninteracting electrons have Fermi–Dirac occupations, as in Mermin's theory. In the ground state the orbitals at the Fermi level may be partly filled, which is known as ensemble *v*-representability.

Finding the potential from the density is the Kohn–Sham inverse problem. For a crystal it has exactly one solution among periodic potentials in the Kato class, up to a constant. That there is only one is the Hohenberg–Kohn theorem for these electrons.

## Further results and open questions

The attraction of the bare nuclei cannot be screened away: no potential in $L^3$ represents the density of a crystal, and the largest values of the potential come from the nuclei alone. At positive temperature, moreover, each spin has a potential of its own.

Two questions remain open. Is the limit that defines the density unique? And does each spin have its own potential in the ground state, as it does at positive temperature?

## The proof is checked in Lean

Every result stated in the paper has a counterpart in Lean, proved from the three standard axioms of Lean's mathematical library, Mathlib. A reader who trusts Lean and these axioms needs to check only that the definitions and statements in Lean say what the paper says. One file, [Challenge.lean](lean/Challenge.lean), holds them without the proofs, and [SCOPE.md](SCOPE.md) sets each claim beside its Lean theorem.

With [elan](https://github.com/leanprover/elan) installed, these commands check the proof:

```sh
cd lean
lake exe cache get
lake build
```

The build fails if a main theorem depends on any axiom beyond these three. On Linux with `bubblewrap` installed, `lake comparator` also checks that the project proves exactly the statements in `Challenge.lean`; [lean/README.md](lean/README.md) has the details.

## Use of AI

The written proof and its Lean formalization were generated entirely by AI models, using a multi-agent discovery system developed by the author. The author set the goal and the standard of proof, directed the work, and decided which results the paper claims. Section 9 of the paper gives the full account.

## Contents

| Path | Content |
| --- | --- |
| [paper/ks-crystals.pdf](paper/ks-crystals.pdf) | The paper, with the full proofs in Appendices A to H |
| [paper/figures/](paper/figures) | The scripts and data for the figures of the paper |
| [STATEMENT.md](STATEMENT.md) | The question, the setting, the theorems, and the open problems |
| [SCOPE.md](SCOPE.md) | Each claim, its Lean theorem, and what is not claimed |
| [lean/](lean/) | The Lean project, with build steps; `AXIOMS.md` lists the axioms it uses |
| [CHANGELOG.md](CHANGELOG.md) | What each release adds, changes, or withdraws |

To report an error, please open an issue with the error-report form. Corrections appear in new releases, each archived on Zenodo with its own DOI.

## Acknowledgments

We thank [Mateus Amin](https://github.com/MateusAmin) for his infrastructure support, which helped accelerate this project.

## License

This repository is licensed under [Apache-2.0](LICENSE): the Lean code, the documentation, and the scripts and data for the figures. The paper, [ks-crystals.pdf](paper/ks-crystals.pdf), and its figures, two of which are also in [figures/](figures), are licensed under [CC BY 4.0](paper/CC-BY-4.0.txt).

The files in `lean/ThermalCrystals/Brouwer/` are adapted from [vltanh/lean4-fixed-point](https://github.com/vltanh/lean4-fixed-point) (Copyright (c) 2026 The-Anh Vu-Le, Apache-2.0); each keeps its original copyright header and names the upstream source and commit.
