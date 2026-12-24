# Changelog

## v1.1.3

- Licenses: the documentation, and the scripts and data for the figures, are now under Apache-2.0, like the Lean code. CC BY 4.0 is the license of the paper and its figures.

The paper, the theorems and the Lean proof are those of v1.1.

## v1.1.2

- License files: `LICENSE` is now Apache-2.0, the license of the Lean code, which is the one that the Palomar registry records. The text of CC BY 4.0, the license of the paper, its figures, and all other text, is in `paper/CC-BY-4.0.txt`. Both licenses apply to the same material as before.
- `lean/formalization.yaml`, the description for the registry: `project.license` is Apache-2.0, and the entry for the paper names CC BY 4.0. The source note says which results version 1.0 presented first and what has been added since, and version 1.0 is listed as an earlier formalization.

The paper, the theorems and the Lean proof are those of v1.1.

## v1.1.1

- `lean/formalization.yaml`: the source note says that the literature search concerned three-dimensional periodic crystals with Coulomb repulsion.
- `CITATION.cff` has the DOI of v1.1.

The paper, the theorems and the Lean proof are those of v1.1.

## v1.1

New results:

- Theorem 1, positive temperature: the representing potential is unique among periodic Kato potentials. One that represents the density at chemical potential $\mu$ equals $v+\mu$ almost everywhere.
- Corollary to Theorem 1, each spin density: at positive temperature, every nonzero limit of the density of the electrons of one spin has its own periodic Kato potential, unique up to a constant. Every density limit is the sum of a limit for spin up and a limit for spin down.
- Theorem 2, ground state: the statement holds for the density limits of all mixtures of ground states, whether or not they are invariant under the translations of the lattice, and for every periodic Green function.
- Theorem 3, converse: at positive temperature, the density of every real potential in $L^2$ is continuous and has a positive minimum and $\Delta n\in L^2$.
- Contents of the potential: the exchange–correlation part of the potential of a crystal density lies in $L^3$, and the high level sets of the potential count the nuclear charges.

Results of the proofs that are now stated on their own: the one-body inverse on any lattice (Theorem 3), two derivatives of every density limit (Theorem 4), and no zeros of the density (Theorem 5 at positive temperature, Theorem 6 in the ground state).

Proofs: a paper, with the full proofs in Appendices A to H, replaces the two written proofs of v1.0. The ground-state proof is more than a third shorter. At positive temperature one argument gives the total density and each spin density. The Lean proof follows the paper and has about 2,000 files in place of 3,597.

The Lean project: files and theorems have names in the words of the paper, and `lean/README.md` explains the words. `lean/ThermalCrystals/MainDefinitions.lean` has every definition that the main theorems use. `lean/Challenge.lean` states the twelve main theorems with these definitions in one file that imports only Mathlib, and `lean/comparator.json` lets Lean's comparator check that the project proves exactly these statements.

No longer stated on their own: `positive_temperature_weakL3_boundary` and `positive_temperature_weakL3_boundary_with_residual`. Theorem 1 contains both.

## v1.0

- Theorem 1, positive temperature: every density limit of an ideal crystal has a positive $W^{2,2}$ density, represented by a periodic Kato potential; no $L^3$ potential represents it.
- Theorem 2, ground state: the same for ground-state ensembles, with the representing Kato potential unique almost everywhere up to an additive constant.
- Both theorems checked in Lean from the standard axioms only.
