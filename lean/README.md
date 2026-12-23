# Lean proof

A standalone Lean 4 project with the main theorems of the paper and every module they import from
this project (1,961 files in `Common` and `ThermalCrystals`). Mathlib is the only direct
requirement. The Lean code is licensed under [Apache-2.0](LICENSE).

| Result in the paper | Theorem (namespace `ThermalCrystals`) | Module |
| --- | --- | --- |
| Theorem 1 | `Interacting.positive_temperature_representation` | `ThermalCrystals.PositiveTemperature` |
| Corollary to Theorem 1, each spin density | `Interacting.spin_density_representation` | `ThermalCrystals.SpinDensityRepresentation` |
| Corollary to Theorem 1, the two spins together | `Interacting.IsGibbsLimit.exists_spin_limits` | `ThermalCrystals.SpinDensityRepresentation` |
| Theorem 2 | `Ground.ground_state_representation` | `ThermalCrystals.Ground.GroundState` |
| Theorem 3 | `one_body_inverse` | `ThermalCrystals.OneBodyInverse` |
| Theorem 3, the converse | `one_body_density_regularity` | `ThermalCrystals.OneBodyInverse` |
| Theorem 4 | `density_limit_regularity` | `ThermalCrystals.DensityRegularity` |
| Theorem 5 | `Interacting.uniform_density_floor` | `ThermalCrystals.UniformDensityFloor` |
| Theorem 6 | `Ground.ground_density_floor` | `ThermalCrystals.Ground.GroundDensityFloor` |
| Section 8, both consequences | `crystal_potential` | `ThermalCrystals.CrystalPotential` |
| Section 2, the classes of potentials | `potential_classes` | `ThermalCrystals.PotentialClasses` |
| Section 8, the Hartree potential is continuous and bounded | `Interacting.hartree_continuous` | `ThermalCrystals.ExchangeCorrelation` |

`ThermalCrystals/MainDefinitions.lean` has every definition that these statements use and nothing
else, and it imports only Mathlib. `Challenge.lean` is one file with these definitions and the
twelve main theorems as statements without proofs. To check what the project proves, it is enough to read
that file. `lake comparator`, on Linux with `bubblewrap` installed, reads `comparator.json` and checks
that the project proves exactly the statements in `Challenge.lean`.

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain is `leanprover/lean4:v4.36.0` and
Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json` pins every
dependency).

```sh
lake exe cache get
lake build
```

`lake build` also builds `Solution.lean`, which fails unless every main theorem depends only on
`propext`, `Classical.choice`, `Quot.sound`. `MANIFEST.sha256` lists the SHA-256 of every file; its
last line is the hash of the list.

## Words in the names

The paper calls a state with one electron at a fixed position a state with that electron *held*.
The names in Lean use these words.

| Word | Meaning |
| --- | --- |
| motif | the nuclei in one primitive cell, with their charges |
| supercell | the finite piece `Q_l` of the crystal, with `l³` primitive cells and periodic boundary conditions |
| sector | the space of states with a fixed number of electrons |
| mode | a plane wave of the piece, given by its integer frequency |
| Green function | the periodic Coulomb potential of a unit charge and a uniform background |
| smear | a smooth radial probability density of small support that replaces a point charge |
| folded | averaged over the primitive cells of the piece |
| tag | the electron that is held |
| spectators | the other electrons |
| column | the state of the spectators, with the spin of the tag and the label of the state in the mixture, as a function of the position of the tag |
| fibre | the same with the positions of the spectators fixed: a function of the tag alone |
| chart | a ball in `ℝ³` that the projection to the piece maps one to one |
| lift | in `chart` and `greenProjection`: the periodic function on `ℝ³`; in Appendix E: the part of angular degree `k` as a radial function in `2k + 3` dimensions |
| hole | a ball around a nucleus or a point without spectators; two holes when two electrons are held |
| mask | the cutoff that makes a hole |
| trace | the value at the center of the part of angular degree `k`, divided by `r^k` |
| jet | a function with its weak derivatives up to a given order |
| conormal | about derivatives along vector fields that are tangent to the set where the potential is singular |
| count | the number of electrons in a ball |
| shell, collar | the set between two concentric balls; a thin shell at the boundary of a ball |
| window | a ball in which a trial state changes the electrons |
| crowding | the bounds on the probability of many electrons in one ball |
| occupation | `⟨a*(f) a(f)⟩` for an orbital `f`, or the filling of a Bloch orbital |

| Namespace | Content |
| --- | --- |
| `Interacting` | the finite pieces at positive temperature, their limits, Theorem 1 and its corollary |
| `Ground` | the ground states: Theorem 2, and the absence of zeros in the ground state |
| `PrescribedDensity`, `Uniqueness` | the inverse problem without interaction |
| `Crowding`, `Compression`, `GridMinimizer` | the energy per cell and the moments of the number of electrons in a ball |
| `ForceBalance` | second derivatives and forces in the finite pieces, and the two derivatives of the density |
| `Spectator` | the absence of zeros at positive temperature |
| `Ground.ColumnRegularity`, `Ground.LiftRegularity` | the regularity of the state with one or two electrons held |
| `Ground.RetainedSequence` | the state that a zero of the density leaves behind |
