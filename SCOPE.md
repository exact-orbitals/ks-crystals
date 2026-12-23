# Scope: each claim and its Lean statement

This note pairs every assertion of [STATEMENT.md](STATEMENT.md) with the part of a Lean theorem that proves it, and says what each result does not claim. All theorems are in [lean/](lean/). Module and declaration names below are exact. The definitions are in `ThermalCrystals.MainDefinitions`; `lean/Challenge.lean` has them together with the statements of the twelve main theorems in one file that imports only Mathlib.

| Theorem | Lean theorem | Module |
| --- | --- | --- |
| 1, positive temperature | `ThermalCrystals.Interacting.positive_temperature_representation` | `ThermalCrystals.PositiveTemperature` |
| Corollary, each spin density | `ThermalCrystals.Interacting.spin_density_representation` | `ThermalCrystals.SpinDensityRepresentation` |
| Corollary, last sentence | `ThermalCrystals.Interacting.IsGibbsLimit.exists_spin_limits` | the same module |
| 2, ground state | `ThermalCrystals.Ground.ground_state_representation` | `ThermalCrystals.Ground.GroundState` |

None of these theorems takes a hypothesis beyond the crystal (`Λ : Lattice`, `M : NeutralMotif Λ`), a periodic Green function `G`, the inverse temperature `0 < β` for Theorem 1 and its corollary, and the objects its conclusion quantifies over. Each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` ([lean/AXIOMS.md](lean/AXIOMS.md)).

## Definitions

| Statement | Lean |
| --- | --- |
| Bravais lattice | `Lattice`: an invertible real 3×3 matrix of primitive vectors |
| Neutral motif | `NeutralMotif Λ`: a nonempty finite set of sites distinct modulo `Λ`, positive real charges, positive integer `q` equal to their sum |
| Supercell Gibbs state | `GibbsCell M β l`: a complete orthonormal eigenbasis of the supercell Hamiltonian (Fourier kinetic operator plus the Coulomb energy through the periodic Green kernel of the supercell) in the full fermionic space or one fixed spin sector, with canonical weights at `β` |
| Mixture of ground states of a supercell | `GroundMixture M l`: the eigenbasis of a `GibbsCell` on the full fermionic space, with any weights of sum one on the levels of lowest energy |
| Density limit | `IsGibbsLimit M β t ν` and `IsGroundLimit M ν`: convergence of the folded primitive-cell density against every continuous test, along sizes that tend to infinity; `ν` is a finite measure. `t : ∀ l, SpinTrace (M.q * l ^ 3)` says for each size `l` whether the numbers of electrons of each spin are free or fixed |
| Limit of the densities of one spin | `IsSpinGibbsLimit M β t {s} ν`: the same convergence for `GibbsCell.spinMeasure`, the folded law of the electrons of spin `s` |
| Kato class | `Kato Λ v`: measurable, and `sup_x ∫_{B(x,r)} |v(y)|/|x−y| dy → 0` as `r → 0` for the periodic lift |
| Weak L³ per cell | `Interacting.WeakCellL3 Λ v` |
| `n ∈ W^{2,2}` | `InW2p Λ 2 n`: `n ∈ L²` with a Laplacian in `L²` |
| Positive temperature representation | `BlochFDRep Λ β μ v n`: an eigenbasis of the Bloch form of `v` in every fiber, and `n` equals the Brillouin-zone average of the Fermi–Dirac fiber densities almost everywhere |
| Representation of the density of one spin | `SpinBlochFDRep Λ β μ v n`: the same with the occupations of one spin, `spinOccupation β μ ε = 1 / (1 + exp (β (ε - μ)))` |
| Ground-state representation | `GroundOccupation Λ v μ q`: in almost every fiber, occupations 2 below `μ`, 0 above, free in `[0,2]` at `μ` on an eigenbasis of the Bloch form; total occupation `q`; with `O.density =ᵐ n` |
| Classes of potentials: `L³ ⊂` weak `L³ ⊂ L² ⊂` Kato class on the cell | `ThermalCrystals.potential_classes` |
| Periodic Green function `G`; nuclear potential `V_G` | `IsPeriodicGreen Λ G`: integrable, mean zero, weak equation `−ΔG = 4π(δ₀ − 1/|Q|)`; `Interacting.nuclear Λ M G`. One exists for every lattice: `ThermalCrystals.periodicGreen_exists`, so the theorems that take `G` are not empty. Every one is in `L²`: `Interacting.periodicGreen_memLp_two` |

## Theorems 1 and 2 (`positive_temperature_representation M hG hβ t`, `ground_state_representation M hG`)

`hG : IsPeriodicGreen Λ G`. The two Lean statements have the same parts in the same order.

| STATEMENT.md | Theorem 1 | Theorem 2 |
| --- | --- | --- |
| a density limit exists, for every choice `t` of the spin numbers in Theorem 1 | `∃ ν, IsGibbsLimit M β t ν` | `∃ ν, IsGroundLimit M ν` |
| for every density limit `ν` there are | `n : C(Cell, ℝ)`, `v` | `n : C(Cell, ℝ)`, `v`, `μ`, `O : GroundOccupation Λ v μ M.q` |
| `ν` has the continuous density `n` | `ν = (cellMeasure Λ).withDensity (ofReal ∘ n)` | the same |
| positive minimum | `∃ m > 0, ∀ x, m ≤ n x` | the same |
| `q` electrons per cell | `∫ n ∂cellMeasure Λ = M.q` | the same |
| `n ∈ W^{2,2}` | `InW2p Λ 2 n` | the same |
| `v` is a Kato potential in weak `L³` | `Kato Λ v`, `WeakCellL3 Λ v` | the same |
| `v` represents `n` | `Nonempty (BlochFDRep Λ β 0 v n)` | `O.density =ᵐ n` |
| `v + V_G ∈ L³` | `MemLp (v + nuclear Λ M G) 3` | the same |
| uniqueness | `∀ w μ, Kato Λ w → Nonempty (BlochFDRep Λ β μ w n) → w =ᵐ v + μ` | `∀ w μ' q' (W : GroundOccupation Λ w μ' q'), W.density =ᵐ n → q' = M.q ∧ (Kato Λ w → ∃ c, w =ᵐ v + c)` |
| no `L³` potential represents `n` | `∀ w μ, MemLp w 3 → ¬ Nonempty (BlochFDRep Λ β μ w n)` | `∀ w μ' q', MemLp w 3 → ¬ ∃ W : GroundOccupation Λ w μ' q', W.density =ᵐ n` |

## Corollary to Theorem 1 (`spin_density_representation M hG hβ t s ν`)

The hypotheses are `IsSpinGibbsLimit M β t {s} ν` and `ν ≠ 0`. The conclusion has the parts of Theorem 1 for `ν` and its density `n`, without the mass, which is that of `ν`. "With the occupations of one spin" reads `SpinBlochFDRep Λ β μ v n`.

## Further results

| STATEMENT.md | Lean theorem | Module |
| --- | --- | --- |
| Theorem 3, parts (a) and (c) at `β > 0` | `ThermalCrystals.one_body_inverse`, first conjunct | `ThermalCrystals.OneBodyInverse` |
| Theorem 3, parts (b) and (c) in the ground state | the same theorem, second conjunct | the same module |
| Theorem 3, converse at positive temperature | `ThermalCrystals.one_body_density_regularity` | the same module |
| Theorem 4 | `ThermalCrystals.density_limit_regularity` | `ThermalCrystals.DensityRegularity` |
| Theorem 5 | `ThermalCrystals.Interacting.uniform_density_floor` | `ThermalCrystals.UniformDensityFloor` |
| Theorem 6 | `ThermalCrystals.Ground.ground_density_floor` | `ThermalCrystals.Ground.GroundDensityFloor` |
| The Hartree potential converges at every point and is continuous and bounded | `ThermalCrystals.Interacting.hartree_continuous` for `Interacting.hartree Λ G n` | `ThermalCrystals.ExchangeCorrelation` |
| Exchange and correlation; charges | `ThermalCrystals.crystal_potential`, first and second conjunct | `ThermalCrystals.CrystalPotential` |

`one_body_inverse` takes a lattice, a continuous `n` with a positive minimum and a Laplacian `g ∈ L²` of `n` (`IsLaplacian L n g`). `one_body_density_regularity` takes a lattice, `β > 0`, any `μ` and any `v ∈ L²`, and gives such `n` and `g` with `Nonempty (BlochFDRep L β μ v n)`; every other density of `v` at `β` and `μ` equals `n` almost everywhere.

## What the results do not claim

- It is not known whether the density limit is unique; every statement holds for every limit.
- Nuclei are clamped at a perfect lattice; nothing is claimed for defects, disorder, surfaces or moving nuclei. The proof uses exact periodicity throughout: the supercells are tori built from identical copies of one neutral cell, the states are averaged over the translations of the lattice, and the inverse is solved cell by cell through the Bloch decomposition. A defect or a surface breaks that periodicity.
- Theorem 2 concerns the ground states themselves; nothing is claimed about the limit `β → ∞` of Theorem 1.
- Nothing is claimed about the density of one spin in the ground state.
- Nothing is claimed about any approximate exchange–correlation functional.
