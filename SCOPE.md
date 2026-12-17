# Scope: each claim and its Lean statement

This note pairs every assertion of [STATEMENT.md](STATEMENT.md) with the part of a Lean theorem that proves it, and says what each result does not claim. All theorems are in [lean/](lean/). Module and declaration names below are exact.

| Theorem | Lean theorem | Module |
| --- | --- | --- |
| 1, positive temperature | `ThermalCrystals.PhysicalBoundary.positive_temperature_representation` | `ThermalCrystals.PositiveTemperature` |
| 1, two weaker corollaries quantified over every crystal | `ThermalCrystals.PhysicalBoundary.positive_temperature_weakL3_boundary_with_residual`, `ThermalCrystals.PhysicalBoundary.positive_temperature_weakL3_boundary` | `ThermalCrystals.PositiveTemperature` |
| 2, ground state | `ThermalCrystals.Ground.ground_state_representation` | `ThermalCrystals.Ground.GroundState` |
| 2, its key estimate | `ThermalCrystals.Ground.ground_contact` | `ThermalCrystals.Ground.GroundState` |

None of these theorems takes a hypothesis beyond the crystal (`Λ : Lattice`, `M : NeutralMotif Λ`), the inverse temperature `0 < β` for Theorem 1, and the objects its conclusion quantifies over. Each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` ([lean/AXIOMS.md](lean/AXIOMS.md)).

## Definitions

| Statement | Lean |
| --- | --- |
| Bravais lattice | `Lattice`: an invertible real 3×3 matrix of primitive vectors |
| Neutral motif | `NeutralMotif Λ`: a nonempty finite set of sites distinct modulo `Λ`, positive real charges, positive integer `q` equal to their sum |
| Supercell Gibbs state | `GibbsCell M β l`: a complete orthonormal eigenbasis of the supercell Hamiltonian (Fourier kinetic operator plus the Coulomb energy through the periodic Green kernel of the supercell) in the full fermionic space or one fixed spin sector, with canonical weights at `β` |
| Supercell ground ensemble | `GroundCell M l`: weights on minimal levels only, on the full fermionic space, invariant under primitive translations |
| Density limit | `IsGibbsLimit M β ν`; `GroundSequence M` with `GroundSequence.Converges ν`: convergence of the folded primitive-cell density against every continuous test, along sizes tending to infinity |
| Kato class | `Kato Λ v`: measurable, and `sup_x ∫_{B(x,r)} |v(y)|/|x−y| dy → 0` as `r → 0` for the periodic lift |
| Weak L³ per cell | `PhysicalBoundary.WeakCellL3 Λ v` |
| `n ∈ W^{2,2}` | `InW2p Λ 2 n`: `n ∈ L²` with a Laplacian in `L²` |
| Positive temperature representation | `BlochFDRep Λ β μ v n`: an eigenbasis of the Bloch form of `v` in every fibre, and `n` equals the Brillouin-zone average of the Fermi–Dirac fibre densities almost everywhere |
| Ground-state representation | `GroundOccupation Λ v μ q`: in almost every fibre, occupations 2 below `μ`, 0 above, free in `[0,2]` at `μ` on an eigenbasis of the Bloch form; finite kinetic energy; total occupation `q`; with `O.density =ᵐ n` |
| Periodic Green function `G`; nuclear potential `V_G` | `IsPeriodicGreen Λ G`: integrable, mean zero, weak equation `−ΔG = 4π(δ₀ − 1/|Q|)`; `PhysicalBoundary.nuclear Λ M G`. One in `L²` exists for every lattice: `ThermalCrystals.periodicGreen_exists`, so the quantifier over `G` in Theorem 1 is not empty |

## Theorem 1 (`positive_temperature_representation M hβ`)

| STATEMENT.md | Conjunct |
| --- | --- |
| A density limit of the Gibbs states exists | `∃ ν, IsFiniteMeasure ν ∧ IsGibbsLimit M β ν` |
| (intermediate step) every finite Gibbs limit has the signed Ward estimate for each admissible Green function | `GibbsWardPassage Λ M β` |
| `ν` has a continuous density `n` | `W.d : C(Cell, ℝ)`, `ν = (cellMeasure Λ).withDensity (ofReal ∘ W.d)` |
| positive lower bound | `∃ m > 0, ∀ x, m ≤ W.d x` |
| `q` electrons per cell | `∫ W.d ∂cellMeasure Λ = M.q` |
| `n ∈ W^{2,2}` | `InW2p Λ 2 W.d`, `IsLaplacian Λ W.d W.g` |
| a potential represents `n` at `β`, `μ = 0` | `Nonempty (BlochFDRep Λ β 0 v W.d)` |
| Kato, `L²`, weak `L³`, form domain `H¹` | `Kato Λ v`, `MemLp v 2`, `WeakCellL3 Λ v`, `∀ φ, FormDom v φ ↔ MemH1 φ` |
| `v − Δn/(4n) ∈ L³` | `MemLp (v − W.g/(4 W.d)) 3` |
| for every periodic Green function `G ∈ L²`, `v + V_G ∈ L³` | the conclusion holds `∀ G, IsPeriodicGreen Λ G → MemLp G 2 → …`, with `MemLp (v + nuclear Λ M G) 3` |
| no `L³` potential represents `n` at any `μ` | `∀ w μ, MemLp w 3 → ¬ Nonempty (BlochFDRep Λ β μ w W.d)` |

The two corollaries are quantified over every lattice, motif, `β > 0` and finite Gibbs limit, and keep less. `positive_temperature_weakL3_boundary` (`CrystalBoundary`) states that the limit has a continuous density with a positive lower bound and `q` electrons per cell, that a weak-`L³` potential represents it at `β` and `μ = 0`, and that no `L³` potential represents it at any `μ`. `positive_temperature_weakL3_boundary_with_residual` (`CrystalBoundaryWithResidual`) adds that the density has a Laplacian in `L²` and that `v − Δn/(4n) ∈ L³`. Neither states existence of a limit, the Kato class, the form domain or `v + V_G ∈ L³`; these are in `positive_temperature_representation`.

## Theorem 2 (`ground_state_representation M`)

| STATEMENT.md | Part of `ground_state_representation M` |
| --- | --- |
| A density limit of the ground ensembles exists | `∃ ν, IsFiniteMeasure ν ∧ ∃ G : GroundSequence M, G.Converges ν` |
| continuous density, floor, `q` per cell, `W^{2,2}` | `n : C(Cell, ℝ)`, `∃ c > 0, ∀ x, c ≤ n x`, `ν = …withDensity n`, `∫ n = M.q`, `InW2p Λ 2 n` |
| a Kato potential represents `n` at total occupation `q` | `O : GroundOccupation Λ v μ M.q`, `O.density =ᵐ n`, `Kato Λ v` |
| weak `L³`; `v + V_G ∈ L³` for the Green function `G` the theorem provides | `∃ green, IsPeriodicGreen Λ green ∧ ColdCrystalBoundary M green`; inside it `WeakCellL3 Λ v`, `MemLp (v + nuclear Λ M green) 3` |
| every representation has occupation `q`; Kato potentials unique almost everywhere up to an additive constant | `∀ w μ' q' (W : GroundOccupation Λ w μ' q'), W.density =ᵐ n → q' = M.q ∧ (Kato Λ w → ∃ c, w =ᵐ v + c)` |
| no `L³` potential represents `n` | `∀ w μ' q', MemLp w 3 → ¬ ∃ W : GroundOccupation Λ w μ' q', W.density =ᵐ n` |

## What the results do not claim

- It is not known whether the density limit is unique; every statement holds for every limit.
- Theorem 1 does not state uniqueness of the potential.
- Nuclei are clamped at a perfect lattice; nothing is claimed for defects, disorder, surfaces or moving nuclei. The proof uses exact periodicity throughout: the supercells are tori built from identical copies of one neutral cell, the limits are taken among translation-invariant states, and the inverse is solved cell by cell through the Bloch decomposition. A defect or a surface breaks that periodicity.
- Theorem 2 concerns ground-state ensembles invariant under primitive translations; nothing is claimed about the limit `β → ∞` of Theorem 1.
- Spin-resolved densities are not covered.
- Nothing is claimed about any approximate exchange-correlation functional.
