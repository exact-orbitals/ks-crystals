# Lean proof

A standalone Lean 4 project holding the main theorems and every
module they import from this project (3597 files in `Common`, `ThermalCrystals`).
Mathlib is the only direct Lake requirement.

| Theorem | Module |
| --- | --- |
| `ThermalCrystals.PhysicalBoundary.positive_temperature_representation` | `ThermalCrystals.PositiveTemperature` |
| `ThermalCrystals.PhysicalBoundary.positive_temperature_weakL3_boundary_with_residual` | `ThermalCrystals.PositiveTemperature` |
| `ThermalCrystals.PhysicalBoundary.positive_temperature_weakL3_boundary` | `ThermalCrystals.PositiveTemperature` |
| `ThermalCrystals.Ground.ground_contact` | `ThermalCrystals.Ground.GroundState` |
| `ThermalCrystals.Ground.ground_state_representation` | `ThermalCrystals.Ground.GroundState` |

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain is `leanprover/lean4:v4.36.0` and
Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json` pins every dependency).

```sh
lake exe cache get
lake build
```

`lake build` also builds `AxiomCheck.lean`, which fails unless every main theorem
depends only on `propext`, `Classical.choice`, `Quot.sound`. `MANIFEST.sha256` lists
the SHA-256 of every file; its last line is the hash of the list.
