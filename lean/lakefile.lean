import Lake
open Lake DSL

package release where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib Common where
  globs := #[.submodules `Common]

@[default_target]
lean_lib ThermalCrystals where
  globs := #[.submodules `ThermalCrystals]

@[default_target]
lean_lib Solution

lean_lib Challenge
