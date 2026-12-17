import ThermalCrystals.GridValueSupport

/-!
# Finite-grid feasibility, constrained minimization and uniform weighted support

`grid_feasibility` gives faithful strictly capped
finite-kinetic states of the physical target density. `constrained_grid_minimizer`
proves actual constrained attainment. `uniform_grid_value_support` and
`grid_minimizer_and_support` give support of the actual convex value function on
its full finite domain, with a weighted dual bound uniform over the prescribed
target class and all positive grid sizes. All spectral, Sobolev, entropy, mixture,
compactness and local-feasibility transfers are proved in the imported modules.
-/
