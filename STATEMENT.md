# Statement

## Question

Is the electron density of every ideal crystal (a fixed motif of clamped point nuclei repeated over a Bravais lattice, with enough electrons in each primitive cell to make it neutral, and no defects) exactly the Kohn–Sham density of an ordinary periodic Kato potential, unique up to a constant, at every positive temperature and in its ground state? Theorems 1 and 2 below prove this apart from the open problems listed at the end.

## Setting

Both theorems use one setting.

- **Crystal.** A Bravais lattice $\Lambda\subset\mathbb R^3$ and a neutral motif: finitely many point nuclei at sites distinct modulo $\Lambda$, with positive charges $Z_a$ whose sum is a positive integer $q$. The nuclei are clamped. The crystal has $q$ electrons per primitive cell.
- **Supercells.** For each $l\ge1$, the torus $\mathbb R^3/l\Lambda$ holds the $l^3$ translated copies of the motif and $q\,l^3$ electrons with spin, interacting through the periodic Coulomb kernel of the supercell, with the exact kinetic energy.
- **Limits.** A density limit is a finite measure $\nu$ on the primitive cell that is the limit, against every continuous periodic test function, of the electron densities of a sequence of supercell states folded onto the primitive cell. At inverse temperature $\beta>0$ the sequence has strictly increasing sizes $l_1<l_2<\cdots$ and at each size the canonical Gibbs state, on the full antisymmetric space or on one sector of fixed spin counts; the sector may change along the sequence. In the ground state the sizes tend to infinity and at each size the state is any ensemble of ground states of the supercell Hamiltonian on the full antisymmetric space (both spins, every spin count) that is invariant under the primitive translations.
- **Nuclear potential.** A periodic Green function is an integrable function $G$ on the primitive cell with mean zero and $-\Delta G=4\pi(\delta_0-1/|Q|)$ in the weak sense, where $|Q|$ is the cell volume. It defines the periodic potential of the nuclei, $V_G(x)=\sum_aZ_aG(x-R_a)$, with $R_a$ the sites of the motif.
- **Kohn–Sham representation.** A periodic potential $v$ represents a density $n$ at inverse temperature $\beta$ and chemical potential $\mu$ when $n$ equals, almost everywhere, the Brillouin-zone average of the Fermi–Dirac densities, with both spins, of the Bloch Hamiltonians $-\tfrac12\Delta+v$ (atomic units) in every fibre. In the ground state, in almost every fibre, the occupation is $2$ below the Fermi level, $0$ above it and free in $[0,2]$ at it, and $n$ equals the resulting density almost everywhere, with total occupation $q$ per cell. The densities in the theorems are continuous, so this fixes them everywhere.
- **Green functions exist.** Periodic Green functions in $L^2$ exist for every lattice.
- **Classes.** The Kato class $K_3$ of periodic potentials (measurable, Newton-weighted mass on small balls tending to zero uniformly in the centre); $L^p$ of the primitive cell; weak $L^3$ per cell.

## Proved

Both theorems are checked in Lean with no unproved input (see [lean/AXIOMS.md](lean/AXIOMS.md)). [SCOPE.md](SCOPE.md) maps each assertion to its Lean statement.

**Theorem 1 (positive temperature).** For every crystal and every $\beta>0$, a density limit of the Gibbs states exists. Every such limit $\nu$ has a continuous density $n$ with a positive lower bound, $q$ electrons per cell and $n\in W^{2,2}$. For every periodic Green function $G$ in $L^2$, a periodic potential $v$ represents $n$ at $\beta$ and $\mu=0$; it is in the Kato class, in $L^2$ and in weak $L^3$, its form domain is $H^1$, $v-\Delta n/(4n)\in L^3$, and $v+V_G\in L^3$. No potential in $L^3$ represents $n$ at any chemical potential. Written proof: [proofs/positive-temperature.md](proofs/positive-temperature.md).

**Theorem 2 (ground state).** For every crystal, a density limit of the ground-state ensembles exists. There is a periodic Green function $G$ such that every such limit $\nu$ has a continuous density $n$ with a positive lower bound, $q$ electrons per cell and $n\in W^{2,2}$, and a periodic Kato potential $v$, in weak $L^3$, represents $n$ in the ground state at total occupation $q$, with $v+V_G\in L^3$. Every ground-state representation of $n$, at any Fermi level and any total occupation, has total occupation $q$, and every Kato potential that represents $n$ equals $v$ almost everywhere up to an additive constant. No potential in $L^3$ represents $n$ at any Fermi level and any total occupation. Written proof: [proofs/ground-state.md](proofs/ground-state.md).

## Not claimed

- Uniqueness of the density limit: it is not known whether the limit is unique. Each statement holds for every limit.
- At positive temperature, uniqueness of the representing potential is not part of Theorem 1.
- No statement about the limit $\beta\to\infty$, about moving nuclei, defects, or spin-resolved densities.
- No statement about the accuracy of any approximate exchange-correlation functional.

## Open problems

| Problem | Status |
| --- | --- |
| Uniqueness of the density limit, at each temperature and in the ground state | open |
| At positive temperature, the representing Kato potential is unique almost everywhere up to an additive constant | open |
| Each spin density of positive limiting mass in a fixed collinear spin sector has its own ordinary periodic Kato potential | open |
