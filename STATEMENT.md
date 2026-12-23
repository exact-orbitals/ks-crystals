# Statement

## Question

Is the electron density of every ideal crystal (a fixed motif of clamped point nuclei repeated over a Bravais lattice, with enough electrons in each primitive cell to make it neutral, and no defects) exactly the Kohn–Sham density of an ordinary periodic Kato potential, unique up to a constant, at every positive temperature and in its ground state? Theorems 1 and 2 below prove that it is, for every thermodynamic limit of the density. Whether the limit itself is unique is open.

## Setting

All results use one setting. Theorem 3 needs only the lattice and the Kohn–Sham representation.

- **Crystal.** A Bravais lattice $\Lambda\subset\mathbb R^3$ and a neutral motif: finitely many point nuclei at sites distinct modulo $\Lambda$, with positive charges $Z_a$ whose sum is a positive integer $q$. The nuclei are clamped. The crystal has $q$ electrons per primitive cell.
- **Supercells.** For each $l\ge1$, the torus $\mathbb R^3/l\Lambda$ holds the $l^3$ translated copies of the motif and $q\,l^3$ electrons with spin, interacting through the periodic Coulomb kernel of the supercell, with the exact kinetic energy.
- **Limits.** A density limit is a finite measure $\nu$ on the primitive cell that is the limit, against every continuous periodic test function, of the electron densities of a sequence of supercell states folded onto the primitive cell. The sizes of the supercells tend to infinity. At inverse temperature $\beta>0$ the state is the canonical Gibbs state at each size, on the full antisymmetric space or on one sector of fixed spin counts; this choice is free at each size, and the results hold for every choice. In the ground state, at each size the state is any mixture of ground states of the supercell Hamiltonian on the full antisymmetric space (both spins, every spin count).
- **Nuclear potential.** A periodic Green function is an integrable function $G$ on the primitive cell with mean zero and $-\Delta G=4\pi(\delta_0-1/|Q|)$ in the weak sense, where $|Q|$ is the cell volume. It defines the periodic potential of the nuclei, $V_G(x)=\sum_aZ_aG(x-R_a)$, with $R_a$ the sites of the motif.
- **Kohn–Sham representation.** A periodic potential $v$ represents a density $n$ at inverse temperature $\beta$ and chemical potential $\mu$ when $n$ equals, almost everywhere, the Brillouin-zone average of the Fermi–Dirac densities, with both spins, of the Bloch Hamiltonians $-\tfrac12\Delta+v$ (atomic units) in every fiber. In the ground state, in almost every fiber, the occupation is $2$ below the Fermi level, $0$ above it and free in $[0,2]$ at it, and $n$ equals the resulting density almost everywhere, with total occupation $q$ per cell. The densities in the theorems are continuous, so this fixes them everywhere.
- **Green functions exist.** Every lattice has a periodic Green function, and every periodic Green function is in $L^2$.
- **Classes.** The Kato class $K_3$ of periodic potentials (measurable, Newton-weighted mass on small balls tending to zero uniformly in the center); $L^p$ of the primitive cell; weak $L^3$ per cell. On the cell, $L^3$ is contained in weak $L^3$, weak $L^3$ in $L^2$, and $L^2$ in the Kato class.

## Proved

The [paper](paper/ks-crystals.pdf) proves all results; its appendices have the full proofs. All results are checked in Lean with no unproved input (see [lean/AXIOMS.md](lean/AXIOMS.md)). [SCOPE.md](SCOPE.md) maps each assertion to its Lean statement.

**Theorem 1 (positive temperature).** For every crystal and every $\beta>0$, a density limit of the Gibbs states exists. Every such limit $\nu$ has a continuous density $n$ with a positive minimum, $q$ electrons per cell and $n\in W^{2,2}$. For every periodic Green function $G$, a periodic Kato potential $v$, in weak $L^3$, represents $n$ at $\beta$ and $\mu=0$, with $v+V_G\in L^3$. If a real Kato potential $w$ represents $n$ at $\beta$ and any chemical potential $\mu$, then $w=v+\mu$ almost everywhere. No potential in $L^3$ represents $n$ at any chemical potential.

**Corollary (each spin density).** Let $\beta>0$, and let $\nu_s$ be a limit, in the same sense, of the densities of the electrons of one chosen spin. If $\nu_s\ne0$, then everything that Theorem 1 says about a limit holds for $\nu_s$, with $\nu_s(Q)$ in place of $q$ and the occupations of one spin in place of both. So the electrons of each spin have their own periodic Kato potential, unique up to a constant. Every density limit is the sum of a limit for spin up and a limit for spin down.

**Theorem 2 (ground state).** For every crystal, a density limit of the ground-state ensembles exists. Every such limit $\nu$ has a continuous density $n$ with a positive minimum, $q$ electrons per cell and $n\in W^{2,2}$. For every periodic Green function $G$, a periodic Kato potential $v$, in weak $L^3$, represents $n$ in the ground state at total occupation $q$, with $v+V_G\in L^3$. Every ground-state representation of $n$, at any Fermi level and any total occupation, has total occupation $q$, and every Kato potential that represents $n$ equals $v$ almost everywhere up to an additive constant. No potential in $L^3$ represents $n$ at any Fermi level and any total occupation.

### Further results

**Theorem 3 (one-body inverse).** Let $\Lambda$ be a Bravais lattice, and let $n$ be continuous on the primitive cell, with a positive minimum and $\Delta n\in L^2$. The integral of $n$ need not be an integer.

- (a) For every $\beta>0$, some real $v\in L^2$ represents $n$ at $\beta$ and $\mu=0$, with $v-\Delta n/(4n)\in L^3$.
- (b) Some real $v\in L^2$ represents $n$ in the ground state at Fermi level $0$ and total occupation $\int n$, with $v-\Delta n/(4n)\in L^3$.
- (c) If a real Kato potential $w$ represents $n$ at $\beta$ and any chemical potential $\mu$, then $w=v+\mu$ almost everywhere for the $v$ of (a). If a real Kato potential $w$ represents $n$ in the ground state, at any Fermi level and any total occupation, then $w-v$ is almost everywhere constant for the $v$ of (b).

The existence assertion in (a) has a converse at positive temperature: for every $\beta>0$ and every chemical potential, the density of a real potential in $L^2$ is continuous, has a positive minimum, and has $\Delta n\in L^2$.

**Theorem 4 (two derivatives).** For every crystal, every density limit, at every $\beta>0$ and in the ground state, has a continuous density $n$ with $\Delta n\in L^2$ and $\Delta n+4V_Gn\in L^3$, for every periodic Green function $G$.

**Theorem 5 (no zeros at positive temperature).** For every crystal and every $\beta>0$ there is $m>0$ such that the density of every density limit is at least $m$ everywhere.

**Theorem 6 (no zeros in the ground state).** For every crystal and every point $c$ of the primitive cell there are $b>0$ and $L$ such that the folded density of every mixture of ground states on every supercell of size $l\ge L$ is continuous and at least $b$ at $c$.

**Contents of the potential.** Let a real Kato potential $v$ represent the density $n$ of a density limit, at some $\beta>0$ and any chemical potential or in the ground state at any Fermi level and any total occupation. Let $G$ be a periodic Green function.

- *Exchange and correlation.* The periodic Hartree potential $(G*n)(x)=\int G(x-y)\,n(y)\,dy$, over the primitive cell, is continuous and bounded, and $v+V_G-G*n\in L^3$.
- *Charges.* Let $N(t)$ be the volume of the set where $|v|>t$ in the primitive cell. Then $t^3N(t)\to\tfrac{4\pi}{3}\sum_aZ_a^3$ as $t\to\infty$.

Both follow from $v+V_G\in L^3$: $G*n$ is bounded and continuous because $G$ is integrable and $n$ is continuous, and Section 8 of the paper compares the level sets.

## Not claimed

- Uniqueness of the density limit: it is not known whether the limit is unique. Each statement holds for every limit.
- No statement about the limit $\beta\to\infty$, about moving nuclei or defects, or about spin densities in the ground state.
- No statement about the accuracy of any approximate exchange–correlation functional.

## Open problems

| Problem | Status |
| --- | --- |
| Uniqueness of the density limit, with the spins left free, at each temperature and in the ground state | open |
| In the ground state with fixed numbers of electrons of each spin, each spin density of positive mass has its own periodic Kato potential | open |
