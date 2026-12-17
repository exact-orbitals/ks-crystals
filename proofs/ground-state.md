# Ideal crystals in the ground state

We prove Theorem 2, stated in Section 1. The proof is self-contained apart from standard results of analysis, which are named where they are used, and apart from results of the companion proof of Theorem 1, [positive-temperature.md](positive-temperature.md), cited as [PT] with its numbering. Some [PT] results are used as stated there; others are stated in [PT] for Gibbs states and are used here for ground states, and for these the text names each step of the [PT] proof that changes and gives its replacement (§3.3). Selected Lean declarations are given for comparison after each result. Where the Lean proof takes a different route through a step, or proves a weaker or a stronger form of it, the text says so. Lean declarations are named relative to the namespaces ThermalCrystals, ThermalCrystals.Ground and ThermalCrystals.PhysicalBoundary, which are open throughout (a few names keep the prefix Ground. or PhysicalBoundary.). The module of a declaration is given in parentheses by its path below ThermalCrystals; the directory prefix Ground. is omitted where the file name alone is unique.

## Contents

1. Theorem and relation to prior work
2. Setting and notation
3. From contact to Theorem 2
4. Contact: the reduction to a bad sequence
5. The one-hole column
6. A zero gives a surviving coefficient
7. The two-hole column and its conormal tail
8. The first lift and the gain lemma
9. The receiver estimates
10. The trace at a second nucleus vanishes, and the contradiction

## 1. Theorem and relation to prior work

### 1.1 Theorem 2

Units are atomic (Hartree): the kinetic energy of one electron is $\tfrac12|\nabla\psi|^2$.

**Theorem 2 (ground state).** Fix a Bravais lattice $\Lambda\subset\mathbb R^3$ and a neutral motif: finitely many point nuclei at sites $R_a$ distinct modulo $\Lambda$, with charges $Z_a>0$ and $q=\sum_aZ_a$ a positive integer. For an integer $l\ge1$ let $H_l$ be the Hamiltonian of $ql^3$ electrons with spin on the supercell torus $\mathbb R^3/l\Lambda$ (Section 2.2). A *ground sequence* is a sequence of integer sizes $l_j\to\infty$ together with, for each $j$, a mixture of ground states of $H_{l_j}$ on the full antisymmetric space (both spins, every spin count) whose density operator commutes with the simultaneous translation of all electrons by every vector of $\Lambda$. A *ground limit* is a finite measure $\nu$ on the primitive cell $Q$ such that, along some ground sequence, the electron densities folded onto $Q$ and divided by $l_j^3$ converge to $\nu$ against every continuous function on $Q$.

1. A ground limit exists.
2. Let $\nu$ be any ground limit. Then $\nu=n\,dx$ for a continuous function $n$ on $Q$ with $\min_Qn>0$, $\int_Qn\,dx=q$ and $n\in W^{2,2}(Q)$.
3. There is a real periodic potential $v$ in the Kato class and in weak $L^3(Q)$ that represents $n$ in the ground state at total occupation $q$: $n$ is the Brillouin-zone average of the densities, with both spins, of an occupation of the Bloch Hamiltonians $-\tfrac12\Delta+v$ that is $2$ below a Fermi level, $0$ above it and free in $[0,2]$ at it (a ground occupation: a measurable choice of Bloch eigenbases with these occupations and finite kinetic energy, §3.1). Moreover $v+V\in L^3(Q)$, where $V$ is the periodic potential of the nuclei.
4. Every ground-state representation of $n$, by any real potential, at any Fermi level and any total occupation, has total occupation $q$. Every Kato potential that represents $n$ equals $v$ almost everywhere up to an additive constant.
5. No potential in $L^3(Q)$ represents $n$, at any Fermi level and any total occupation.

It is not known whether the ground limit is unique; Parts 2–5 hold for each limit.

The Lean statement of the theorem is `Ground.ground_state_representation` in the module `Ground.GroundState`. Its only hypotheses are the lattice and the finite neutral motif. It proves Part 1, and Parts 2–5 for every ground limit, with $V$ written through a periodic Green function; `Ground.contactOnly_coldRow_allGreen` gives Parts 2–5 for every periodic Green function. The key estimate of the proof is `Ground.ground_contact` in the same module: at every point of the cell, the ground densities of all large supercells have a common positive lower bound (Theorem 4.1 below).

Constants written $C,c$ may depend on $\Lambda$, the motif and on quantities fixed earlier in the same argument, and change from line to line. They never depend on the supercell size $l$, the ensemble, or a harmonic index. Symbols introduced inside a proof are local to that proof.

### 1.2 Relation to prior work

In one dimension much is known. Sutter, Penz, Ruggenthaler, van Leeuwen and Giesbertz ([J. Phys. A 57 (2024) 475202](https://doi.org/10.1088/1751-8121/ad8a2a), Theorem 1) proved that for $N$ spin-$\tfrac12$ fermions on the one-dimensional torus, with any interaction that is kinetically bounded in their sense (including none), every density in $H^1$ that is positive everywhere and has mass $N$ is the density of a ground-state ensemble for a potential of the form $f+\nabla g$ with $f,g\in L^2$. Their proof uses the embedding $H^1\subset L^\infty$. For spinless fermions on an interval, with potentials and interactions in a class of distributions, Carvalho Corso characterized the pure-state representable densities, proved the Hohenberg–Kohn theorem and built an exact Kohn–Sham scheme with a differentiable exchange–correlation functional ([Lett. Math. Phys. 116 (2026) 27](https://doi.org/10.1007/s11005-026-02051-1), Theorems 2.3, 2.4, 2.7, 2.9 and 2.15). For non-interacting particles on the one-dimensional torus and a class of distributional potentials, he proved that ground-state densities are positive, which together with the preceding result characterizes the non-interacting $v$-representable densities there, and proved the Hohenberg–Kohn theorem ([J. Phys. A 58 (2025) 125203](https://doi.org/10.1088/1751-8121/adc04c)). For spinless fermions in one dimension he proved that the interacting ground state is non-degenerate, with local boundary conditions, and with periodic boundary conditions when the number of particles is odd ([Ann. Henri Poincaré (2026)](https://doi.org/10.1007/s00023-026-01693-0)).

The general framework is due to Lieb ([Int. J. Quantum Chem. 24 (1983) 243–277](https://doi.org/10.1002/qua.560240302)). For finitely many electrons in $\mathbb R^3$ he showed that the universal functional is the Legendre transform of the ground energy, and that a density is ensemble $v$-representable exactly when this functional has a continuous tangent functional there (Theorem 3.10); this is an existence statement, and uniqueness of the potential is the separate Hohenberg–Kohn question discussed below. He showed that such densities are dense (Theorem 3.14), and posed the characterization of $v$-representable densities as an open question (Questions 5 and 6). Englisch and Englisch ([Physica A 121 (1983) 253–268](https://doi.org/10.1016/0378-4371%2883%2990254-6), Sections 2–3) extended the Hohenberg–Kohn theorem to ensembles and gave examples of positive densities of finite kinetic energy that are not ensemble $v$-representable. Here a positive lower bound together with second derivatives of the density gives the potential in a classical class.

For uniqueness, Lammert ([J. Math. Phys. 59 (2018)](https://doi.org/10.1063/1.5034215)) proved, for finitely many electrons in three dimensions and Kato-class potentials, that a ground-state density that is positive everywhere determines the potential up to a constant, with no further condition on the potential. Garrigue proved strong unique continuation and the Hohenberg–Kohn theorem for many-body Schrödinger operators with potentials in $L^p_{\rm loc}$, $p>\max(2d/3,2)$, including Pauli and magnetic operators, spin and positive temperature ([Math. Phys. Anal. Geom. (2018)](https://doi.org/10.1007/s11040-018-9287-z), [J. Stat. Phys. (2019)](https://doi.org/10.1007/s10955-019-02365-6), [Doc. Math. (2020)](https://doi.org/10.4171/dm/765)). Carvalho Corso (arXiv:2607.12852, Theorems 2.1 and 2.5 and Corollary 2.6) proved for non-interacting ground states on connected domains that the potential is unique modulo constants among Laplace form-bounded distributions exactly when the density is positive quasi-everywhere.

On lattices, Chayes, Chayes and Ruskai ([J. Stat. Phys. 38 (1985) 497–518](https://doi.org/10.1007/BF01010474), Theorem 2.1) proved that for quantum systems on $\mathbb Z^d$ with a bounded kinetic operator every strictly positive normalized density below the Pauli bound is the density of an ensemble of ground states for some one-body potential. Penz and van Leeuwen ([J. Chem. Phys. (2021)](https://doi.org/10.1063/5.0074249)) studied finite graphs, where interior densities are ensemble $v$-representable and the Hohenberg–Kohn theorem holds for almost all densities. Lammert ([J. Chem. Phys. 125 (2006) 074114](https://doi.org/10.1063/1.2336211)) proved that every strictly positive cell-averaged density is represented by a unique cell-wise constant potential. In the continuum, Garrigue ([Arch. Ration. Mech. Anal. 245 (2022) 949–1003](https://doi.org/10.1007/s00205-022-01804-1), Theorem 3.5 and Corollary 3.6) proved exact representation for potentials restricted to a finite partition of unity and approximate representability for the full problem, and ([Commun. Math. Phys. 386 (2021) 1803–1844](https://doi.org/10.1007/s00220-021-04140-9)) established the main properties of the map from potentials to ground states.

Thermodynamic limits of Coulomb systems were obtained for the energy and the thermodynamic functions of jellium by Lieb and Narnhofer ([J. Stat. Phys. 12 (1975) 291–310](https://doi.org/10.1007/BF01012066)), for the free energy per unit volume with stationary random nuclei by Blanc and Lewin ([J. Math. Phys. 53 (2012)](https://doi.org/10.1063/1.4729052)), and for reduced Hartree–Fock crystals, together with uniqueness of the periodic minimizing density, by Catto, Le Bris and Lions ([Ann. Inst. H. Poincaré C 18 (2001) 687–760](https://doi.org/10.1016/S0294-1449%2800%2900059-7), Theorems 2.1–2.3). Lauritsen, Lewin and Oldenburg (arXiv:2609.08984, Theorem 2.13) solved the time-dependent inverse problem on the torus in dimension at most three for analytic densities and potentials; in Remarks 2.17 and 2.25 they describe the static problem in higher dimensions as largely open and strict positivity of three-dimensional Coulomb ground-state densities as expected.

The present work treats the three-dimensional continuum with point nuclei and Coulomb interactions, through the thermodynamic limit of supercell ground states. Its main estimate is a lower bound on the ground-state density at every point of the cell, uniform in the volume (Sections 4–10); with it, the limit density has a positive lower bound and $W^{2,2}$ regularity, and a one-body inverse gives a Kato-class potential, unique almost everywhere up to an additive constant, that differs from $-V$ by a function in $L^3$, which excludes every $L^3$ potential.

### 1.3 Plan of the proof

Section 2 fixes the setting. Section 3 assumes the contact theorem, a uniform positive lower bound on the ground densities at every point of the cell, and proves every part of Theorem 2 from it: the ground limit, its $W^{2,2}$ regularity and positive floor, the potential by an inverse at a fixed density followed by cooling to the ground state, uniqueness by a gauge argument, and the exclusion of $L^3$ potentials. Many of its finite-cell estimates are those of [PT] with the Gibbs state replaced by a ground state.

Sections 4–10 prove the contact theorem by contradiction. Section 4 reduces it to the impossibility of a ground sequence whose density tends to zero at a fixed point $c$. Section 5 proves regularity estimates, uniform in the volume, for the column of the remaining electrons when one electron is at $c$ and a small hole around $c$ is removed. Section 6 uses a Gaussian frequency bound and a harmonic tangent to find an integer degree $m\ge1$ and a masked harmonic coefficient of degree $m$ that stays bounded away from zero, while all lower degrees vanish. Sections 7–9 prove regularity of the two-electron column with the second electron near a nucleus $R\neq c$: a weighted conormal tail (Section 7), a first lift by one derivative gained twice (Section 8), and the second-level estimates and trace equation consumed by the final step (Section 9). Section 10 shows that the trace of the surviving coefficient at every second nucleus tends to zero, by a degree-six axial computation whose sign is fixed by the charge of that nucleus. Signed transport and neutral reinsertion force a weighted sum of these nuclear traces over a large ball to stay bounded below, which is the contradiction.

## 2. Setting and notation

Units are atomic: the kinetic energy of one electron is $\tfrac12|\nabla\psi|^2$. Constants $C,c$ depend only on the lattice, the motif and the data fixed before the supercell size $l$ in the statement at hand; they never depend on $l$, on the ground ensemble, on the harmonic index, or on anything chosen after them, and they change from line to line.

### 2.1 Lattice, supercell and Coulomb kernels

$\Lambda\subset\mathbb R^3$ is a Bravais lattice, $Q=\mathbb R^3/\Lambda$ the primitive cell with Lebesgue measure and volume $|Q|$. The motif consists of nuclei at sites $R_a$, distinct modulo $\Lambda$, with charges $Z_a>0$ and $q=\sum_aZ_a\in\mathbb N$. A *nucleus* is a point $R_a+\lambda$, $\lambda\in\Lambda$, of $\mathbb R^3$. Fix $r_\Lambda>0$ such that distinct nuclei are separated by more than $2r_\Lambda$ and $2r_\Lambda$ is smaller than the injectivity radius of $Q$ (half the length of a shortest nonzero vector of $\Lambda$); then for every $l\ge1$ the distance to $l\Lambda$ equals the Euclidean norm on the ball $|x|<2r_\Lambda$. Functions on $Q$ are identified with $\Lambda$-periodic functions on $\mathbb R^3$.

For an integer $l\ge1$ the supercell is the torus $Q_l=\mathbb R^3/l\Lambda$. It holds $l^3$ translates of the motif and $N=ql^3$ electrons. A ball $B(x,r)\subset Q_l$ is the projection of a Euclidean ball; for fixed $r$ and $l$ large it projects injectively, and we always take $l$ that large.

$G_l$ is the periodic Green function of $Q_l$ with mean zero:
$$
-\Delta G_l=4\pi\big(\delta_0-|Q_l|^{-1}\big)\ \text{ on }Q_l,\qquad\int_{Q_l}G_l=0 .
$$
It is unique, since the two conditions fix every Fourier coefficient. Write $G=G_1$. Uniqueness gives the scaling $G_l(x)=l^{-1}G(x/l)$ and the folding identity $\sum_{\lambda\in\Lambda/l\Lambda}G_l(x-\lambda)=G(x)$. The function $G(x)-1/|x|$ is smooth on $|x|<2r_\Lambda$ and $G$ is smooth away from $\Lambda$ [PT, Lemma 5.7]. By scaling, with $|x|$ the distance from $x$ to $l\Lambda$,
$$
-\frac Cl\le G_l(x)\le\frac1{|x|}+\frac Cl,\qquad \big|D^j\big(G_l(x)-|x|^{-1}\big)\big|\le C_j\quad(|x|<2r_\Lambda,\ j\ge0). \tag{2.1}
$$
The *periodic nuclear potential* is $V(x)=\sum_aZ_aG(x-R_a)$. By the folding identity it is the potential created at $x$ by all nuclei of $Q_l$, for every $l$. Near each nucleus $V(x)=Z_a|x-R_a|^{-1}+O(1)$, $V$ is smooth away from the nuclei, $V\in L^2(Q)$, and $V$ is in weak $L^3$ but not in $L^3$ [PT, Lemma 5.7]. In particular $-C\le V(x)\le C+\sum_{|x-R|<r_\Lambda}Z_R|x-R|^{-1}$, the sum over nuclei.

Lean: `IsPeriodicGreen`, `PhysicalBoundary.nuclear`, `PhysicalBoundary.bare_nuclear_fold`.

### 2.2 The Hamiltonian and its ground ensembles

$\mathcal H_N$ is the space of antisymmetric functions in $L^2\big((Q_l\times\{\uparrow,\downarrow\})^N\big)$, with both spins and all spin counts. The supercell Hamiltonian is
$$
H_l=\sum_{i=1}^N\Big(-\tfrac12\Delta_i-V(x_i)\Big)+\sum_{i<j}G_l(x_i-x_j)=-\tfrac12\Delta+\mathcal W .
$$
This is the electrostatic energy of the neutral supercell with the periodic mean-zero kernel, without the nuclear–nuclear energy, which is a constant. The mean-zero kernel includes the uniform neutralizing background of each charge; since the supercell is neutral, the background contributions cancel. $H_l$ is self-adjoint on $\mathcal H_N\cap H^2$, bounded below, with compact resolvent and $\operatorname{Tr}e^{-H_l}<\infty$ [PT, Lemma 6.1]. Its ground energy $E_l=\inf\operatorname{spec}H_l$ is an eigenvalue of finite multiplicity; in Sections 5–10, where $l$ is fixed, it is written $E_0$.

A *ground ensemble* is a density operator $\Gamma=\sum_nw_n|\Psi_n\rangle\langle\Psi_n|$ with orthonormal $\Psi_n\in\mathcal H_N$, $H_l\Psi_n=E_l\Psi_n$, $w_n\ge0$, $\sum_nw_n=1$, that commutes with the simultaneous translation of all electrons by every $\lambda\in\Lambda$. A *ground sequence* is a sequence $l_j\to\infty$ with a ground ensemble $\Gamma_j$ on $Q_{l_j}$. We write $\langle A\rangle_\Gamma=\operatorname{Tr}\Gamma A$, and $\mathbb P_\Gamma$, $\mathbb E_\Gamma$ for the law $\sum_nw_n|\Psi_n(X)|^2\,dX$ of the configuration $X=((x_1,s_1),\dots,(x_N,s_N))$ and its expectation. For a set $B$, $N_B$ is the number of electrons (or, on spectator configurations, of spectators) in $B$.

Lean: `GroundCell` (PhysicalGround); `PhysicalBoundary.coulomb`.

### 2.3 Density and columns

The *folded density* of $\Gamma$ is the one-electron density on $Q_l$ folded onto $Q$ and divided by $l^3$; it is a function $\rho_l$ on $Q$ with $\int_Q\rho_l=q$. Because $\Gamma$ is invariant under primitive translations, the one-electron density on $Q_l$ is itself $\Lambda$-periodic and equals $\rho_l$.

*Tagged column.* $K_1$ is the space of functions $\xi(n,s,Y)$ of the ensemble index $n$, a tag spin $s$, and the space–spin coordinates $Y=(y_1,\dots,y_{N-1})$ of $N-1$ *spectators*, antisymmetric in $Y$ and square integrable (counting measure in $n,s$). The tagged column is
$$
F(x)(n,s,Y)=\sqrt{w_nN}\,\Psi_n\big((x,s),Y\big)\in K_1,\qquad x\in Q_l\ \text{(or its periodic lift)} .
$$
Inner products are antilinear in the first argument, $\langle u,v\rangle=\int\bar u\,v$. By antisymmetry, for a bounded tag cutoff $\chi$ and a bounded spectator function $f$ that is symmetric under permutations of the spectators (so that $fF(x)\in K_1$),
$$
\int\chi(x)\,\langle F(x),fF(x)\rangle\,dx=\mathbb E_\Gamma\Big[\sum_i\chi(x_i)\,f(X_{-i})\Big], \tag{2.2}
$$
with $X_{-i}$ the configuration of the other electrons. In particular $\|F(x)\|^2=\rho_l(x)$.

*Two-tag column.* $K$ is the corresponding space for $N-2$ spectators and two tag spins, and $F(x,y)=\sqrt{w_nN(N-1)}\,\Psi_n\big((x,s),(y,s'),Y\big)\in K$, with $Y$ the coordinates of the $N-2$ spectators. Its weighted masses are sums over ordered pairs of distinct electrons, as in (2.2).

*Frozen operators.* For a tag position $x$ that is not a nucleus, $H_x$ is $H_l$ with one electron frozen at $x$ and its kinetic energy removed: $H_x=-\tfrac12\Delta_Y+\mathcal W(x,Y)$, acting on $K_1$ componentwise; it contains the constant $-V(x)$, the interaction of the frozen electron with the nuclei. Thus $H_l=-\tfrac12\Delta_x+H_x$ in the tagged variables, for almost every $x$. Section 5 uses in addition the *spectator operator* $H^{\rm sp}_c$, defined at every point $c$: the operator $H_x$ at $x=c$ without the constant $-V(c)$, that is, the kinetic energy of the spectators, their mutual interaction, their interaction with the nuclei and their interaction with an electron frozen at $c$.

*Local variables.* A contact point $c$ is a point of $\mathbb R^3$ (a physical lift of a cell point), with charge $Z=Z_a$ if $c\in R_a+\Lambda$ and $Z=0$ if $c$ is not a nucleus. A second centre is a nucleus $R\ne c$ with charge $\zeta>0$. Near them, $x=$ first tag $-\,c$, $y=$ second tag $-\,R$, $r=|x|$, $s=|y|$, $T=(r^2+s^2)^{1/2}$.

Lean: `GroundCell.column` (TaggedColumn), `GroundCell.chartColumn` (SlotHarmonicBase).

### 2.4 Masks and weights

*Widths are physical.* Every mask width, hole radius and smear radius in this paper is a length in $\mathbb R^3$. The Lean declarations work in reduced coordinates of $Q_l$, in which a physical width $\delta$ appears as $\delta/l$, and their holes are coordinate boxes rather than balls; this changes widths by factors depending only on $\Lambda$.

*Hole profiles and masks.* Fix a smooth $\theta:[0,\infty)\to[0,1]$ equal to $1$ on $[0,1]$ and to $0$ on $[2,\infty)$. For a centre $p$ and $\sigma>0$ put $\theta_\sigma^p(y)=\theta(|y-p|/\sigma)$. The *one-hole mask* of width $\delta$ at $c$ and the *two-hole mask* of width $\sigma$ at $c,R$ are the symmetric spectator functions
$$
b_\delta(Y)=\prod_i\cos\big(\tfrac\pi2\theta^c_\delta(y_i)\big),\qquad J_\sigma(Y)=\prod_i\cos\big(\tfrac\pi2(\theta^c_\sigma+\theta^R_\sigma)(y_i)\big),
$$
where $\sigma$ is so small that the $2\sigma$-neighbourhoods of $c$ and $R$ are disjoint. They take values in $[0,1]$, vanish if some spectator lies within $\delta$ (resp. $\sigma$) of a centre, equal $1$ if all spectators lie outside the $2\delta$- (resp. $2\sigma$-) neighbourhoods, and satisfy $\sum_i|\nabla_{y_i}J_\sigma|^2\le C\sigma^{-2}J_{\sigma/2}^2$ uniformly in $N$, and likewise for $b_\delta$ (Section 7.1, (J1)–(J3)). *Sharp masks* are indicators such as $\mathbf 1\{\text{no spectator in }B(c,2\delta)\}$. Masks act on $K_1$ and $K$ by multiplication.

*Count majorant.* For $u\in Q_l$ let $u_1,u_2,u_3$ be its coordinates in a basis of $l\Lambda$ and $s_l(u)=\prod_{i=1}^3\big(1+l^2\sin^2(\pi u_i)\big)^{-1}$. The count majorant at the centres $c,R$ is
$$
\mathfrak S(Y)=1+\sum_i\big(s_l(y_i-c)+s_l(y_i-R)\big),
$$
and at one centre $c$ it is $\mathfrak S=1+\sum_is_l(y_i-c)$ (the Lean declaration takes $R=c$, which changes $\mathfrak S$ by a factor at most $2$). Then $0<s_l\le1$, $|\nabla s_l|\le Cs_l$, $s_l(u)\ge C^{-1}(1+|u|^2)^{-3}$ with $|u|$ the distance to $l\Lambda$, and, with $\bar Q_0$ a closed primitive cell of $\Lambda$, $\sum_{\gamma\in\Lambda/l\Lambda}a_\gamma\le C$ for $a_\gamma=\sup_{\gamma+\bar Q_0}s_l$; the sum runs over the representatives of $\Lambda/l\Lambda$ in one supercell, and the patches $\gamma+\bar Q_0$ cover $Q_l$, so $\mathfrak S\le1+\sum_\gamma a_\gamma N_{c+\gamma+\bar Q_0}$ at one centre. Consequently $|\nabla_Y\mathfrak S|^2\le C\mathfrak S$, $N_{B(c,r)}\le C_r\mathfrak S$ for every fixed $r$, and $\mathbb E_\Gamma\mathfrak S^p\le C_p$ by Proposition 3.5(6) and Jensen's inequality over the summable weights $a_\gamma$.

Lean: `twoHoleCountMajorant` (TwoHoleCountMajorant).

*Smear and field amplitude.* Each application of the one-centre estimates of Section 5, at one mask width $\delta$ and one degree $k$, uses one smear: a fixed smooth radial probability density $\eta$ supported in $B(0,r_\eta)$. It is chosen after the finite list of masks of that application (§5.2), whose smallest width is $\delta_*$, with $16r_\eta\le\min(\delta_*,4\rho_c)$ ($\rho_c$ the chart radius of Section 5), and before $l$. The masked traces of Section 5 are defined without reference to a smear, so applications at different widths and degrees may use different smears, and only their constants depend on the choice. In Section 10 the smear of the application at the width and degree of the retained coefficient satisfies in addition $r_\eta\le r_0/2$, with the cutoff radius $r_0$ of §10.1. The two-centre estimates (Sections 7–9) use a smear $\eta_\rho$ of width $\rho$ fixed with the two-centre radii (§7.3); everything said below about $\eta$ holds for $\eta_\rho$ with $r_\eta$ replaced by $\rho$. Patches on which smeared field energies are taken have radius at least $4r_\eta$. The smeared potential of a configuration of charges $q_a$ at points $p_a$ (electrons $-1$, nuclei $Z_R$) is $\Phi=\sum_aq_a(G_l*\eta)(\cdot-p_a)$. By Newton's theorem $G_l*\eta=G_l+c_\eta$ outside $B(0,r_\eta)$, with $|c_\eta|\le C$. The smeared potential of the nuclei alone is $\Lambda$-periodic, independent of $l$, and smooth, so its field is bounded. The *field amplitude* on observation patches $O_1,O_2$ (balls of fixed radius about the centres) is
$$
\mathfrak M=\Big(1+\int_{O_1}|\nabla\Phi|^2+\int_{O_2}|\nabla\Phi|^2\Big)^{1/2},
$$
with $\Phi$ the smeared potential of the spectators, the tags at the centres and all nuclei; at one centre there is one patch. Omitting or moving a bounded number of point charges changes $\mathfrak M$ by a bounded factor, because the field of one smeared charge is bounded. The weight rule $|\nabla_Y\mathfrak M|^2\le C\mathfrak S$ is Lemma 5.7 (one centre) and Lemma 7.3 (two centres). Section 5 uses the one-centre amplitude with the patch $B(c,r_{\rm obs})$ and with $\Phi$ omitting the two charges at $c$ (the nucleus and the tag); this changes $\mathfrak M$ by a bounded factor, and Lemma 5.7 proves the weight rule for this form.

Lean: `twoHoleFieldAmplitude` (TwoHoleAmplitudeGradient), `oneHolePatchWeight` (OneHoleFieldMomentStatements).

### 2.5 Harmonics, lifts and function spaces

$Y_{d,a}$, $a=1,\dots,2d+1$, are real orthonormal spherical harmonics of degree $d$ on $S^2$; $P_d$ is the projection onto $x$-angular degree $d$, and $E_k=1-\sum_{d<k}P_d$. The lift dimension is $n_d=2d+3$, $X\in\mathbb R^{n_d}$, and $\kappa_d=Z/(d+1)$. For a $K_1$-valued function the degree-$d$ coefficient at radius $t$ is $f_{d,a}(t)=\int_{S^2}Y_{d,a}(\omega)F(c+t\omega)\,d\sigma(\omega)$; the masked free coefficients $b_\sigma v_{d,a}$, among them the masked trace $z=b_\delta v_{d,a}$, are defined in Section 5.

For an open set $U\subset\mathbb R^n_X\times\mathbb R^3_y$ and a Hilbert space $H$, $H_X^aH_y^b(U;H)$ is the space of $u\in L^2(U;H)$ with $\partial_X^\alpha\partial_y^\beta u\in L^2(U;H)$ for $|\alpha|\le a$, $|\beta|\le b$, normed by the sum of these $L^2$ norms. The Sobolev embeddings hold for Hilbert-valued functions with the same constants [PT, §13].

### 2.6 Bloch fibres and potential classes

$\Lambda^*=\{K\in\mathbb R^3:K\cdot\lambda\in2\pi\mathbb Z\text{ for all }\lambda\in\Lambda\}$ is the dual lattice (so $(l\Lambda)^*=l^{-1}\Lambda^*$), $\mathcal B$ the Brillouin zone (the Voronoi cell of $0$ in $\Lambda^*$), and $⨍_{\mathcal B}dk$ the normalized integral over it. For $k\in\mathcal B$, $D_k=\nabla+ik$ on periodic functions and $h_v(k)=-\tfrac12D_k^2+v$ on $L^2(Q)$. A measurable $w$ on $Q$ is *Kato* if its periodic lift satisfies $\kappa_w(r)=\sup_x\int_{|y-x|<r}|w(y)||x-y|^{-1}dy\to0$ as $r\downarrow0$; it is in *weak $L^3$*, $w\in L^3_w(Q)$, if $\sup_tt^3|\{|w|>t\}|<\infty$. Section 3 normalizes eigenfunctions in $L^2(Q,dx)$; [PT] normalizes them in $L^2(Q,dx/|Q|)$ and puts $|Q|^{-1}$ in front of the density, which gives the same densities.

### 2.7 Standing facts

The later sections use the following facts. Each is proved in the place named. In Sections 5–10, where $l$ is fixed, $E_l$ is written $E_0$ (Section 2.2).

- **(S1) Self-adjointness.** For fixed $l$, $H_l$ is self-adjoint on $\mathcal H_N\cap H^2$ with compact resolvent, and every Coulomb term is $\Delta$-bounded with relative bound zero [PT, Lemma 6.1 and its proof]. The same proof applies to the frozen operators $H_x$ ($x$ not a nucleus), the spectator operator $H^{\rm sp}_c$ (Section 2.3) and $A(x,y)$ (Section 7), which are $(N-1)$- or $(N-2)$-electron Hamiltonians with fixed external charges.
- **(S2) Tagged equation.** Since $H_l\Psi_n=E_l\Psi_n$, for every real $\varphi\in C_c^\infty$ of a ball that embeds in $Q_l$ and every smooth antisymmetric spectator function $\Theta$,
$$
\int\big\langle-\tfrac12\Delta\varphi(x)\,\Theta+\varphi(x)\,(H_x-E_l)\Theta,\ F(x)\big\rangle\,dx=0 . \tag{2.3}
$$
  Indeed, pair $(H_l-E_l)\Psi_n=0$ with the antisymmetrization of $\varphi(x_1)\Theta(n,s;x_2,\dots,x_N)$, the first electron carrying spin $s$. By antisymmetry each of the $N$ placements of the tag gives the same term; multiplying by $\sqrt{w_nN}$ and summing over $n,s$ gives (2.3). Equations (5.2) and (6.1) are local forms of (2.3).
- **(S3) Local counts.** For every fixed radius $r$: $\mathbb E_\Gamma e^{\lambda N_{B(y,r)}}\le C_{r,\lambda}$ for every $\lambda>0$ and $\mathbb E_\Gamma e^{c_rN_{B(y,r)}^{5/4}}\le C_r$, uniformly in $y$, $l$ and the ground ensemble (Proposition 3.5(1) and (6)).
- **(S4) Nuclear form bound.** Let $p\in\mathbb R^3$ have charge $Z_p$ ($Z_p=Z_a$ if $p\in R_a+\Lambda$, $Z_p=0$ if $p$ is not a nucleus), and let $\varrho'>0$ be such that $B(p,\varrho')$ contains no nucleus other than $p$. There are $D$ and $L_0$, depending only on $\Lambda$, the motif and $\varrho'$, such that for $l\ge L_0$, every tag position $x$ with $0<|x-p|<\varrho'/24$ and every $v$ in the form domain of the spectator kinetic energy,
$$
\langle v,(H_x-E_l)v\rangle+\frac{Z_p}{|x-p|}\|v\|^2+\frac D{\varrho'^2}\big\langle v,(1+N_{B(p,2\varrho')})^2v\big\rangle\ge0 .
$$
  This is Proposition 6.4, applied with $c$ replaced by $p$ and $\varrho$ by $\varrho'$. Its proof (Lemmas 6.2–6.3) uses only this section and the hypothesis that $B(p,\varrho')$ contains no nucleus other than $p$. The bound holds for all form vectors, with or without a hole.
- **(S5) Smeared nuclear field.** The smeared potential of the nuclei is $\Lambda$-periodic, independent of $l$ and smooth; its field is bounded (Section 2.4).
- **(S6) Coulomb structure.** The electrons interact through $\sum_{i<j}G_l(x_i-x_j)-\sum_iV(x_i)$, with the kernel bounds (2.1) and the bounds on $V$ of Section 2.1.

## 3. From contact to Theorem 2

### Results of this section

This section proves every part of Theorem 2 except the contact theorem [CONTACT], which it assumes. The exported result is Theorem 3.1. Its proof uses:

- from later sections: [CONTACT] (uniform positive floor of the ground densities at every cell point);
- from the positive-temperature proof [PT]: the one-body Lemmas 5.1 (fibres of an $L^2$ potential), 5.2 ($L^2$ potentials are Kato), 5.4 (orbital identity) and 5.7 (the nuclear potential), Corollary 5.6, Lemma 6.1 (the supercell Hamiltonian), the proof of Lemma 11.2 (norm-resolvent convergence of fibres), Theorem 11.1 (the inverse at fixed temperature), and the proofs of the many-body estimates Lemma 6.2, Proposition 8.1, Theorem 9.1, Corollary 9.2, Lemmas 10.1–10.3 and Proposition 10.4, which [PT] states for Gibbs states.

The material special to the ground state is written in full: the two ground inequalities that replace the Gibbs variational principle and canonical spectral Jensen (§3.2), the ground versions of the finite-cell estimates, with every step where the positive-temperature proofs use the Gibbs state replaced (§3.3), the inverse by cooling at a fixed density and the passage to an exact ground occupation (§3.5), the torus form bound for Kato potentials (§3.6), gauge uniqueness (§3.7), and forced filling and strong exclusion (§3.8).

**Notation.** $\Lambda^*$, the Brillouin zone $\mathcal B$, the normalized integral $⨍_{\mathcal B}dk$, $D_k$, $h_v(k)$, the Kato class with its modulus $\kappa_w$, and weak $L^3$ are as in §2.6. In this section the Fourier modes are $e_K(x)=|Q|^{-1/2}e^{iK\cdot x}$, $K\in\Lambda^*$, so that $D_ke_K=i(K+k)e_K$; all functions on $Q$ are $\Lambda$-periodic, and $L^p$ norms are taken over $Q$ with Lebesgue measure. A Kato function is integrable on $Q$, since $\int_{B(x,r)}|w|\le r\,\kappa_w(r)$.

### 3.1 Ground ensembles, ground occupations and the statement

**Ground ensembles.** $H_l$, its ground energy $E_l$, ground ensembles, ground sequences and the folded density $\rho_l$ are defined in §2.2–2.3; by [PT, Lemma 6.1], $H_l$ is self-adjoint on $H^2$, bounded below, and $e^{-H_l}$ is trace class, so $E_l$ is an eigenvalue of finite multiplicity. A finite measure $\nu$ on $Q$ is a **ground limit** if, along some ground sequence, $\int_Qf\rho_{l_j}\to\int_Qf\,d\nu$ for every $f\in C(Q)$.

The contact theorem is the following statement.

> **[CONTACT].** For every $c\in Q$ there are $b_c>0$ and $L_c$ such that every ground ensemble on $Q_l$ with $l\ge L_c$ has $\rho_l(c)\ge b_c$.

Here $\rho_l$ is continuous (Lemma 3.4), so its value at $c$ is defined.

**Ground occupations.** Let $w$ be a real measurable function on $Q$. A *weak eigenpair* of $h_w(k)$ is $(\varphi,\varepsilon)$ with $0\ne\varphi\in H^1(Q)$, $\int|w||\varphi|^2<\infty$, and
$$
\tfrac12\langle D_k\varphi,D_k\psi\rangle+\int w\,\bar\varphi\psi=\varepsilon\langle\varphi,\psi\rangle
\quad\text{for all }\psi\in H^1(Q)\text{ with }\int|w||\psi|^2<\infty .
$$
A **ground occupation of $w$ at Fermi level $\mu$ and filling $q'>0$** assigns to almost every $k\in\mathcal B$, measurably in $k$, an orthonormal basis $(\varphi_j(k))_j$ of $L^2(Q)$ of weak eigenvectors of $h_w(k)$ with eigenvalues $\varepsilon_j(k)$, and spin-summed occupations $\gamma_j(k)\in[0,2]$ such that
$$
\gamma_j(k)=2\ \text{ if }\varepsilon_j(k)<\mu,\qquad \gamma_j(k)=0\ \text{ if }\varepsilon_j(k)>\mu,
$$
with finite kinetic energy $⨍_{\mathcal B}\sum_j\gamma_j\,\tfrac12\|D_k\varphi_j\|^2\,dk<\infty$ and filling $⨍_{\mathcal B}\sum_j\gamma_j(k)\,dk=q'$. Occupations at $\varepsilon_j(k)=\mu$ are free. We write $\gamma(k)=\sum_j\gamma_j(k)|\varphi_j(k)\rangle\langle\varphi_j(k)|$, a positive trace-class operator with $\gamma(k)\le2$, and call
$$
n_\gamma(x)=⨍_{\mathcal B}\sum_j\gamma_j(k)\,|\varphi_j(k,x)|^2\,dk
$$
its density; $\int_Qn_\gamma=q'$. When $w$ is Kato, the fibres $h_w(k)$ are self-adjoint with form domain $H^1$, bounded below uniformly in $k$ and with compact resolvent, and their forms depend continuously on $k$ relative to the form norm (Lemma 3.16), so that $(h_w(k)+s)^{-1}$ is norm-continuous in $k$ for large $s$. For such $w$ a ground occupation is the same as a weakly measurable field of operators $0\le\gamma(k)\le2$ with finite kinetic energy $⨍\operatorname{Tr}[-\tfrac12D_k^2\gamma(k)]\,dk<\infty$ and filling $⨍\operatorname{Tr}\gamma(k)\,dk=q'$, such that $\gamma(k)=2$ on the spectral subspace of $h_w(k)$ below $\mu$ and $\gamma(k)=0$ on the spectral subspace above $\mu$: diagonalize $\gamma(k)$ inside the eigenspace at $\mu$, measurably by Remark 3.15, whose proof uses only these properties of the fibres.

**Weak $L^3$.** $w\in L^3_w(Q)$ if $\sup_{t>0}t^3|\{x\in Q:|w(x)|>t\}|<\infty$.

**Theorem 3.1** (Theorem 2 from contact). Fix the lattice $\Lambda$ and the neutral motif, and assume [CONTACT]. Then:

1. A ground limit exists.
2. For every ground limit $\nu$ there are a continuous $n\in W^{2,2}(Q)$, a real $v\in L^2(Q)$ and a ground occupation $\gamma$ of $v$ at Fermi level $0$ and filling $q$ such that:
   - (a) $\nu=n\,dx$, $\int_Qn=q$ and $\min_Qn>0$;
   - (b) $n_\gamma=n$ almost everywhere;
   - (c) $v$ is Kato, $v\in L^3_w(Q)$ and $v+V\in L^3(Q)$;
   - (d) if a real measurable $w$ has a ground occupation, at any Fermi level $\mu'$ and filling $q'$, with density $n$, then $q'=q$; if moreover $w$ is Kato, then $w-v$ is almost everywhere constant;
   - (e) no $w\in L^3(Q)$ has a ground occupation, at any Fermi level and filling, with density $n$.

*Order of quantifiers.* The lattice and the motif are fixed first; all constants below depend only on them unless stated. The contact constants $b_c,L_c$ are fixed before the supercell size and the ensemble. In part 2 the limit $\nu$ is fixed first; $n$ is determined by $\nu$, and $v,\gamma$ are constructed from $n$. Nothing here relates the densities or potentials of different ground limits. The periodic Green function $G$, hence $V$, is unique: the identity $-\Delta G=4\pi(\delta_0-|Q|^{-1})$ with $\int_QG=0$ fixes all Fourier coefficients of $G$.

Lean: `contactOnly_coldRow`, `contactOnly_coldRow_allGreen` (Ground.ColdRowContactOnly); the conclusion of part 2 is `ColdCrystalBoundary` (Ground.ColdCrystalBoundary), and a ground occupation is `GroundOccupation` (Ground.Occupation).

### 3.2 Two ground inequalities

At positive temperature the finite-cell estimates use the Gibbs state in two analytic ways: the Gibbs variational principle (to compare a localized state with a trial state) and canonical spectral Jensen (to bound a number-preserving transfer). For ground ensembles both are replaced by elementary consequences of minimality. Throughout this subsection $H=H_l$, $E=E_l$, $q_H$ is the quadratic form of $H$, and $\Psi$ is a ground vector, $H\Psi=E\Psi$. Since $H$ is defined on the unrestricted $N$-electron space (both spins, all spin counts), $q_H[u]\ge E\|u\|^2$ for every $N$-electron state $u$ in its form domain.

**Lemma 3.2** (ground localization). Let $\chi$ be a real, bounded, Lipschitz function of the electron configuration, symmetric under permutations. Then
$$
q_H[\chi\Psi]=E\|\chi\Psi\|^2+\tfrac12\int\sum_{i=1}^N|\nabla_i\chi|^2|\Psi|^2. \tag{3.1}
$$
Let $(u_a)_{a\in\mathcal A}$ be a measurable collection of $N$-electron states in the form domain of $H$, indexed by a measure space $(\mathcal A,\sigma)$, with
$$
\int\|u_a\|^2\,d\sigma(a)=\|\chi\Psi\|^2,\qquad \int q_H[u_a]\,d\sigma(a)+\mathcal G\le q_H[\chi\Psi]. \tag{3.2}
$$
Then $\mathcal G\le\frac12\int\sum_i|\nabla_i\chi|^2|\Psi|^2$. Consequently, if every vector $\Psi_n$ of a ground ensemble $\Gamma$ with $w_n>0$ admits such a collection with gain $\mathcal G_n=a\|\chi\Psi_n\|^2-b$, then, writing $\omega=\operatorname{Tr}\Gamma(\cdot)$,
$$
a\,\omega(\chi^2)-b\le\tfrac12\,\omega\Big(\sum_i|\nabla_i\chi|^2\Big). \tag{3.3}
$$

*Proof.* $\chi\Psi$ is antisymmetric because $\chi$ is symmetric, and it lies in the form domain because $\chi$ is bounded and Lipschitz. The localization (IMS) identity for $H=-\frac12\sum_i\Delta_i+W$ reads $q_H[\chi\Psi]=\operatorname{Re}q_H(\Psi,\chi^2\Psi)+\frac12\int\sum_i|\nabla_i\chi|^2|\Psi|^2$; it follows by expanding $\nabla_i(\chi\Psi)$, and the multiplication part $W$ cancels. Since $\Psi$ is an eigenvector, $q_H(\Psi,\chi^2\Psi)=E\|\chi\Psi\|^2$, which is (3.1). Each $u_a$ satisfies $q_H[u_a]\ge E\|u_a\|^2$; integrating and using the mass identity in (3.2) gives $\int q_H[u_a]\,d\sigma\ge E\|\chi\Psi\|^2$. Then (3.2) and (3.1) give the bound on $\mathcal G$. Multiply by $w_n$ and sum to get (3.3). $\square$

Summing (3.1) over the vectors of $\Gamma$ with weights $w_n$, dividing by $p=\omega(\chi^2)$ when $p>0$, and using $\operatorname{Tr}H\sigma\ge E$ gives the normalized form used in comparison arguments: for any normalized trial $\sigma$ in the $N$-electron space, $\operatorname{Tr}H(\chi\Gamma\chi)/p-\operatorname{Tr}H\sigma\le(2p)^{-1}\omega(\sum_i|\nabla_i\chi|^2)$. The form (3.2) is the one needed: the replacement may be a measured collection of states, one for each outcome of a measurement on the cut-off state, and minimality is used on each outcome separately. Unlike the Gibbs comparison, it has no entropy term.

Lean: `count_replacement_transfer`, `LevelCountReplacement` (Ground.ColdCountCalibratedComparison).

**Lemma 3.3** (ground transfer). Let $A$ be a bounded operator on the $N$-electron space with $A\Psi$ in the form domain of $H$, let $\lambda>0$ and let $\rho$ be a vector such that, for every eigenvector $\Phi_j$ of $H$ with eigenvalue $E_j$,
$$
(E_j-E+\lambda)\,\langle\Phi_j,A\Psi\rangle=\langle\Phi_j,\rho\rangle . \tag{3.4}
$$
Then $\lambda^2\|A\Psi\|^2\le\|\rho\|^2$. For a ground ensemble, $\lambda^2\,\omega(A^*A)\le\sum_nw_n\|\rho_n\|^2$.

Identity (3.4) is the commutator equation $[H,A]\Psi=-\lambda A\Psi+\rho$ tested against the eigenvectors of $H$; this is the form in which the transfer identities are proved.

*Proof.* Since $E_j\ge E$, $|E_j-E+\lambda|\ge\lambda$, so $\lambda^2|\langle\Phi_j,A\Psi\rangle|^2\le|\langle\Phi_j,\rho\rangle|^2$. The eigenvectors of $H$ form an orthonormal basis ($H$ has compact resolvent); sum over $j$ by Parseval. Multiply by $w_n$ and sum. $\square$

At positive temperature the corresponding bound sums $|\langle\Phi_j,A\Phi_i\rangle|^2$ against Gibbs weights over pairs of levels, and the pairs with $E_j-E_i+\lambda$ small produce a heat error. For ground vectors every weighted level is a bottom level, so this error is absent.

Lean: `GroundCell.transfer_partial_coefficients` (Ground.GroundShellTransfer).

### 3.3 Uniform finite-cell estimates for ground ensembles

**Lemma 3.4.** For every $l\ge1$ a ground ensemble on $Q_l$ exists. The vectors of every ground ensemble lie in a finite-dimensional space of $H^2$ functions, and its folded density $\rho_l$ is continuous.

*Proof.* The ground eigenspace $\mathcal E$ is finite-dimensional (§3.1). Primitive translations commute with $H_l$, so they map $\mathcal E$ to itself, and the normalized projection onto $\mathcal E$ is a ground ensemble. Any ground ensemble is supported in $\mathcal E\subset H^2$ [PT, Lemma 6.1]. For an orthonormal basis $\Psi_1,\dots,\Psi_d$ of $\mathcal E$, the tagged column $x\mapsto F(x)$ (§2) of the ensemble is a finite combination of the columns of the $\Psi_i$, so $F\in H^2(Q_l;K_1)$. The Hilbert-valued Sobolev embedding $H^2\subset C^{0,1/2}$ in three dimensions makes $F$ continuous, hence $\rho_l=\|F\|^2$ (folded) is continuous. $\square$

Lean: `GroundCell.nonempty` (Ground.GroundNonvacuity), `GroundCell.exists_isDensity` (Ground.GroundFoldedDensity).

**Proposition 3.5** (uniform estimates for ground ensembles). There are $r,c,C,U>0$ and $L_0$, and for the parameters named in items 4–6 constants depending also on them, such that for every ground ensemble $\Gamma$ on $Q_l$, with $\omega=\langle\cdot\rangle_\Gamma$:

1. (count tail, every $l\ge1$) for every $x$, with $N_x$ the number of electrons in $B(x,r)$, $\Pr(N_x\ge t)\le Ce^{-ct^{5/4}}$ for $t\ge0$, and $\mathbb E\exp(\tfrac c2N_x^{5/4})\le C$;
2. (regularity, $l\ge L_0$) $\|\rho_l\|_{L^2(Q)}+\|\Delta\rho_l\|_{L^2(Q)}+\|\nabla\rho_l\|_{L^6(Q)}\le C$ and $\rho_l\le U$;
3. (signed Ward estimate, $l\ge L_0$) $\Delta\rho_l+4V\rho_l=R_l$ in the sense of distributions, with $\|R_l\|_{L^3(Q)}\le C$;
4. (local energy, every $l\ge1$) for every set $O$ of diameter at most $d$, $\omega\big(\sum_i\mathbf 1_O(x_i)\tfrac12|\nabla_i|^2\big)+\omega\big(\tfrac1{8\pi}\int_O|E_\varepsilon|^2\big)\le C_d$, where $E_\varepsilon$ is the smeared electric field of [PT, §6] for the smear $\sigma_\varepsilon$ fixed there, and $C_d$ depends also on $\varepsilon$; in particular the tag kinetic energy per primitive cell satisfies $\int_Q\|\nabla F\|^2\le C$;
5. (weighted tagged Hessian, $l\ge L_0(m,a,R)$) for every integer $m\ge1$ and radii $a,R>0$, with $\theta_{y,a}$ and the window $W(y,R)$ as in [PT, §9], for every centre $y$,
$$
\sum_nw_n\int\sum_i\theta_{y,a}(x_i)\big(1+N_{W(y,R)}\big)^m\big(|\Psi_n|^2+|\nabla_i\Psi_n|^2+|D_i^2\Psi_n|^2\big)\,dX\le H_{m,a,R},
$$
   and $\int_Q\|D^2F\|^2\le C$;
6. (local counts, every $l\ge1$) for every radius $R$ there are $c_R,C_R>0$, and for every $\lambda>0$ a constant $C_{R,\lambda}$, such that the number $N$ of electrons in any ball of radius $R$ satisfies $\mathbb E\,e^{c_RN^{5/4}}\le C_R$ and $\mathbb E\,e^{\lambda N}\le C_{R,\lambda}$.

*Order of quantifiers.* The lattice and the motif are fixed first, then the parameters $d,m,a,R,\lambda$ where they occur, then the constants; the supercell size and the ensemble come last.

*Proof.* Items 1–5 are the positive-temperature estimates [PT, Proposition 8.1], [PT, Lemma 10.1], [PT, Proposition 10.4], [PT, Lemma 6.2] and [PT, Theorem 9.1 and Corollary 9.2]. [PT] states them for Gibbs states, and its proofs use the Gibbs state at the places listed below. Each is replaced by one of three properties of a ground ensemble: it is a finite mixture of $H^2$ eigenvectors with one eigenvalue (Lemma 3.4); it is invariant under primitive translations (§2.2); and it satisfies the two ground inequalities of §3.2. Every other step of those proofs concerns only the operator $H_l$ and functions of the configuration, and applies verbatim. We take the items in the order of their proofs.

*Item 4.* The proof of [PT, Lemma 6.2] combines three bounds: the upper bound $\mathcal F(\Gamma_l)\le Cl^3$ from a plane-wave Slater determinant $\sigma_0$, the operator inequality $H_l\ge\frac78T+\frac1{8\pi}\int|E_\varepsilon|^2-Cl^3$, and an entropy bound. The first is replaced by $E_l\le\operatorname{Tr}H_l\sigma_0\le Cl^3$, with the same trial (it lies in $\mathcal H_N$). The second is a statement about $H_l$. Taking its expectation in $\Gamma$ gives $\omega(\frac78T+\frac1{8\pi}\int_{Q_l}|E_\varepsilon|^2)\le E_l+Cl^3\le Cl^3$; no entropy bound is needed. Invariance under primitive translations turns this extensive bound into a bound on every set of bounded diameter, as in [PT, §6, Symmetry]: such a set is covered by $C_d$ translates of a fundamental domain $P$ of $\Lambda$, and the $l^3$ translates of $P$ by $\Lambda/l\Lambda$ carry equal expectations whose sum is at most $Cl^3$. By (2.2), $\int_{Q_l}\|\nabla F\|^2=2\,\omega(T)$, and $\|\nabla F\|$ is $\Lambda$-periodic, so $\int_Q\|\nabla F\|^2=2l^{-3}\omega(T)\le C$.

*Item 1.* The proof of [PT, Proposition 8.1] uses the Gibbs state in the selection lemma [PT, (8.1)] and in the entropy lemma [PT, (8.3)]. Let $f$ be the count cutoff of [PT, §8, (8.2)], $p=\omega(f^2)>0$, $\gamma=f\Gamma f/p$, and let $\sigma$ be the trial state built from $\gamma$ in [PT, §8, *Replacing the inside electrons*]; the cutoff is built from the law of the configuration alone, and the construction of $\sigma$ works on the whole space $\mathcal H_N$. By (3.1), applied to each vector of $\Gamma$, $\operatorname{Tr}H_l(f\Gamma f)=E_lp+\frac12\omega(|\nabla f|^2)$, and $\operatorname{Tr}H_l\sigma\ge E_l$. Hence
$$
p\big(\operatorname{Tr}H_l\gamma-\operatorname{Tr}H_l\sigma\big)\le\tfrac12\,\omega(|\nabla f|^2),
$$
which is [PT, (8.1)] without the term $\beta^{-1}p\log(1/p)$. The proof of [PT, (8.4)] bounds the change of energy and the change of entropy separately. Its energy estimates (the kinetic change, the Coulomb saving, the self-energies and the Hardy loss at the nuclei) give, with $T_{\rm in}\ge0$ the inside kinetic energy of $\gamma$,
$$
p\big(\operatorname{Tr}H_l\gamma-\operatorname{Tr}H_l\sigma\big)\ge\frac{K^2}{256r}(p-\delta)-p\Big(C_A\frac{K^2}{r^2}+C_{A,r}K^{3/2}\Big)+\tfrac12pT_{\rm in},
$$
and only then is [PT, (8.3)] used to cancel $\frac12pT_{\rm in}$; here we drop that term. Combining the two displays with [PT, (8.2)] as in the proof of [PT, Proposition 8.1] gives $gK^2p\le CK^2\delta+CK^{-1}\Pr(U)$ for $K\ge K_0$ and $l$ large, without the term $\beta^{-1}p\log(1/p)$. Dividing by $gK^2$ and inserting the first bound of [PT, (8.2)], $\frac34\Pr(H)\le p+\delta$, gives [PT, (8.5)], and the recursion and the upward iteration in the fixed supercell are then unchanged, with exponent $5/4$. As in [PT], they give the bound for every $l\ge1$.

*Item 6.* A ball of radius $R$ is covered by $M=M(R,r)$ balls of radius $r$, so $N\le\sum_{k\le M}N_k$ with $N_k$ their counts. By convexity, $e^{\lambda N}\le M^{-1}\sum_ke^{M\lambda N_k}$ and $N^{5/4}\le M^{1/4}\sum_kN_k^{5/4}$. Item 1 and $M\lambda t\le\frac c2t^{5/4}+C_{M\lambda}$ bound the first; the second follows with $c_R=c/(2M^{5/4})$.

*Item 5.* The proof of [PT, Theorem 9.1] uses the Gibbs state in three places. (a) It truncates the Gibbs sum to finitely many levels and uses [PT, Lemma 6.1] for finiteness at fixed $l$. A ground ensemble has finitely many vectors, all in $H^2$ (Lemma 3.4), so no truncation is needed. (b) It bounds the high Fourier modes by the spectral transfer [PT, (9.4)], whose second term is a heat error. For a ground ensemble, take $A=L=a^\dagger(z)a(f)G_K$ in Lemma 3.3 and $\rho_n=D\Psi_n$ with $D=[H_l,L]+\lambda L$. The vector $L\Psi_n$ lies in $H^2$ (multiplication by $G_K$ and contraction and insertion of smooth orbitals preserve $H^2$, as noted in [PT, §9]), so $\langle\Phi_j,[H_l,L]\Psi_n\rangle=(E_j-E_l)\langle\Phi_j,L\Psi_n\rangle$ for every eigenvector $\Phi_j$, which is (3.4). Lemma 3.3 gives $\lambda^2\sum_nw_n\|L\Psi_n\|^2\le\sum_nw_n\|D\Psi_n\|^2$ for every $\lambda>0$: this is [PT, (9.4)] without the factor $2$ and without the heat error, and the estimate of the reverse sum in [PT, §9] is not needed. (c) It uses [PT, Lemma 6.2] and [PT, Proposition 8.1] for the field energy and the count moments, which items 4 and 1 replace. The absorption step and [PT, Corollary 9.2] then apply verbatim.

*Items 2 and 3.* [PT, Lemma 10.2] (the Ward identity) uses only that the state is $\sum_nw_n|\Psi_n\rangle\langle\Psi_n|$ with eigenvectors $\Psi_n$ and $\sum_nw_n\|\Psi_n\|_{H^2}^2<\infty$, which holds by Lemma 3.4. [PT, Lemma 10.1], [PT, Lemma 10.3] and [PT, Proposition 10.4] use only [PT, Lemma 6.2], [PT, Proposition 8.1], [PT, Theorem 9.1 and Corollary 9.2] and [PT, Lemma 5.7], with translation symmetry; items 4, 1 and 5 replace the first three. This gives item 2, with $\|\rho_l\|_{L^2}\le|Q|^{1/2}U$, and item 3.

The density floor of the positive-temperature proof [PT, Proposition 7.1], which uses detailed balance, is not used; at zero temperature [CONTACT] takes its place. $\square$

Lean: `groundCountExpMoment_physical` (Ground.ColdCountPhysicalMoment), through `count_replacement_transfer` (Ground.ColdCountCalibratedComparison); `ground_canonical_field_of_weyl` (Ground.GroundFieldBudget); `groundWeightedTaggedHessian_of_moment_transfer` (Ground.ColdWeightedHessianAbsorption) with `groundWeightedShellTransfer_physical` (Ground.ColdWeightedShellPhysical) and `GroundCell.transfer_partial_coefficients` (Ground.GroundShellTransfer); `groundRowInputs_of_physical_count` (Ground.ColdWeightedRow); `groundUniformTagKinetic_physical` (Ground.TagKineticUniform); `ground_folded_density_of_hessian` (Ground.GroundFoldedDensity); `groundSignedWardEstimates_of_hessian_and_shortMajorant` (Ground.GroundWardForce).

### 3.4 The limit density

**Proposition 3.6.** Assume [CONTACT]. A ground limit exists. For every ground limit $\nu$, along a ground sequence realizing it, $\rho_{l_j}$ converges uniformly to a continuous function $n\in W^{2,2}(Q)$ with $\nu=n\,dx$, $\int_Qn=q$, $\min_Qn>0$, and
$$
\Delta n+4Vn\in L^3(Q). \tag{3.5}
$$

*Proof.* *Existence.* Choose by Lemma 3.4 a ground ensemble for every $l$. The measures $\rho_l\,dx$ have mass $q$ on the compact space $Q$, so a subsequence converges weakly (Banach–Alaoglu in $C(Q)^*$).

*Identification.* Let $\nu$ be a ground limit along $(l_j,\Gamma_j)$, and drop the finitely many $j$ with $l_j<L_0$. By Proposition 3.5(2) the $\rho_{l_j}$ are bounded in $W^{2,2}(Q)$, which embeds compactly in $C(Q)$. Every uniform cluster point $u$ of $(\rho_{l_j})$ satisfies $\int fu=\int f\,d\nu$ for all $f\in C(Q)$, so all cluster points are the same continuous function $n$, and the whole sequence converges uniformly to $n$. Then $\nu=n\,dx$, $\int n=q$, and $n\in W^{2,2}$ as a weak limit of a bounded sequence. For every $c\in Q$, [CONTACT] gives $\rho_{l_j}(c)\ge b_c$ for large $j$, so $n(c)\ge b_c>0$. A positive continuous function on the compact $Q$ has a positive minimum.

*Ward limit.* With $R_j=R_{l_j}$ from Proposition 3.5(3), pass to a subsequence with $R_j\rightharpoonup R$ weakly in $L^3$. Since $V\in L^2$ and $\rho_{l_j}\to n$ uniformly, $V\rho_{l_j}\to Vn$ in $L^2$, and $\Delta\rho_{l_j}\to\Delta n$ in distributions. Hence $\Delta n=R-4Vn$, which is (3.5). The same passage is [PT, Proposition 10.5(2)]. $\square$

The contact theorem is used at every point of $Q$, so no separate treatment of nuclear and interstitial points is needed.

Lean: `exists_physicalGroundLimit` (Ground.ColdPhysicalLimit); `floors_of_contact` (Ground.Contact); `ground_limit_positive` (Ground.ZeroTemperatureAssembly); `measure_eq_ground_density` (Ground.ColdCrystalBoundary); `ground_signed_ward_limit` (Ground.GroundWard).

### 3.5 The one-body inverse at zero temperature

**Theorem 3.7** (ground inverse for a positive density). Let $n\in W^{2,2}(Q)$ be continuous with $m:=\min_Qn>0$ and $N:=\int_Qn$. There are a real $v\in L^2(Q)$ and a ground occupation $\gamma$ of $v$ at Fermi level $0$ and filling $N$ with $n_\gamma=n$ almost everywhere and $v-\Delta n/(4n)\in L^3(Q)$.

The proof cools auxiliary noninteracting thermal inverses while the density $n$ stays fixed. No interacting limit is interchanged with the temperature limit. In this subsection, a *data constant* is a constant that depends only on $\Lambda$, $m$, $M:=\max_Qn$, $N$ and $\|\Delta n\|_{L^2}$; $C$ denotes data constants.

**Auxiliary thermal inverses.** Put $f_\beta(\varepsilon)=2/(1+e^{\beta\varepsilon})$. An *exact thermal representation of $n$ at inverse temperature $\beta$* is a real $v\in L^2(Q)$ such that
$$
n(x)=⨍_{\mathcal B}\sum_jf_\beta(\varepsilon_j(k))\,|\varphi_j(k,x)|^2\,dk ,
$$
where $(\varphi_j(k),\varepsilon_j(k))_j$ is an orthonormal eigenbasis of $h_v(k)$. By [PT, Theorem 11.1] one exists for every $\beta>0$. We use the following fixed-$\beta$ facts for $v\in L^2$ from [PT, Lemma 5.1]: $h_v(k)$ is self-adjoint on $H^2$ with form domain $H^1$, compact resolvent and eigenvalues bounded below uniformly in $k$; its eigenvectors lie in $H^2(Q)$, hence are continuous with gradients in $L^6$. Write $f=f_\beta(\varepsilon_j(k))$, $\gamma_\beta(k)=f_\beta(h_v(k))$, and
$$
T=⨍\sum_jf\,\tfrac12\|D_k\varphi_j\|^2,\qquad \tau=\tfrac12⨍\sum_jf\,|D_k\varphi_j|^2,\qquad e=⨍\sum_jf\,\varepsilon_j|\varphi_j|^2 ,
$$
with $⨍$ the normalized $k$-integral. The orbital identity [PT, Lemma 5.4] reads
$$
\tfrac14\Delta n=vn+\tau-e . \tag{3.6}
$$
All estimates below hold for *every* exact thermal representation, not only for a constructed one.

**Lemma 3.8** (energy bounds uniform in $\beta$). There is a data constant $C$, and for each $p\ge1$ a data constant $C_p$, such that every exact thermal representation of $n$ at $\beta\ge1$ satisfies:

1. $T\le C$ and $|\int_Qvn|\le C$;
2. $⨍\sum_jf^{4/5}\le C$ and $⨍\sum_jf\,(\varepsilon_j)_+^p\le C_p\beta^{-p}$;
3. $\|v_+\|_{L^2}\le C$;
4. the bottom $\varepsilon_0$ of the spectrum of $h_v(0)$ satisfies $|\varepsilon_0|\le C$.

*Proof.* (1) Let $s(t)=t\log(t/2)+(2-t)\log(1-t/2)$ on $[0,2]$; it is convex and $s\le0$. For a measurable field $\eta(k)$ of trace-class operators with $0\le\eta\le2$ and finite kinetic energy put $\mathcal F(\eta)=⨍\operatorname{Tr}[h_v(k)\eta(k)]+\beta^{-1}⨍\operatorname{Tr}s(\eta(k))$. Two elementary facts are used. First, $t\mapsto\varepsilon t+\beta^{-1}s(t)$ is minimized on $[0,2]$ at $t=f_\beta(\varepsilon)$, with minimum $-2\beta^{-1}\log(1+e^{-\beta\varepsilon})$. Second, the Peierls inequality $\operatorname{Tr}s(\eta)\ge\sum_js(\langle u_j,\eta u_j\rangle)$ holds for every orthonormal basis $(u_j)$ and convex $s$: by Jensen's inequality for the spectral measure of $\eta$ in the unit vector $u_j$, $\langle u_j,s(\eta)u_j\rangle\ge s(\langle u_j,\eta u_j\rangle)$; sum over $j$. Using the eigenbasis of $h_v(k)$, $\mathcal F(\eta)\ge\mathcal F(\gamma_\beta)$ for every such $\eta$. Using the Fourier basis and $\beta\ge1$,
$$
⨍\operatorname{Tr}[-\tfrac14D_k^2\eta]+\beta^{-1}⨍\operatorname{Tr}s(\eta)\ \ge\ -⨍\sum_K2\beta^{-1}\log\big(1+e^{-\beta|K+k|^2/4}\big)\ \ge\ -2⨍\sum_Ke^{-|K+k|^2/4}=:-C_0 ,
$$
so $\mathcal F(\gamma_\beta)\ge\frac12T-C_0+\int vn$. For $t\in\{\frac12,\frac32\}$ let $P_J$ be the projection onto $J$ fixed Fourier modes and $\eta_t(k)=(|Q|/J)\sqrt{tn}\,P_J\sqrt{tn}$, independent of $k$. Its diagonal is $tn$, $\|\eta_t\|\le|Q|tM/J\le2$ for $J\ge|Q|M$, its entropy term is $\le0$, and its kinetic energy is bounded by a data constant because $\|\nabla\sqrt n\|_2^2\le\|\nabla n\|_2^2/(4m)$. Hence $\frac12T-C_0+(1-t)\int vn\le C$ for $t=\frac12$ and $t=\frac32$. Adding the two inequalities bounds $T$; each one then bounds $\pm\int vn$.

(2) Let $f_1\ge f_2\ge\dots$ be the eigenvalues of $\gamma_\beta(k)$ and $a_1\le a_2\le\dots$ those of $1-\frac12D_k^2$. Ky Fan's inequality $\sum_{j\le J}\langle u_j,Au_j\rangle\ge\sum_{j\le J}a_j$ for orthonormal $u_j$, with Abel summation, gives $\sum_jf_ja_j\le\operatorname{Tr}[(1-\frac12D_k^2)\gamma_\beta(k)]$. Counting lattice points gives $a_j\ge c\,j^{2/3}$ uniformly in $k\in\mathcal B$. By Hölder, $\sum_jf_j^{4/5}\le(\sum_jf_ja_j)^{4/5}(\sum_ja_j^{-4})^{1/5}$, and $\sum_ja_j^{-4}\le C\sum_jj^{-8/3}<\infty$. Integrate in $k$ and use Jensen to get $⨍\sum f^{4/5}\le C(N+T)^{4/5}$. For $\varepsilon>0$, $f_\beta(\varepsilon)\le2e^{-\beta\varepsilon}$, so $f^{1/5}(\beta\varepsilon)^p\le C_p$, that is, $f\varepsilon_+^p\le C_p\beta^{-p}f^{4/5}$.

(3) Put $e_+=⨍\sum f(\varepsilon_j)_+|\varphi_j|^2\ge e$. Since $\tau\ge0$, (3.6) gives $v\le(|\Delta n|/4+e_+)/m$. By the Gagliardo–Nirenberg inequality on $Q$ and $|\nabla|\varphi||\le|D_k\varphi|$, a normalized $\varphi$ has $\|\varphi\|_4^2\le C(1+\|D_k\varphi\|_2^2)^{3/4}$. By Minkowski and Hölder with exponents $4$ and $\frac43$ for the measure $f\,dk$ on (band, $k$),
$$
\|e_+\|_2\le C⨍\sum f(\varepsilon_j)_+(1+\|D_k\varphi_j\|^2)^{3/4}\le C\Big(⨍\sum f(\varepsilon_j)_+^4\Big)^{1/4}\big(N+2T\big)^{3/4}\le C .
$$

(4) The eigenspace of $\varepsilon_0$ contains a nonnegative normalized function $g$, since $|\varphi|$ has no larger form value than $\varphi$. The constant trial gives $\varepsilon_0\le|Q|^{-1}\int v\le|Q|^{-1/2}\|v_+\|_2\le C$. Since $g$ is real, $\langle g,h_v(k)g\rangle=\varepsilon_0+\frac12|k|^2$, so the lowest eigenvalue of every fibre is at most $\varepsilon_0+d_{\mathcal B}$, $d_{\mathcal B}=\max_{\mathcal B}\frac12|k|^2$. If $\varepsilon_0\le-d_{\mathcal B}$, that eigenvalue is $\le0$ and has $f\ge1$, so $⨍\sum f(\varepsilon_j)_-\ge-\varepsilon_0-d_{\mathcal B}$. On the other hand $⨍\sum f\varepsilon_j=T+\int vn\ge-C$ by (1), so $⨍\sum f(\varepsilon_j)_-\le⨍\sum f(\varepsilon_j)_++C\le C$ by (2). Hence $\varepsilon_0\ge-C$. $\square$

Lean: `exact_target_energy_budget` (ContinuumTargetExactEnergy), `exact_target_physical_energy` (ContinuumTargetPhysicalEnergy), `exact_target_gamma_lower` (ContinuumTargetGammaEnergy), `cooling_moment_majorant` (Ground.CoolingMoments), `cooling_thermal_inverse` (Ground.CoolingExtraction).

**Lemma 3.9** (the bottom orbital). There is a data constant $c_*>0$ such that for every exact thermal representation at $\beta\ge1$ and every nonnegative normalized eigenfunction $g$ of $h_v(0)$ at $\varepsilon_0$:

1. $g\ge c_*$ on $Q$;
2. (ground-state representation) for every $k$ and $f\in H^1(Q)$, $z=f/g\in H^1(Q)$ and
$$
\tfrac12\|D_kf\|^2+\int(v-\varepsilon_0)|f|^2=\tfrac12\int g^2|D_kz|^2 ; \tag{3.7}
$$
   in particular $\varepsilon_j(k)\ge\varepsilon_0$ for all $j,k$, and for every eigenpair $(\varphi,\varepsilon)$ of $h_v(k)$ the quotient $\chi=\varphi/g$ satisfies, weakly,
$$
-D_k\cdot(g^2D_k\chi)=2\lambda\,g^2\chi,\qquad\lambda=\varepsilon-\varepsilon_0\ge0 ; \tag{3.8}
$$
3. $⨍\sum_jf\,(1+|\varepsilon_j|)^p\le C_p$ and $⨍\sum_jf\,(1+\lambda_j)^p\le C_p$ for every $p\ge0$, with $\lambda_j=\varepsilon_j-\varepsilon_0$.

*Proof.* (1) Put $c=v_++|\varepsilon_0|$; by Lemma 3.8, $\|c\|_{L^2}\le C$. Since $g\ge0$ and $v-\varepsilon_0\le c$, the eigenvalue equation gives $\frac12\Delta g-cg\le0$ weakly: $g$ is a nonnegative supersolution. Trudinger's weak Harnack inequality for nonnegative supersolutions with zeroth-order coefficient in $L^{q/2}$, $q>3$ [N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic equations*, Comm. Pure Appl. Math. 20 (1967) 721–747; for bounded coefficients it is Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer 2001, Theorem 8.18], applied with $q=4$ ($L^{q/2}=L^2$) and exponent $p=2<3$, gives for a fixed radius $R$ (a quarter of the injectivity radius of $Q$)
$$
\inf_{B(x,R)}g\ \ge\ c_1R^{-3/2}\|g\|_{L^2(B(x,2R))}\qquad(x\in Q),
$$
with $c_1$ a data constant. Cover $Q$ by $L$ balls of radius $R$; one of them carries $\int g^2\ge1/L$, which gives a lower bound for $g$ on a ball of radius $R$. If $g\ge a$ on $B(y,R)$ and $|z-y|\le R$, then $\|g\|^2_{L^2(B(z,2R))}\ge a^2|B_R|$, so $g\ge c_2a$ on $B(z,R)$. A chain of at most $\lceil\operatorname{diam}(Q)/R\rceil$ such steps reaches every point.

(2) At fixed $\beta$, $g\in H^2(Q)\subset L^\infty\cap W^{1,3}$ by [PT, Lemma 5.1] and $g\ge c_*$, so $f\mapsto f/g$ maps $H^1$ onto $H^1$. For bounded $z\in H^1$, expand $|D_k(gz)|^2=|z|^2|\nabla g|^2+g^2|D_kz|^2+2g\nabla g\cdot\operatorname{Re}(\bar zD_kz)$ and test the eigenvalue equation of $g$ with $g|z|^2$, using $\nabla|z|^2=2\operatorname{Re}(\bar zD_kz)$. This gives (3.7) for bounded $z$, and density gives it in general. The left side of (3.7) is $\langle f,(h_v(k)-\varepsilon_0)f\rangle$, so $\varepsilon_j(k)\ge\varepsilon_0$. Polarizing (3.7) with $f=g\zeta$ gives (3.8).

(3) By (2) and Lemma 3.8(4), $(\varepsilon_j)_-\le C$ and $\lambda_j\le|\varepsilon_j|+C$. Use $⨍\sum f=N$ and Lemma 3.8(2). $\square$

Lean: `cooling_bottom_floor` (Ground.CoolingBottomBoxUpper), `uniform_exact_gamma_floor` (ContinuumTargetExactGround), `uniform_torus_ground_floor` (GroundMoserFloor). The Lean floor uses Moser iteration in place of the weak Harnack inequality.

**Lemma 3.10** (an occupied window at the band bottom). There are data constants $\beta_0\ge1$ and $b>0$ such that every exact thermal representation at $\beta\ge\beta_0$ has $\varepsilon_0\le-b$. Put $\delta=\min(b/2,\,2r_{\mathcal B}^2)$, where $r_{\mathcal B}$ is the radius of the largest ball about $0$ contained in $\mathcal B$. Then $f_\beta(\varepsilon)\ge1$ whenever $\varepsilon\le\varepsilon_0+\delta$. Moreover $|\{g^2>t\}|\le Ct^{-5/3}$ for $t>0$; in particular $\|g^2\|_{L^{8/5}}\le C$.

*Proof.* *Occupied mass away from $k=0$.* Let $S\subset\Lambda^*$ be finite and $P_S$ the projection onto its modes. Then $\operatorname{Tr}\gamma_\beta(k)\le2\#S+\operatorname{Tr}[(1-P_S)\gamma_\beta(k)]$, and $⨍\operatorname{Tr}[(1-P_S)\gamma_\beta]\le T/t_S$ with $t_S=\min\{\frac12|K+k|^2:K\notin S,\ k\in\mathcal B\}$. Choose $S\ni0$ (so that $t_S>0$) with $C_T/t_S\le N/8$, where $C_T$ is the bound $T\le C_T$ of Lemma 3.8(1), and then $\kappa>0$ such that the ball $B_\kappa=\{|k|<\kappa\}$ has normalized measure at most $N/(16\#S)$. Then the occupied mass with $k\in B_\kappa$ is at most $N/4$. Since $\int g^2=1$, $|\{g>R\}|\le R^{-2}$, and $\int_{\{g>R\}}n\le MR^{-2}\le N/4$ for $R^2=4M/N$. So the occupied mass with $k\notin B_\kappa$ and $x\in\{g\le R\}$ is at least $N/2$.

*Lower bound on the energy above the bottom.* For $k\in\mathcal B$ and periodic $z$, $\|D_kz\|^2=\sum_K|K+k|^2|\hat z_K|^2\ge|k|^2\|z\|^2$, because $|K+k|\ge|k|$ on the Voronoi cell. With $\chi_j=\varphi_j/g$, (3.7), $g\ge c_*$ and $|\chi_j|\ge|\varphi_j|/R$ on $\{g\le R\}$ give, for $k\notin B_\kappa$,
$$
\sum_jf(\varepsilon_j-\varepsilon_0)=\tfrac12\sum_jf\int g^2|D_k\chi_j|^2\ge\frac{c_*^2\kappa^2}{2R^2}\sum_jf\int_{\{g\le R\}}|\varphi_j|^2 .
$$
The left side is nonnegative for every $k$. Integrating, $⨍\sum f(\varepsilon_j-\varepsilon_0)\ge c_*^2\kappa^2N/(4R^2)=:\Theta$.

*Upper bound.* $⨍\sum f(\varepsilon_j-\varepsilon_0)\le⨍\sum f(\varepsilon_j)_+-N\varepsilon_0\le C_1\beta^{-1}-N\varepsilon_0$ by Lemma 3.8(2). Hence $\varepsilon_0\le(C_1\beta^{-1}-\Theta)/N\le-\Theta/(2N)=:-b$ for $\beta\ge\beta_0:=\max(1,2C_1/\Theta)$. If $\varepsilon\le\varepsilon_0+\delta$, then $\varepsilon\le-b/2<0$ and $f_\beta(\varepsilon)\ge1$.

*Weak $L^{5/3}$.* Let $\nu=g^2dx$, a probability measure. The operator $A_k=g^{-1}(h_v(k)-\varepsilon_0)g$ on $L^2(\nu)$ is unitarily equivalent to $h_v(k)-\varepsilon_0$ through $z\mapsto gz$ and has form $\frac12\int g^2|D_kz|^2$ by (3.7). Let $P=1_{[0,\delta]}(A_k)$. Since $\gamma_\beta(k)\ge1_{(-\infty,\varepsilon_0+\delta]}(h_v(k))$, the diagonal $n_k$ of $\gamma_\beta(k)$ satisfies $n_k\ge g^2\sum_i|\zeta_i|^2\ge g^2|P1|^2$, where $(\zeta_i)$ is a $\nu$-orthonormal basis of the finite-dimensional range of $P$; the last step is Cauchy–Schwarz with $\|1\|_\nu=1$. The form value of the constant is $\frac12|k|^2$, so $\|(1-P)1\|_\nu^2\le|k|^2/(2\delta)$. For a measurable $E$ with $\nu(E)=h$ and $|k|\le(\delta h/2)^{1/2}$, $\|P1\|_{L^2(E,\nu)}\ge\sqrt h/2$, hence $\int_En_k\ge h/4$. Integrating over this ball of $k$ (it lies in $\mathcal B$, since $h\le1$ and $\delta\le2r_{\mathcal B}^2$ give $(\delta h/2)^{1/2}\le r_{\mathcal B}$) gives $\int_En\ge c\,h^{5/2}$. For $E=\{g^2>t\}$ we have $h\ge t|E|$ and $\int_En\le M|E|$, so $|E|\le Ct^{-5/3}$. Integrating the distribution function gives the $L^{8/5}$ bound. $\square$

Lean: `fixed_target_occupied_gamma` (ContinuumTargetCoolingWindow).

**Lemma 3.11** (upper bound on the bottom orbital). There is a data constant $c^*$ with $g\le c^*$ on $Q$ for every exact thermal representation at $\beta\ge\beta_0$.

*Proof.* *Weighted Sobolev inequality.* For $z\in H^1(Q)$, Hölder with $\|g^2\|_{8/5}\le C$, the Sobolev inequality and $g\ge c_*$ give
$$
\Big(\int g^2|z|^{9/4}\Big)^{8/9}\le C\|z\|_{L^6}^2\le C\int g^2(|\nabla z|^2+|z|^2). \tag{3.9}
$$

*A low band near $k=0$.* By (3.7) with $f=g$, $\langle g,(h_v(k)-\varepsilon_0)g\rangle=\frac12|k|^2$. Since $\sum_j|\langle\varphi_j,g\rangle|^2=1$, some band has $\lambda:=\varepsilon_j(k)-\varepsilon_0\le\frac12|k|^2$. Let $\chi=\varphi_j/g$. Then $\int g^2|\chi|^2=1$ and $\frac12\int g^2|D_k\chi|^2=\lambda$, so $\int g^2|\nabla\chi|^2\le4\lambda+2|k|^2\le4|k|^2$. With $\bar c$ the mean of $\chi$ over $Q$, Hölder, the Poincaré–Sobolev inequality into $L^{16/3}$ and $g\ge c_*$ give
$$
\int g^2|\chi-\bar c|^2\le\|g^2\|_{8/5}\|\chi-\bar c\|_{L^{16/3}}^2\le C\|\nabla\chi\|_2^2\le C_2|k|^2 .
$$
Since $1\le2\int g^2|\chi-\bar c|^2+2|\bar c|^2$, we get $|\bar c|^2\ge\frac14$ for $|k|^2\le1/(4C_2)$.

*The band dominates $g/4$.* Put $u=\chi/\bar c-1$. Then $\int g^2|u|^2\le4C_2|k|^2$, $u\in H^1\cap L^\infty$ (at $k=0$ this already gives $u=0$, and the iteration below is not needed), and by (3.8), using $D_k1=ik$,
$$
\tfrac12\int g^2D_ku\cdot\overline{D_k\psi}=\lambda\int g^2(u+1)\bar\psi-\tfrac12\int g^2\,ik\cdot\overline{D_k\psi}\qquad(\psi\in H^1).
$$
For $0<\sigma\le1$ let $\Omega_\sigma=\{|u|>\sigma\}$, $z=(|u|-\sigma)_+$ and $\psi=(u/|u|)z$, a Lipschitz function of $u$. On $\Omega_\sigma$ write $u=|u|e^{i\theta}$. Then $\operatorname{Re}D_ku\cdot\overline{D_k\psi}=|\nabla z|^2+|u|z|\nabla\theta+k|^2$, while $|D_k\psi|^2=|\nabla z|^2+z^2|\nabla\theta+k|^2$. So $I:=\operatorname{Re}\int g^2D_ku\cdot\overline{D_k\psi}$ dominates both $\int g^2|\nabla z|^2$ and $\|D_k\psi\|_\nu^2$. The constant term is at most $\frac12|k|\nu(\Omega_\sigma)^{1/2}\|D_k\psi\|_\nu\le\frac14I+\frac14|k|^2\nu(\Omega_\sigma)$, and the eigenvalue term at most $\lambda(\|z\|_\nu^2+2\nu(\Omega_\sigma)^{1/2}\|z\|_\nu)$. Hence
$$
\int g^2|\nabla z|^2\le|k|^2\nu(\Omega_\sigma)+4\lambda\|z\|_\nu^2+8\lambda\nu(\Omega_\sigma)^{1/2}\|z\|_\nu .
$$
Let $Y=\|z\|_{L^{9/4}(\nu)}^2$, so $\|z\|_\nu^2\le\nu(\Omega_\sigma)^{1/9}Y$. Combining with (3.9), if $\nu(\Omega_\sigma)\le\theta$ for a small data constant $\theta$ and $|k|\le1$, the $Y$ terms are absorbed and $Y\le C_4|k|^2\nu(\Omega_\sigma)$. Since $z\ge t-\sigma$ on $\Omega_t$,
$$
\nu(\Omega_t)\le\Big(\frac{C_5|k|}{t-\sigma}\Big)^{9/4}\nu(\Omega_\sigma)^{9/8}\qquad(0<\sigma<t,\ \sigma\le1,\ \nu(\Omega_\sigma)\le\theta).
$$
Take $\sigma_0=A_*|k|$, with $A_*$ such that Chebyshev gives $\nu(\Omega_{\sigma_0})\le4C_2/A_*^2\le\theta$. Stampacchia's iteration ends the argument. Put $\varphi(t)=\nu(\Omega_t)$, which is nonincreasing and at most $1$, $d=512C_5|k|$ and $\sigma_s=\sigma_0+d(1-2^{-s})$; for small $|k|$ all $\sigma_s$ lie in $(0,1]$, and $\varphi(\sigma_s)\le\varphi(\sigma_0)\le\theta$. By induction, $\varphi(\sigma_s)\le2^{-18s}\varphi(\sigma_0)$: the last display with $\sigma=\sigma_s$, $t=\sigma_{s+1}$, $t-\sigma=2^{-s-1}d$ gives $\varphi(\sigma_{s+1})\le(2^{s-8})^{9/4}\big(2^{-18s}\varphi(\sigma_0)\big)^{9/8}=2^{-18(s+1)}\varphi(\sigma_0)^{9/8}\le2^{-18(s+1)}\varphi(\sigma_0)$. Hence $\nu(\Omega_{\sigma_0+d})=0$. So $\|u\|_\infty\le(A_*+512C_5)|k|\le\frac12$ for $|k|\le k_1$, and then $|\chi|\ge|\bar c|/2\ge\frac14$, that is, $|\varphi_j|^2\ge g^2/16$ on $Q$.

*Averaging.* Let $k_2=\min(k_1,\sqrt{2\delta})$. For $|k|\le k_2$ the band found above has $\varepsilon_j(k)\le\varepsilon_0+\delta$, hence $f\ge1$ by Lemma 3.10, and $n_k(x)\ge|\varphi_j(k,x)|^2\ge g(x)^2/16$. The band may be chosen separately for each $k$; no measurable choice is needed, because the inequality concerns the measurable function $n_k$. Integrating over $|k|\le k_2$ gives $M\ge n(x)\ge c\,k_2^3\,g(x)^2$. $\square$

Lean: `cooling_bottom_upper`, `nearby_orbital_lower`, `exists_low_band` (Ground.CoolingBottomBoxUpper); `weighted_mean_deviation`, `quotient_near_one` (Ground.CoolingBottomBoxTruncation); `ground_upper_of_nearby_orbital` (ContinuumTargetGroundUpper).

**Lemma 3.12** (quotient estimates). Put $d_0=c_*^2$ and $b_0=(c^*)^2$, so that $d_0\le g^2\le b_0$ for $\beta\ge\beta_0$. There are $\alpha_0\in(0,\frac12]$ and data constants $C$ such that, for every exact thermal representation at $\beta\ge\beta_0$, every $k$ and every eigenpair $(\varphi,\varepsilon)$ of $h_v(k)$ with $\|\varphi\|_2=1$, the quotient $\chi=\varphi/g$ with $\lambda=\varepsilon-\varepsilon_0$ satisfies:

1. $\sup_Q|\chi|\le C(1+\lambda)^{3/4}$;
2. $|\chi(x)-\chi(y)|\le C(1+\lambda)^{2}|x-y|^{\alpha_0}$;
3. if moreover $|g^2(x)-g^2(y)|\le H|x-y|^{\alpha}$ for some $\alpha\in(0,\alpha_0]$, then $|D_k\chi|\le C_H(1+\lambda)^{5/4}$ almost everywhere, with $C_H$ depending also on $H$ and $\alpha$.

*Proof.* Lift to $\mathbb R^3$ and put $\tilde\chi(x)=e^{ik\cdot x}\chi(x)$, so that $\nabla\tilde\chi=e^{ik\cdot x}D_k\chi$. By (3.8), $\tilde\chi$ is a weak solution of the real divergence-form equation $-\operatorname{div}(a\nabla\tilde\chi)=2\lambda a\tilde\chi$ with $a=g^2$, $d_0\le a\le b_0$, and the real and imaginary parts are solutions separately. Fix $x_0$, put $R=(1+\lambda)^{-1/2}$ and $w(y)=\tilde\chi(x_0+Ry)$. Then $-\operatorname{div}(a_R\nabla w)=2\lambda R^2a_Rw$ on $B(0,2)$, with $a_R=a(x_0+R\,\cdot)$, ellipticity constants $d_0,b_0$, and zeroth-order coefficient bounded by $2b_0$, all independent of $\lambda$. The local maximum principle [Gilbarg–Trudinger, Theorem 8.17] and the interior Hölder estimate [Gilbarg–Trudinger, Theorem 8.24] give $\sup_{B_1}|w|\le C\|w\|_{L^2(B_2)}$ and $|w(y)-w(y')|\le C\sup_{B_1}|w|\,|y-y'|^{\alpha_0}$ on $B_{1/2}$. Since $\int_Qg^2|\chi|^2=1$, $\int_Q|\chi|^2\le d_0^{-1}$, and a ball of radius $2R\le2$ meets a bounded number of cells, so $\|w\|_{L^2(B_2)}^2\le CR^{-3}$. This gives (1). For (2), scale back: $|\tilde\chi(x)-\tilde\chi(y)|\le C(1+\lambda)^{3/4+\alpha_0/2}|x-y|^{\alpha_0}$ for $|x-y|\le R/2$, and the same bound holds for $|x-y|>R/2$ by (1). Removing the phase $e^{ik\cdot x}$ costs $|k||x-y|\sup|\chi|$. For (3), the rescaled coefficient has $[a_R]_{\alpha;B_2}\le HR^\alpha\le H$. Moving the zeroth-order term to the right-hand side as a bounded source, the interior Schauder estimate for divergence-form equations with Hölder coefficients [Gilbarg–Trudinger, Theorem 8.32; it assumes $C^{1,\alpha}$ regularity, which holds for $W^{1,2}$ solutions by M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems, Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale 2012, Chapter 5 (Schauder estimates for equations in divergence form), after the bounded source $f=2\lambda R^2a_Rw$ is written, on $B_1$, as the divergence of the Hölder field $\nabla\mathcal N(\mathbf 1_{B_1}f)$, $\mathcal N$ the Newtonian potential] gives $\sup_{B_{1/2}}|\nabla w|\le C_H\sup_{B_1}|w|$. Scaling back, $|\nabla\tilde\chi(x_0)|\le C_HR^{-1}(1+\lambda)^{3/4}$. $\square$

The scaling $R=(1+\lambda)^{-1/2}$ is what makes every bound polynomial in the energy, which is summable against the Fermi weights by Lemma 3.9(3).

Lean: `fibre_holder_quotient` (Ground.FibreQuotientHolder), `fibre_campanato_gradient` (Ground.FibreQuotientCampanato), `fibre_quotient_lipschitz` (Ground.CoolingBottomBoxGradient). The Lean gradient step is an interior Campanato estimate, which is the method of the cited Schauder theorem.

**Proposition 3.13** (cooling bound). There is a data constant $C$ such that every exact thermal representation of $n$ at $\beta\ge\beta_0$ satisfies
$$
\|v-\Delta n/(4n)\|_{L^3}\le C,\qquad\|v\|_{L^2}\le C .
$$

*Proof.* Fix $g$ as in Lemma 3.9. All sums below are $⨍\sum_jf\,(\cdot)$ over bands and $k$. By Lemma 3.12(1), Lemma 3.9(3) and $\varphi_j=g\chi_j$, the series $\sum f|\varphi_j|^2$ converges uniformly, so its sum is continuous and equals $n$ everywhere.

*Step 1: $g^2$ is uniformly Hölder.* Put $S=n/g^2=⨍\sum f|\chi_j|^2$. By Lemma 3.12(1)–(2),
$$
|S(x)-S(y)|\le⨍\sum f\,2\sup|\chi_j|\,|\chi_j(x)-\chi_j(y)|\le C|x-y|^{\alpha_0}⨍\sum f(1+\lambda_j)^{11/4}\le C|x-y|^{\alpha_0}.
$$
Also $S\ge m/b_0$, and $n\in W^{2,2}\subset C^{0,1/2}$ with a data bound. Hence $g^2=n/S$ is $\alpha_0$-Hölder with a data constant $H$.

*Step 2: $S$ is Lipschitz and $g\in W^{1,6}$.* By Lemma 3.12(3) with this $H$, each $|\chi_j|^2$ is Lipschitz with constant $2\sup|\chi_j|\,\|D_k\chi_j\|_\infty\le C(1+\lambda_j)^2$, because $\nabla|\chi|^2=2\operatorname{Re}(\bar\chi D_k\chi)$. Summing, $S$ is Lipschitz with a data constant. Then $\nabla g=(S\nabla n-n\nabla S)/(2gS^2)$, and $\|\nabla n\|_{L^6}\le C\|n\|_{W^{2,2}}$, so $\|\nabla g\|_{L^6}\le C$.

*Step 3: orbitals.* From $\varphi=g\chi$ and $D_k\varphi=\chi\nabla g+gD_k\chi$, $\sup|\varphi_j|\le C(1+\lambda_j)^{3/4}$ and $\|D_k\varphi_j\|_{L^6}\le C(1+\lambda_j)^{5/4}$.

*Step 4: kinetic and energy densities.* By Minkowski's inequality in $L^3$, $\|\tau\|_{L^3}\le\frac12⨍\sum f\|D_k\varphi_j\|_{L^6}^2\le C⨍\sum f(1+\lambda_j)^{5/2}\le C$. Also $|e|\le⨍\sum f|\varepsilon_j|\sup|\varphi_j|^2\le C$.

*Step 5.* By (3.6), $v-\Delta n/(4n)=(e-\tau)/n$, so $\|v-\Delta n/(4n)\|_3\le m^{-1}(\|\tau\|_3+|Q|^{1/3}\|e\|_\infty)\le C$. Finally $\|v\|_2\le\|\Delta n\|_2/(4m)+|Q|^{1/6}\|v-\Delta n/(4n)\|_3$. $\square$

Lean: `fixedTargetCoolingBound` (Ground.CoolingBottomBoxClosure), through `coolingBottomBoxGradient` (same module), `cooling_bottom_square_holder`, `coolingHolderBounds_of_box_gradient` (Ground.CoolingBottomHolder), `cooling_bottom_gradient` (Ground.CoolingBottomBoxGradient), `coolingGroundBounds_of_holder_bounds` (Ground.CoolingHolderBounds), `coolingOrbitalBounds_of_ground_bounds` (Ground.CoolingQuotientBounds), `fixedTargetCoolingBound_of_orbital_bounds` (Ground.CoolingOrbitalBounds), `fixedTargetCoolingBound_of_zone_fields` (Ground.CoolingZoneFields).

**Proposition 3.14** (passage to an exact ground occupation). Let $\beta_i\to\infty$ and let $v_i$ be exact thermal representations of $n$ at $\beta_i$. After passing to a subsequence, $v_i\rightharpoonup v$ weakly in $L^2$, $v-\Delta n/(4n)\in L^3$, and there is a weakly measurable field $\gamma(k)$ of operators with $0\le\gamma(k)\le2$ such that, for almost every $k$,
$$
\gamma(k)1_{(-\infty,0)}(h_v(k))=2\cdot1_{(-\infty,0)}(h_v(k)),\qquad\gamma(k)1_{(0,\infty)}(h_v(k))=0, \tag{3.10}
$$
with finite kinetic energy, $⨍\operatorname{Tr}\gamma(k)\,dk=N$, and $⨍\operatorname{Tr}[\gamma(k)m_f]\,dk=\int_Qfn$ for every $f\in L^\infty(Q)$, where $m_f$ is multiplication by $f$.

*Proof.* *Potentials.* By Proposition 3.13, $(v_i)$ is bounded in $L^2$ and $r_i=v_i-\Delta n/(4n)$ is bounded in $L^3$. Pass to a subsequence with $v_i\rightharpoonup v$ in $L^2$ and $r_i\rightharpoonup r$ in $L^3$. Since $\Delta n/(4n)\in L^2$ is fixed, testing against bounded functions gives $r=v-\Delta n/(4n)$.

*Occupation matrices.* Let $\gamma_i(k)=f_{\beta_i}(h_{v_i}(k))$ and $\Gamma^i_{KK'}(k)=\langle e_K,\gamma_i(k)e_{K'}\rangle$. These entries are bounded by $2$ and measurable in $k$. By a diagonal argument over the countably many pairs $(K,K')$, pass to a subsequence along which every $\Gamma^i_{KK'}$ converges weakly in $L^2(\mathcal B)$ to some $\Gamma_{KK'}$. For a finite $S\subset\Lambda^*$ and $c\in\mathbb C^S$, the quantity $\sum_{K,K'\in S}\bar c_Kc_{K'}\Gamma^i_{KK'}(k)$ lies in the closed interval $[0,2|c|^2]$. Such closed convex constraints pass to weak limits almost everywhere (test against indicators of sets). Using a countable dense set of $(S,c)$, almost every $\Gamma(k)$ is the matrix of an operator $0\le\gamma(k)\le2$. The bounds $⨍\sum_{K\in S}\Gamma^i_{KK}\le N$ and $⨍\sum_{K\in S}\frac12|K+k|^2\Gamma^i_{KK}\le T\le C$ pass to the limit for each $S$, and monotone convergence in $S$ gives $⨍\operatorname{Tr}\gamma\le N$ and finite kinetic energy.

*Exact density.* For a positive trace-class $\eta$, a finite $S$, $P=P_S$, $f\in L^\infty$ and $t>0$, Cauchy–Schwarz in the Hilbert–Schmidt norm gives
$$
|\operatorname{Tr}(\eta m_f)-\operatorname{Tr}(P\eta Pm_f)|\le2\|f\|_\infty(\operatorname{Tr}\eta)^{1/2}(\operatorname{Tr}(1-P)\eta)^{1/2}\le\|f\|_\infty\big(t\operatorname{Tr}\eta+t^{-1}\operatorname{Tr}(1-P)\eta\big),
$$
and $\operatorname{Tr}(1-P)\eta\le\operatorname{Tr}[-\frac12D_k^2\eta]/t_S$, with $t_S$ as in Lemma 3.10. The compressed pairing $\operatorname{Tr}(P\eta Pm_f)$ is a finite linear combination of matrix entries of $\eta$ with coefficients independent of $k$. For $\eta=\gamma_i(k)$ we have $⨍\operatorname{Tr}(\gamma_im_f)=\int fn$, and the compressed pairings converge to those of $\gamma$. Hence $|\int fn-⨍\operatorname{Tr}(\gamma m_f)|\le2\|f\|_\infty(tN+C/(tt_S))$ for all $t>0$ and $S$. Choosing $t$ small and then $S$ large shows that the density of $\gamma$ is $n$; with $f=1$, $⨍\operatorname{Tr}\gamma=N$.

*Spectral rule.* The set $\{|f|^2:\|f\|_{H^1}\le1\}$ is relatively compact in $L^2(Q)$, because $H^1\subset L^4$ compactly and $\||f|^2-|g|^2\|_2\le\|f-g\|_4\,\||f|+|g|\|_4$. A weakly convergent sequence converges uniformly on compact sets, so $\epsilon_i=\sup_{\|f\|_{H^1}\le1}|\int(v_i-v)|f|^2|\to0$, and by polarization $|\int(v_i-v)\bar fg|\le2\epsilon_i\|f\|_{H^1}\|g\|_{H^1}$. Since $\|v_i\|_2\le C$, [PT, Lemma 5.1(1)] gives one $s$ and $c_0>0$ with $h_{v_i}(k)+s\ge c_0(1-\Delta)$ and $h_v(k)+s\ge c_0(1-\Delta)$ as forms, for all $i$ and $k$. The resolvent argument of Lemma 3.16, with the forms of $h_{v_i}(k)+s$ and $h_v(k)+s$ in place of those at $k$ and $k'$, gives $\|(h_{v_i}(k)+s)^{-1}-(h_v(k)+s)^{-1}\|\le2c_0^{-2}\epsilon_i$: $h_{v_i}(k)\to h_v(k)$ in norm-resolvent sense for every $k$ (this is the argument of the proof of [PT, Lemma 11.2]). Let $\theta$ be continuous with compact support in $(-\infty,0)$. Then $\theta(h_{v_i}(k))\to\theta(h_v(k))$ in norm [M. Reed and B. Simon, *Methods of Modern Mathematical Physics I*, Academic Press 1980, Theorem VIII.20], and $\|(\gamma_i(k)-2)\theta(h_{v_i}(k))\|\le\|\theta\|_\infty\sup_{\operatorname{supp}\theta}|f_{\beta_i}-2|\to0$. Hence $X_i(k)=(\gamma_i(k)-2)\theta(h_v(k))\to0$ in norm for every $k$. Fix $K,K'$ and $\psi\in L^\infty(\mathcal B)$. Expanding $\langle e_K,\gamma_i\theta(h_v)e_{K'}\rangle=\sum_{K''}\Gamma^i_{KK''}\langle e_{K''},\theta(h_v)e_{K'}\rangle$ and truncating to $K''\in S$ costs at most $2\|(1-P_S)\theta(h_v(k))e_{K'}\|$, uniformly in $i$. This error tends to $0$ as $S$ grows, for each $k$, with the bound $2\|\theta\|_\infty$, so its $k$-integral tends to $0$. The truncated sums have coefficients that are bounded and continuous in $k$, so they converge weakly. Dominated convergence for $X_i$ then gives $⨍\psi\langle e_K,(\gamma(k)-2)\theta(h_v(k))e_{K'}\rangle=0$ for all $\psi$. Hence $(\gamma(k)-2)\theta(h_v(k))=0$ for almost every $k$, simultaneously for a countable set of tents $\theta$ increasing to $1_{(-\infty,0)}$. Strong convergence of $\theta(h_v(k))$ gives the first identity in (3.10); the second is the same argument with $0$ in place of $2$. $\square$

By (3.10) and self-adjointness, $\gamma(k)=2\cdot1_{(-\infty,0)}(h_v(k))+\Pi\gamma(k)\Pi$ with $\Pi$ the spectral projection at $0$, so $\gamma(k)$ commutes with $h_v(k)$. No gap at the Fermi level, simplicity of eigenvalues or grand-energy comparison is needed.

**Remark 3.15** (measurable eigenbasis). To write $\gamma$ in the form of §3.1, choose $s$ with $h_v(k)+s\ge1$ for all $k$ and put $T(k)=(h_v(k)+s)^{-1}+\gamma(k)$. This is a weakly measurable field of compact, positive, injective operators ($\gamma(k)$ has finite rank). On each fibre both summands are diagonal in a common eigenbasis, with pairs $\big((\varepsilon+s)^{-1},g\big)$ where $g=2$ if $\varepsilon<0$, $g=0$ if $\varepsilon>0$ and $g\in[0,2]$ if $\varepsilon=0$. The map $(\varepsilon,g)\mapsto(\varepsilon+s)^{-1}+g$ is injective on such pairs: if $\varepsilon_1<\varepsilon_2$, then $g_1=2\ge g_2$ when $\varepsilon_1<0$, and $g_2=0\le g_1$ when $\varepsilon_1\ge0$; in both cases the values differ. So every eigenvector of $T(k)$ is an eigenvector of $h_v(k)$ and of $\gamma(k)$. The distinct eigenvalues of $T(k)$, in decreasing order, are measurable in $k$ by min–max over a countable dense set, and so are the corresponding spectral projections. Gram–Schmidt applied to the projections of a fixed dense sequence in $L^2(Q)$, discarding zero vectors, gives a measurable orthonormal eigenbasis, in which $\gamma(k)$ is diagonal with occupations obeying the ground rule.

Lean: `cooling_residual_limit` (Ground.CoolingExtraction); `cooling_ground_limit` (Ground.CoolingOccupation); `occupation_field_limit`, `occupation_limit_psd`, `occupation_limit_density` (Ground.OccupationLimit); `traceFunctional_compress_error`, `omitted_mass_le_kinetic` (Ground.FourierCompression); `fourierField_cutoff_operator` (Ground.CoolingSpectralLimit); `cooling_ground_spectral` (Ground.CoolingGroundSpectral); `shifted_occupation_inj`, `cooling_ground_occupation` (Ground.CoolingGroundField); `groundOccupation_of_limit_field` (Ground.CoolingGroundOccupation); `exists_measurable_eigenbasis` (Ground.MeasurableEigenSelection).

*Proof of Theorem 3.7.* Take $\beta_i=\beta_0+i$ and an exact thermal representation $v_i$ at each $\beta_i$. Proposition 3.14 gives $v\in L^2$ with $v-\Delta n/(4n)\in L^3$ and the field $\gamma$, which Remark 3.15 writes as a ground occupation of $v$ at Fermi level $0$ and filling $N$ with density $n$. $\square$

Lean: `positive_target_ground_inverse_of_cooling_bound` (Ground.PositiveTargetInverse) with `fixedTargetCoolingBound`.

### 3.6 A form bound for Kato potentials on the torus

**Lemma 3.16.** Let $w$ be Kato. For every $\epsilon>0$ there is $C_\epsilon$ with
$$
\int_Q|w||f|^2\le\epsilon\|\nabla f\|_2^2+C_\epsilon\|f\|_2^2\qquad(f\in H^1(Q)). \tag{3.11}
$$
Consequently there is $C$ with $\int|w||f|^2\le\frac12\cdot\frac12\|D_kf\|^2+C\|f\|^2$ for all $k\in\mathcal B$ and $f\in H^1$. So $h_w(k)$ is defined by the KLMN theorem [M. Reed and B. Simon, *Methods of Modern Mathematical Physics II*, Academic Press 1975, Theorem X.17] as a self-adjoint operator with form domain $H^1$. It is bounded below uniformly in $k$, has compact resolvent, and has a number of eigenvalues below any level $\mu$ that is bounded uniformly in $k$. For large $s$ the resolvent $(h_w(k)+s)^{-1}$ is Lipschitz continuous in norm on $\mathcal B$. Its eigenpairs are exactly the weak eigenpairs of §3.1.

*Proof.* *A Green-function bound.* Physical normalization gives $G=\frac{4\pi}{|Q|}\sum_{K\ne0}|K|^{-2}e^{iK\cdot x}$. The kernel $\mathcal K=|Q|^{-1}+G/(4\pi)$ is even, and convolution with it on $Q$ has Fourier multiplier $b_0=1$ and $b_K=|K|^{-2}$ for $K\ne0$, so $b_K\ge(1+|K|^2)^{-1}$. Let $W\ge0$ be bounded and $f$ a trigonometric polynomial, and put $u=Wf$. By Cauchy–Schwarz in Fourier space,
$$
\int W|f|^2=\langle f,u\rangle\le\|f\|_{H^1}\Big(\sum_Kb_K|\hat u_K|^2\Big)^{1/2}=\|f\|_{H^1}\langle u,\mathcal K*u\rangle^{1/2},
$$
with $\|f\|_{H^1}^2=\|f\|^2+\|\nabla f\|^2$. By $|f(x)f(y)|\le\frac12(|f(x)|^2+|f(y)|^2)$ and evenness of $\mathcal K$ (Schur's test),
$$
\langle u,\mathcal K*u\rangle\le\delta_W\int W|f|^2,\qquad \delta_W:=\sup_{x}\int_Q|\mathcal K(x-y)|W(y)\,dy .
$$
Since $\int W|f|^2<\infty$, this gives $\int W|f|^2\le\delta_W\|f\|_{H^1}^2$.

*Smallness of the Green function for the high part of $w$.* Near $0$, $G(x)-|x|^{-1}$ is bounded, and $G$ is bounded away from the lattice points. So for each $r>0$ there is $B_r$ with $|G(x)|\le B_r+\sum_{R\in\Lambda}1_{\{|x+R|<r\}}|x+R|^{-1}$. For $W\le|w|$ this gives $\delta_W\le(|Q|^{-1}+B_r/(4\pi))\int_QW+\kappa_w(r)/(4\pi)$. Given $\epsilon$, choose $r$ with $\kappa_w(r)\le2\pi\epsilon$. Since $w\in L^1(Q)$, choose $T$ such that $W_T=|w|1_{\{|w|>T\}}$ has $(|Q|^{-1}+B_r/(4\pi))\int W_T\le\epsilon/2$. Apply the bound to $\min(W_T,s)$ and let $s\to\infty$ by monotone convergence: $\int W_T|f|^2\le\epsilon\|f\|_{H^1}^2$. Then $\int|w||f|^2\le\epsilon\|f\|_{H^1}^2+T\|f\|^2$ for trigonometric polynomials, and for $f\in H^1$ by approximation in $H^1$ and almost everywhere, using Fatou's lemma.

*Fibres.* $\|\nabla f\|^2\le2\|D_kf\|^2+2|k|^2\|f\|^2$, so (3.11) with $\epsilon=1/8$ gives the relative bound $\frac12$ with respect to $\frac12\|D_kf\|^2$, uniformly on $\mathcal B$. Hence $h_w(k)\ge\frac14(-D_k^2)-C$ in the form sense. Min–max and the lattice-point count give eigenvalues $\ge cj^{2/3}-C$ uniformly in $k$, so the resolvent is compact and the counting bound holds.

*Continuity in $k$.* With $\|\nabla f\|^2\le2\|D_kf\|^2+2|k|^2\|f\|^2$, the bound $h_w(k)\ge\frac14(-D_k^2)-C$ gives $s$ and $c_0>0$ with $h_w(k)+s\ge c_0(1-\Delta)$ as forms for all $k\in\mathcal B$. Let $\mathfrak h_k$ be the sesquilinear form of $h_w(k)+s$. Since $D_kf=D_{k'}f+i(k-k')f$ and $\mathcal B$ is bounded, $|\mathfrak h_k(f,g)-\mathfrak h_{k'}(f,g)|\le C|k-k'|\,\|f\|_{H^1}\|g\|_{H^1}$. For $\varphi,\psi\in L^2$ put $u=(h_w(k)+s)^{-1}\varphi$ and $u'=(h_w(k')+s)^{-1}\psi$; then $c_0\|u\|_{H^1}^2\le\mathfrak h_k(u,u)=\langle u,\varphi\rangle$, so $\|u\|_{H^1}\le c_0^{-1}\|\varphi\|$, and likewise $\|u'\|_{H^1}\le c_0^{-1}\|\psi\|$. Hence
$$
\big|\big\langle\varphi,\big[(h_w(k)+s)^{-1}-(h_w(k')+s)^{-1}\big]\psi\big\rangle\big|=\big|\mathfrak h_{k'}(u,u')-\mathfrak h_k(u,u')\big|\le Cc_0^{-2}|k-k'|\,\|\varphi\|\,\|\psi\| .
$$

Since $H^1\subset\{f:\int|w||f|^2<\infty\}$, weak eigenpairs and operator eigenpairs coincide. $\square$

For $w\in L^2(Q)$ this is [PT, Lemma 5.1(1)–(2)]; the lemma extends it to the whole Kato class, which is the class of competitors in Theorem 3.1(d).

Lean: `torus_h1_form_bound_of_kato`, `strictZoneFormBound_of_kato` (Ground.ColdKatoBoundary); `periodicGreen_form` (Ground.ColdKatoGreenForm); `kato_green_high_tail` (Ground.ColdKatoGreenTail); `torus_form_bound_of_small_green_tails` (Ground.ColdKatoFormPassage); `strictZoneFormBound_of_zero_fibre` (Ground.ColdTorusGauge).

### 3.7 Gauge uniqueness

**Theorem 3.17.** Let $n$ be continuous with $\min_Qn>0$. Let $v\in L^2(Q)$ have a ground occupation $\gamma$ at Fermi level $\mu$ and filling $q'$, and let a Kato function $w$ have a ground occupation $\gamma'$ at Fermi level $\mu'$ and the same filling $q'$, with $n_\gamma=n_{\gamma'}=n$ almost everywhere. Then $w-v$ is almost everywhere constant.

*Proof.* *Step 1: energies.* $v$ is Kato by [PT, Lemma 5.2], so Lemma 3.16 applies to $u\in\{v,w\}$. For a measurable field $\eta$ of positive trace-class operators with finite trace $⨍\operatorname{Tr}\eta$ and finite kinetic energy $\mathsf K(\eta)=⨍\operatorname{Tr}[-\frac12D_k^2\eta]$, Lemma 3.16 applied orbital by orbital gives $\int|u|\,n_\eta\le\frac12\mathsf K(\eta)+C⨍\operatorname{Tr}\eta$. So $\mathcal E_u(\eta)=⨍\operatorname{Tr}[h_u(k)\eta(k)]\,dk=\mathsf K(\eta)+\int_Qu\,n_\eta$ is finite for $\eta\in\{\gamma,\gamma'\}$, and all interchanges of sums and integrals below are absolutely convergent.

*Step 2: fibrewise bathtub.* Let $(\varphi_j,\varepsilon_j,\gamma_j)$ be the eigendata of $\gamma(k)$ for $h_v(k)$. For a positive trace-class $\eta\le2$ with finite kinetic energy, the spectral theorem gives $\operatorname{Tr}[h_v(k)\eta]=\sum_j\varepsilon_j\langle\varphi_j,\eta\varphi_j\rangle$. Hence
$$
X_v(k;\eta):=\operatorname{Tr}[(h_v(k)-\mu)(\eta-\gamma(k))]=\sum_j(\varepsilon_j-\mu)\big(\langle\varphi_j,\eta\varphi_j\rangle-\gamma_j\big),
$$
and every term is $\ge0$: if $\varepsilon_j<\mu$ then $\gamma_j=2\ge\langle\varphi_j,\eta\varphi_j\rangle$, and if $\varepsilon_j>\mu$ then $\gamma_j=0$. The same holds for $w$, with $X_w(k;\eta)$ built from the eigendata $(\psi_j,\varepsilon'_j,\gamma'_j)$ of $\gamma'(k)$.

*Step 3: both excesses vanish.* Since both fillings equal $q'$,
$$
⨍X_v(k;\gamma'(k))\,dk+⨍X_w(k;\gamma(k))\,dk=\big[\mathcal E_v(\gamma')-\mathcal E_v(\gamma)\big]+\big[\mathcal E_w(\gamma)-\mathcal E_w(\gamma')\big]=\int_Q(v-w)(n_{\gamma'}-n_\gamma)=0 .
$$
Both integrands are nonnegative, so $X_w(k;\gamma(k))=0$ for almost every $k$, and every term of its expansion vanishes.

*Step 4: a common invariant subspace.* Fix such a $k$. If $\varepsilon'_j<\mu'$, then $\langle\psi_j,\gamma\psi_j\rangle=2$; since $2-\gamma\ge0$, this forces $\gamma\psi_j=2\psi_j$. If $\varepsilon'_j>\mu'$, then $\langle\psi_j,\gamma\psi_j\rangle=0$ forces $\gamma\psi_j=0$. Let $\mathcal S=\operatorname{ran}\gamma(k)=\operatorname{span}\{\varphi_j:\gamma_j>0\}$, which is finite-dimensional because only eigenvalues $\le\mu$ are occupied. Let $\mathcal W_<$ and $\mathcal W_\le$ be the spans of the $\psi_j$ with $\varepsilon'_j<\mu'$ and $\varepsilon'_j\le\mu'$ respectively. Then $\mathcal W_<\subset\mathcal S\subset\mathcal W_\le$. For $\varphi\in\mathcal S$,
$$
h_w(k)\varphi=\mu'\varphi+\sum_{\varepsilon'_j<\mu'}(\varepsilon'_j-\mu')\langle\psi_j,\varphi\rangle\psi_j\in\mathcal S .
$$
So $\mathcal S$ is invariant under $h_w(k)$, and also under $h_v(k)$, being spanned by its eigenvectors. Let $A$ be the Hermitian operator $(h_w(k)-h_v(k))|_{\mathcal S}$ on $\mathcal S$.

*Step 5: a finite matrix identity.* Every $\varphi\in\mathcal S$ is in the operator domains of both fibres. Subtracting the two weak equations tested with a smooth periodic $\psi$ gives $\int(w-v)\varphi\bar\psi=\langle\psi,A\varphi\rangle$. By Step 6, $\varphi$ is bounded, so $(w-v)\varphi\in L^1$, and
$$
(w-v)\varphi=A\varphi\quad\text{almost everywhere, for every }\varphi\in\mathcal S. \tag{3.12}
$$

*Step 6: an occupied orbital that does not vanish at a given point.* Eigenvectors of $h_v(k)$ with eigenvalue $\le\mu$ are continuous, with a sup bound uniform in $k$, since they are bounded in $H^2\subset C(Q)$ [PT, Lemma 5.1(3)], and their number is bounded uniformly in $k$ (Lemma 3.16). So $n_k=\sum_j\gamma_j(k)|\varphi_j(k)|^2$ is continuous and uniformly bounded. Fix $x_0\in Q$. For small $r$, $|B_r|^{-1}\int_{B_r(x_0)}n=⨍\big(|B_r|^{-1}\int_{B_r(x_0)}n_k\big)dk$. As $r\to0$ the left side tends to $n(x_0)>0$, and by dominated convergence the right side tends to $⨍n_k(x_0)\,dk$. So $n_k(x_0)>0$ on a set of $k$ of positive measure. Choose such a $k$ for which Steps 3–5 hold. Some $\varphi\in\mathcal S$ has $\varphi(x_0)\ne0$, hence $\varphi\ne0$ on a ball $U\ni x_0$.

*Step 7: local constancy.* Let $\chi_1,\dots,\chi_d$ be an orthonormal basis of $\mathcal S$ with $A\chi_i=\alpha_i\chi_i$; each $\chi_i$ is continuous. On $U$ the function $b=A\varphi/\varphi$ is continuous and, by (3.12), equals $w-v$ almost everywhere. By (3.12) again, $(b-\alpha_i)\chi_i=0$ almost everywhere on $U$, hence everywhere on $U$ by continuity. At each $x\in U$, $\varphi(x)\ne0$ and $\varphi$ is a combination of the $\chi_i$, so some $\chi_i(x)\ne0$ and $b(x)\in\{\alpha_1,\dots,\alpha_d\}$. A continuous function with finitely many values on the connected set $U$ is constant. So $w-v$ is almost everywhere equal to a constant $c(x_0)$ near every $x_0$.

*Step 8.* Two such balls that meet do so in a set of positive measure, so their constants agree. Hence $x_0\mapsto c(x_0)$ is locally constant, and constant on the connected torus $Q$. $\square$

The argument uses no unique continuation, no simplicity of eigenvalues and no gap at the Fermi level. Degenerate and partially filled levels at $\mu$ are allowed, and the Fermi levels $\mu,\mu'$ are not compared.

Lean: `fibre_ground_gap` (Ground.GroundBathtub); `ground_block_forcing` (Ground.GroundEnergy); `fibre_matrix_identity` (Ground.GaugeFibre); `eigen_coeff_uniform` (Ground.EigenRegularity); `local_const_of_matrix`, `ae_const_of_local` (Ground.GaugeGlue); `target_local_gauge_of_form_bounds` (Ground.GaugeLocal); `target_local_gauge_of_strict_form_bound` (Ground.ColdTorusGauge).

### 3.8 Proof of Theorem 3.1

Part 1 and part 2(a) are Proposition 3.6. Let $n$ be the density given there and apply Theorem 3.7 with $N=q$. This gives a real $v\in L^2$ and a ground occupation $\gamma$ of $v$ at Fermi level $0$ and filling $q$ with $n_\gamma=n$ and $v-\Delta n/(4n)\in L^3$, which is (b).

*(c) Coulomb remainder, weak $L^3$, Kato.* With (3.5) and $n\ge\min n>0$,
$$
v+V=\Big(v-\frac{\Delta n}{4n}\Big)+\frac{\Delta n+4Vn}{4n}\in L^3(Q).
$$
$V\in L^3_w$ [PT, Lemma 5.7]. Since $L^3\subset L^3_w$ and $|\{|f+g|>t\}|\le|\{|f|>t/2\}|+|\{|g|>t/2\}|$, $v=(v+V)-V\in L^3_w$. The same comparison of level sets gives the sharp tail $\lim_{t\to\infty}t^3|\{|v|>t\}|=\frac{4\pi}{3}\sum_aZ_a^3$: for $\epsilon\in(0,1)$ and $g=v+V\in L^3$, $\{|v|>t\}$ lies between $\{|V|>(1+\epsilon)t\}\setminus\{|g|>\epsilon t\}$ and $\{|V|>(1-\epsilon)t\}\cup\{|g|>\epsilon t\}$, $t^3|\{|g|>\epsilon t\}|\le\epsilon^{-3}\int_{\{|g|>\epsilon t\}}|g|^3\to0$, and $t^3|\{|V|>t\}|\to\frac{4\pi}3\sum_aZ_a^3$ because $V=Z_a|x-R_a|^{-1}+O(1)$ near each site. Finally $v\in L^2$ is Kato by [PT, Lemma 5.2]; directly, Cauchy–Schwarz gives $\int_{|y-x|<r}|v(y)|/|x-y|\,dy\le(4\pi r)^{1/2}\|v\|_{L^2(B(x,r))}$.

*(d) Forced filling and gauge uniqueness.* If $w$ has a ground occupation $\gamma'$ at level $\mu'$ and filling $q'$ with $n_{\gamma'}=n$, then by Tonelli
$$
q'=⨍\sum_j\gamma'_j(k)\,dk=\int_Qn_{\gamma'}=\int_Qn=q .
$$
If $w$ is moreover Kato, Theorem 3.17 (both fillings equal $q$) gives $w-v=$ const almost everywhere.

*(e) Strong exclusion.* Let $w\in L^3(Q)$ have a ground occupation with density $n$. Then $w\in L^2$ is Kato, so by (d) $w=v+c$ almost everywhere, and $v\in L^3$. Then $V=(v+V)-v\in L^3$. But on a small ball about a nucleus, $|V|\ge Z_a/(2|x-R_a|)$, and $\int_0^\delta r^{-3}r^2\,dr=\infty$, so $V\notin L^3$. This contradiction proves (e). $\square$

Part (e) can also be proved without gauge uniqueness, from the orbital identity of the competitor itself, as in [PT, Lemma 5.4 and Corollary 5.6] (the occupied bands of a ground occupation have energies at most the Fermi level, so the series there converge): a competitor in $L^3$ would give $\Delta n\in L^3$, hence $Vn\in L^3$, which is impossible at a nucleus because $n$ has a positive floor.

Lean: `coldCrystalBoundary_of_torus_form_bound`, `GroundOccupation.gauge_at_any_filling_of_strict_form_bound`, `GroundOccupation.no_strong_competitor_of_memLp_two` (Ground.ColdTorusBoundary); `coldCrystalBoundary_of_contact_cooling_ward` (Ground.ColdKatoBoundary); `GroundOccupation.filling_eq_of_density` (Ground.ColdCrystalBoundary); `ground_nuclear_remainder` (Ground.GroundWard); `nuclear_ground_weak_not_strong` (Ground.WeakCellL3Bridge); `kato_of_memLp` (KatoLp).

## 4. Contact: the reduction to a bad sequence

### Results of this section

- **Theorem 4.1** [CONTACT] (contact). For every point $x$ of the cell there are $b>0$ and $L_0$ such that $\rho_l(x)\ge b$ for every ground ensemble at every size $l\ge L_0$.
- **Lemma 4.2** (reduction). Contact at $x$ holds if and only if no ground sequence has $\rho_j(x)\to0$.
- **Lemma 4.3** (normal form of a bad sequence). A bad sequence has a subsequence whose densities converge uniformly to a continuous limit $n$ with $n(c)=0$, and its centre has a positive separation radius.

Used from other sections: the uniform $W^{2,2}$ bound on $\rho_l$ (Proposition 3.5(2)). Theorem 4.1 is proved in Section 10, from Proposition 6.1 [RETAINED] and the results of Sections 7–9.

### 4.1 Ground sequences

A *ground sequence* is a sequence of sizes $l_j\to\infty$ together with, for each $j$, a ground ensemble $\Gamma_j$ of $H_{l_j}$ (weights on ground states, invariant under primitive translations). We write $\rho_j=\rho_{l_j}$ for its folded density, $F_j$ for its tagged column and $N_j=ql_j^3$. A subsequence of a ground sequence is a ground sequence. The order of quantifiers in Theorem 4.1 is: the motif and the point $x$ are fixed; then $b$ and $L_0$; then $l\ge L_0$ and the ensemble. Nothing in $b$ or $L_0$ depends on the ensemble.

### 4.2 The reduction

**Lemma 4.2.** Fix $x\in Q$. Theorem 4.1 holds at $x$ if and only if there is no ground sequence with $\rho_j(x)\to0$.

*Proof.* If $b,L_0$ exist, then along any ground sequence $\rho_j(x)\ge b$ as soon as $l_j\ge L_0$, so $\rho_j(x)\not\to0$. Conversely, if no pair $(b,L_0)$ works, then for every $j$ there are $l_j\ge j$ and a ground ensemble $\Gamma_j$ of $H_{l_j}$ with $\rho_j(x)<1/(j+1)$. Since $\rho_j\ge0$, this is a ground sequence with $\rho_j(x)\to0$. $\square$

The constants in Theorem 4.1 depend on $x$. Section 3 uses Theorem 4.1 pointwise at each point (Proposition 3.6), so no compactness argument over $x$ is required.

Lean: `groundContactAt_iff`, `floors_of_contact` (Contact).

### 4.3 Normal form of a bad sequence

Fix $x\in Q$ and a ground sequence with $\rho_j(x)\to0$. Choose a physical lift $c\in\mathbb R^3$ of $x$; the charge $Z$ at $c$ is $Z_a$ if $c\in R_a+\Lambda$ and $0$ otherwise. All later constants may depend on $c$.

**Lemma 4.3.** After passing to a subsequence:

1. $l_j\ge2$ for all $j$, so $N_j\ge2$;
2. $\rho_j\to n$ uniformly on $Q$, where $n$ is continuous, $n\ge0$, $\int_Q n=q$, and $n(c)=0$;
3. there is $\varrho>0$ such that every nucleus other than $c$ lies at distance at least $\varrho$ from $c$.

*Proof.* (1) Discard finitely many terms. (2) By Proposition 3.5(2), the densities $\rho_j$ (for $l_j$ beyond its threshold) are bounded in $W^{2,2}(Q)$, which embeds compactly in $C(Q)$ in three dimensions. A subsequence converges uniformly to a continuous $n\ge0$ with $\int_Qn=\lim\int_Q\rho_j=q$, and $n(c)=\lim\rho_j(x)=0$. (3) The nuclei form a discrete set. $\square$

We call $\varrho$ the *separation radius* of $c$; the chart radius used in Section 5 is $\rho_c=\varrho/4$, so that $B(c,4\rho_c)$ contains no nucleus other than $c$.

Lean: `h2_uniform_subseq` (DensityMeasureLimit), `limit_zero_of_bad`, `GroundSequence.tail` (CFinalCoefficient), `exists_chartSeparated` (ChartCentre), `OneHoleCentre.of_chartSeparated` (OneHoleStatements).

### 4.4 Plan of the contradiction

Section 6 shows that a bad sequence in normal form carries, after a further subsequence, a degree $m\ge1$, a fixed mask scale $\delta$ and a harmonic index $a$ such that the masked degree-$m$ trace $z_j=b_\delta v_{j,m,a}$ of Section 5 stays bounded below, while every masked trace of lower degree tends to zero for every mask scale (Proposition 6.1). Section 10 shows that the same data force the retained trace at every nucleus $R\neq c$ to vanish in the limit, and then contradicts a lower bound for the total nuclear contact of the normalized vectors $z_j/\|z_j\|$. By Lemma 4.2 this proves Theorem 4.1.

Lean: `ground_contact` (GroundState), `cold_contact_from_inputs` (ContactFromInputs).


## 5. The one-hole column

This section studies the tagged column near a contact point $c$ when every spectator is kept a fixed distance away from $c$. The main object is the masked harmonic trace $z$: the value at the tag position $c$ of one angular component of the column, divided by the natural power of the radius. We show that $z$ is a bounded vector in the form domain of the frozen spectator Hamiltonian, that it is in fact in its operator domain with a bounded residual, that it carries bounded count and field moments, and that near every other nucleus it is $H^{7/4}$ in one spectator variable. All bounds are uniform in the supercell size $l$, the ground ensemble and the harmonic component.

### Results of this section

**Standing data and order of choices.** Fix the motif, a contact point $c$ with charge $Z\ge 0$, a chart radius $\rho_c>0$ such that $B(c,4\rho_c)$ contains no nucleus other than $c$, a mask width $\delta>0$ and a degree $k\in\mathbb N$; these determine the finite list of masks and weights of §5.2, with its smallest width $\delta_*$ and the observation radius $r_{\rm obs}$. Then fix the smear $\eta$ of Section 2.4, chosen after that list (and after the radius $r_0$ when Theorem 5.6 is applied). In every result below the radii, the constants $C$ and the size threshold $L_0$ are chosen after these data and before the supercell index $l\ge L_0$, the ground ensemble $\Gamma$ (a collection of weights on ground states of $H_l$, invariant under primitive translations) and the component $a\in\{1,\dots,2k+1\}$. Nothing depends on $l$, $\Gamma$ or $a$.

**Notation.** $K_1$ is the spectator Hilbert space of Section 2.3 (the $L^2$ space of the $N-1$ spectators, both spins, with the ensemble weights as a direct sum), and $F(x)\in K_1$ is the tagged column, $\|F(x)\|^2=\rho_l(x)$. Points near $c$ are written $c+x$, $r=|x|$. The mask $b_\delta$ is the one-hole mask of Section 2.4: a symmetric product of one-particle profiles, equal to $0$ if some spectator lies within $\delta$ of $c$ and to $1$ if all spectators lie outside $B(c,2\delta)$; it acts on $K_1$ as a multiplication operator with $0\le b_\delta\le 1$. For $Y=Y_{k,a}$ put

$$
f_k(t)=\int_{S^2}Y(\omega)\,F(c+t\omega)\,d\sigma(\omega),\qquad
U_k(X)=e^{\kappa_k|X|}\,|X|^{-k}f_k(|X|),\qquad X\in\mathbb R^{n_k},
$$

with $n_k=2k+3$ and $\kappa_k=Z/(k+1)$. $U_k$ is the lifted profile; it is radial. Theorem 5.1 shows that $b_\delta U_k$ has a continuous representative near $X=0$; the *masked trace* is its value at the origin,

$$
z=z_{k,a}=b_\delta U_k(0)\in K_1 .
$$

**Traces at other widths.** For a width $\sigma>0$ write $z_\sigma$ for the masked trace formed with the mask $b_\sigma$ in place of $b_\delta$. Theorem 5.1 holds at every fixed width, applied with $\sigma$ in place of $\delta$ (with the list of §5.2 and a smear for that width, Section 2.4); its size threshold depends on $\sigma$, so $z_\sigma$ is defined for $l$ at least the threshold $L_0(\sigma)$ of that application. We write
$$
b_\sigma v_{k,a}:=z_\sigma\qquad(l\ge L_0(\sigma)) ,
$$
and call these vectors the *masked free coefficients* of degree $k$ and component $a$; no vector $v_{k,a}$ is defined by itself. The notation is compatible with the masks: if $2\sigma'\le\sigma$, then $b_{\sigma'}=1$ wherever $b_\sigma\ne0$, so $b_\sigma U_k=b_\sigma b_{\sigma'}U_k$ and $z_\sigma=b_\sigma z_{\sigma'}$ (this is (5.9) in §5.8), that is, $b_\sigma(b_{\sigma'}v_{k,a})=b_\sigma v_{k,a}$. For each fixed finite set of widths these identities hold simultaneously once $l$ is at least the largest of their thresholds. By Corollary 5.2(2), $b_\sigma v_{k,a}=\lim_{t\to0}e^{\kappa_kt}t^{-k}b_\sigma f_k(t)$, the limit taken over almost every $t$. We write $v_{d,a}$ when the degree is called $d$. In particular $z=b_\delta v_{k,a}$.

$H^{\rm sp}_c$ is the spectator operator of Section 2.3: the Hamiltonian of the $N-1$ spectators in $Q_l$ (kinetic energy, their mutual repulsion, their attraction to all nuclei, their repulsion from one electron frozen at $c$), without the interaction of the frozen electron with the nuclei; it is defined also when $c$ is a nucleus. $E_0$ is the ground energy of $H_l$. Both act on $K_1$ fibrewise. $q_c$ is the closed quadratic form of $H^{\rm sp}_c-E_0$ restricted to spectator vectors with a hole $B(c,\delta)$, and $\mathcal Q_c$ its form domain. Lemma 5.8 shows $q_c\ge -C$; we write $\|w\|_{\mathcal Q}^2=q_c[w]+C_{\mathcal Q}\|w\|^2$ with a fixed $C_{\mathcal Q}$ making this $\ge\|w\|^2$.

Two spectator weights are used, the one-centre weights of Section 2.4. $\mathfrak S=1+\sum_is_l(y_i-c)$ is the count majorant; $s_l\ge C^{-1}$ on $B(0,4\rho_c)$, $|\nabla_Y\mathfrak S|^2\le C\mathfrak S$ and $N_{B(c,4\rho_c)}\le C\mathfrak S$. $\mathfrak M\ge1$ is the field amplitude: $\mathfrak M(Y)^2=1+\int_{B(c,r_{\rm obs})}|\nabla\Phi_Y|^2$, where $\Phi_Y=-\sum_iG^\eta_l(\cdot-y_i)+\sum_{P\ne c}Z_PG^\eta_l(\cdot-P)$, $G^\eta_l=G_l*\eta$, is the smeared electrostatic potential (smear $\eta$ of Section 2.4, radius $r_\eta$) of the spectators (charge $-1$) and of the nuclei $P$ of $Q_l$ other than $c$, the mean-zero kernel including the neutralizing background, and the observation radius is $r_{\rm obs}=\min(\delta_*/4,\rho_c)$ with $\delta_*$ the smallest mask width of §5.2, so that $4r_\eta\le r_{\rm obs}$. Omitting the two charges at $c$ (the nucleus and the frozen electron) changes the amplitude of Section 2.4 by a bounded factor. Every weight below is a product $W=\mathfrak M^p\mathfrak S^q$ with integers $p,q\ge0$; the finitely many pairs $(p,q)$ needed for a given $k$ are fixed with $k$.

**Theorem 5.1 (trace jet) [JET].** There are $r_1>0$, $C$ and $L_0$ such that for $l\ge L_0$, every $\Gamma$ and every $a$: there is a radial $J\in H^{k+4}(\mathbb R^{n_k};K_1)$ with $J=b_\delta U_k$ a.e. on $B(0,r_1)$, $\|J\|_{H^{k+4}}\le C$, and for every multi-index $|w|\le k+3$, $D^wJ(X)\in\mathcal Q_c$ for a.e. $X$ with $\int\|D^wJ\|_{\mathcal Q}^2\,dX\le C$. Moreover $J(0)=z$, so $\|z\|\le C$, $z\in\mathcal Q_c$ and $|q_c[z]|\le C$.

The consumers in Sections 6 and 10 use only the part of Theorem 5.1 of order $k+3$ (in $K_1$) and $k+2$ (in $\mathcal Q_c$), through Corollary 5.2. The order $k+4$ is used inside this section, for the residual (Theorem 5.3): bounded annular averages of $\Delta_X J$ near $X=0$ need $k+4>2+n_k/2$.

**Corollary 5.2 (trace asymptotics) [ASYM].** There are $t_0>0$, $C$, $C_H$ and $L_0$ such that, in addition to $\|z\|\le C$, $z\in\mathcal Q_c$, $|q_c[z]|\le C$:

1. $\|b_\delta U_k(X)-z\|\le C|X|^{3/2}$ for $|X|\le t_0$ (continuous representative);
2. for a.e. $0<t\le t_0$: $\|b_\delta f_k(t)-t^ke^{-\kappa_kt}z\|\le Ct^{k+3/2}$, and the same with $b_\delta$ replaced by the sharp mask $\mathbf 1\{\text{no spectator in }B(c,2\delta)\}$ on both sides;
3. for a.e. $0<t\le t_0$ the vector $d_t=t^{-k}e^{\kappa_kt}b_\delta f_k(t)-z$ lies in $\mathcal Q_c$ and $0\le q_c[d_t]+C_H\|d_t\|^2\le Ct$.

**Theorem 5.3 (residual) [RES].** There are $C$ and $L_0$ such that $z\in\operatorname{dom}H^{\rm sp}_c$ and $\|(H^{\rm sp}_c-E_0)z\|\le C$.

**Proposition 5.4 (moments of the trace) [MOM].** For every radius $r>0$ and integer $m$ there are $C$ and $L_0$ such that for every $y\in\mathbb R^3$
$$
\int(1+N_{B(y,r)})^{2m}\,|z|^2\le C,
$$
where $N_B$ is the number of spectators in $B$ (periodically identified) and $\int\cdot\,|z|^2$ is integration against the spectator law of $z$. With the smear $\eta$ of Section 2.4: for every radius $r>0$ and integer $m\ge1$ there are $C$ and $L_0$ such that for every $y$ the smeared field energy $\mathcal E_{y,r}$ of all charges (spectators, the electron frozen at $c$, and the nuclei; defined in §5.6) on $\overline B(y,r)$ satisfies $\int\mathcal E_{y,r}^m\,|z|^2\le C$.

**Proposition 5.5 (local budgets) [BUDGET].** Let $b_0\ge4r_\eta$, and let $u$ be any spectator vector with a hole $B(c,b_0)$ satisfying, with constants $C_0,C_{\rm res},C_{\rm fld},C_{\rm cnt}$: $\|u\|\le C_0$; $u\in\operatorname{dom}H^{\rm sp}_c$ with $\|(H^{\rm sp}_c-E_0)u\|\le C_{\rm res}$; and, for every $y$, the first field moment $\int\mathcal E_{y,b_0}|u|^2\le C_{\rm fld}$ and the fourth count moment $\int(1+N_{B(y,b_0)})^4|u|^2\le C_{\rm cnt}$. Then there are $C_{\rm bud}$ and $L_0$, depending only on these constants, $b_0$, the smear and the motif, such that for $l\ge L_0$ and every $D\ge0$:
$$
T_{B(c,2D)}[u]+\Big\langle \mathcal F_{2D+r_\eta}+\mathcal N_{2D+r_\eta}+\mathcal P_{2D}\Big\rangle_u\le C_{\rm bud}(1+D^3),
$$
and the restored field energy on $B(c,2D+r_\eta)$ and the count of $B(c,2D+r_\eta)$ have expectation at most $C_{\rm bud}(1+D^3)$. Here $T_O[u]=\sum_i\int\mathbf 1\{y_i\in O\}|\nabla_iu|^2$ is the local spectator kinetic energy, $\mathcal F_R$ the smeared electron field energy on $B(c,R)$, $\mathcal N_R(Y)=\int_{B(0,R)}N_{B(c+v,5r_\eta)}(Y)^2\,dv$, and $\mathcal P_R=\sum_{i<j:\,y_i\text{ or }y_j\in B(c,R)}w(y_i-y_j)$ with $w\ge0$ the short part of the smeared Coulomb kernel. By Theorem 5.3 and Proposition 5.4, $u=z$ satisfies all hypotheses when $4r_\eta\le b_0\le\delta$.

**Theorem 5.6 (nuclear chart regularity) [NUC].** Let $0<r_0$ with $2r_0\le\rho_c$, $2r_0$ at most the hole radius of $b_\delta$, and $2r_\eta\le r_0$. There are $K$ and $L_0$, independent of the nucleus, such that for every nucleus $R$ of the crystal: let $\chi_R=\chi(\cdot-R)$ be the translate of one fixed smooth cutoff $\chi$, equal to $1$ on $B(0,r_0)$ and supported in $B(0,2r_0)$, and let $\mathcal S z(y)=\sqrt{N-1}\,z(y,\cdot)$ be the single selection (one spectator placed at $y$, values in the $L^2$ space of the other $N-2$). Then
$$
\|\chi_R\,\mathcal Sz\|_{H^{7/4}(Q_l)}^2\le K,
\qquad
\int_{B(R,2r_0)}\Big(\big\|(1+N'_{B(R,2r_0)})^{1/2}\mathcal Sz(y)\big\|^2+\big\|(1+N'_{B(R,2r_0)})^{1/2}\nabla_y\mathcal Sz(y)\big\|^2\Big)dy\le K,
$$
where $N'$ counts the remaining $N-2$ spectators, and the $H^{7/4}$ norm is $\big(\sum_{\xi}(1+|\xi|^2)^{7/4}\|\hat g(\xi)\|^2\big)^{1/2}$, summed over $\xi\in(l\Lambda)^*$, with the physical normalization of $\hat g$ in §5.10. If $R=c$ both quantities vanish. The vector $z$ is antisymmetric in the spectators and vanishes when a spectator is in $B(c,2r_0)$. The $H^{7/4}$ bound is proved in §5.10 through a cubic bound on count shells, Proposition 5.20.

**Results used from elsewhere.** The section uses the setting of Section 2 and the standing facts of Section 2.7: (S1) self-adjointness of $H^{\rm sp}_c$ on the antisymmetric $H^2$ domain, with Coulomb terms that are $\Delta$-bounded with relative bound zero; (S2) the tagged equation (2.3), whose local form near $c$ is (5.2); (S3) the local count moments $\mathbb E_\Gamma e^{\lambda N_{B(y,r)}}\le C_{r,\lambda}$ of Proposition 3.5(1) and (6), uniform in $y$; (S4) the nuclear form bound: at tag positions near a point, the frozen form shifted by $-E_0$, plus the pole of that point, plus a count penalty, is nonnegative on all form vectors (Proposition 6.4 at that point); (S5) the smeared nuclear field is bounded; (S6) the Coulomb structure of $H_l$, with the kernel bounds (2.1) and the bounds on $V$ of Section 2.1. The only result of a later section used is Proposition 6.4, applied with $c$ replaced by a point $p$ and $\varrho$ by a radius $\varrho'$ such that $B(p,\varrho')$ contains no nucleus other than $p$; its proof (Lemmas 6.2–6.3) uses only Section 2 and this hypothesis. The section uses no tags of other sections; it exports [JET], [ASYM], [RES], [MOM], [BUDGET] and [NUC].

### 5.1 The frozen equation and its coefficients

**The tagged equation.** Write the potential of the nuclei on one electron at $c+x$, $|x|<4\rho_c$, as $-Z/|x|+\nu+V_{\rm reg}(x)$ with $\nu\in\mathbb R$ and $V_{\rm reg}$ smooth, $V_{\rm reg}(0)=0$; $|\nu|$ and the derivatives of $V_{\rm reg}$ on $B(0,2\rho_c)$ are bounded uniformly in $l$, since the periodic Coulomb kernel differs from $1/|x|$ by a function whose derivatives are bounded uniformly in $l$ near the origin. On spectator configurations $Y$ with no spectator in $B(c,\delta)$ and for $|x|<\min(\delta/2,\rho_c)$ put

$$
B(x,Y)=\sum_i\big[G_l(c+x-y_i)-G_l(c-y_i)\big]+V_{\rm reg}(x),\qquad
A_0=H^{\rm sp}_c-E_0+\nu,\qquad A_x=A_0+B(x). \tag{5.1}
$$

$A_0$ is a self-adjoint operator on $K_1$ that does not depend on $x$; all dependence on the tag position is in the multiplication operator $B(x)$. The ground-state equation $(H_l-E_0)\Psi=0$, tested against antisymmetrized products of a tag test $\varphi\in C_c^\infty(B(0,\min(\delta/2,\rho_c)))$ and a spectator test $\Theta$ in a core of $H^{\rm sp}_c$ vanishing when a spectator is in $B(c,\delta)$, gives the tagged weak equation (S2):

$$
\int\Big\langle\big(-\tfrac12\Delta\varphi-\tfrac{Z}{|x|}\varphi\big)\Theta+\varphi\,A_x\Theta,\;F(c+x)\Big\rangle\,dx=0. \tag{5.2}
$$

The width $\delta$ enters (5.1)–(5.2) only through the hole of the spectator tests and the bound on $|x|$, so (5.1)–(5.2) hold verbatim with $\delta$ replaced by any width $\sigma>0$, in particular by every width of the list of §5.2: on configurations with no spectator in $B(c,\sigma)$, for $|x|<\min(\sigma/2,\rho_c)$, and with spectator tests vanishing when a spectator is in $B(c,\sigma)$.

In this section the tag variable is the translated variable $x$, and $F$ near $c$ stands for $x\mapsto F(c+x)$; "$[-\tfrac12\Delta_x-Z/|x|+A_x]F=0$ on interior tests" means (5.2). Masks and weights are multiplication operators in the spectator variables; they commute with $B(x)$, with the tag variables and with angular projections, but not with the spectator kinetic energy in $A_0$.

**Lemma 5.7 (coefficients).** Let $r_{\rm obs}=\min(\delta_*/4,\rho_c)$ and $4r_\eta\le r_{\rm obs}$. There are constants $C_j$ such that for $|x|\le r_{\rm obs}/2$ and every $Y$ with no spectator in $B(c,\delta_*)$:

$$
B(0,Y)=0,\qquad |D_x^jB(x,Y)|\le C_j\,\mathfrak M(Y)\quad(j\ge1),\qquad\text{hence }|B(x,Y)|\le C_1|x|\,\mathfrak M(Y).
$$

Moreover $|\nabla_Y\mathfrak M|^2\le C\mathfrak S$, $|\nabla_Y\mathfrak S|^2\le C\mathfrak S$, and $|\nabla_YW|^2\le C_W\,W^2\mathfrak S$ for every weight $W=\mathfrak M^p\mathfrak S^q$.

*Proof.* Here $r_{\rm obs}+2r_\eta\le\tfrac32r_{\rm obs}<\delta_*$. The smeared kernel $G^\eta_l$ equals $G_l+c_\eta$ outside $B(0,r_\eta)$ (Section 2.4). Write $\Delta^{\rm inc}P(x)=P(c+x)-P(c)$. For $|x|<r_{\rm obs}$ and spectators outside $B(c,\delta_*)$, $\sum_iG_l(c+x-y_i)=\sum_iG^\eta_l(c+x-y_i)-(N-1)c_\eta$, and the constant cancels in $B$. The spectators carry charge $-1$ in $\Phi_Y$, so
$$
B(x,Y)=V_{\rm reg}(x)-\Delta^{\rm inc}\Phi_Y(x)+\Delta^{\rm inc}\Phi^{\rm nuc}(x),
$$
where $\Phi_Y$ is the potential in the definition of $\mathfrak M$ and $\Phi^{\rm nuc}=\sum_{P\ne c}Z_PG^\eta_l(\cdot-P)$ is the fixed smeared potential of the nuclei other than $c$, which is $\Lambda$-periodic up to the omitted charge at $c$ and smooth on $B(c,\rho_c)$ with derivatives bounded uniformly in $l$. On $B(c,r_{\rm obs})$ no smeared charge is present: smeared spectators lie outside $B(c,\delta_*-r_\eta)$, and smeared nuclei other than $c$ outside $B(c,4\rho_c-r_\eta)$. So $\Delta\Phi_Y$ is the constant background density there, bounded uniformly in $l$. Interior estimates for the Poisson equation give $|D^j\Phi_Y(c+x)|\le C_j(\|\nabla\Phi_Y\|_{L^2(B(c,r_{\rm obs}))}+1)$ for $j\ge1$ and $|x|\le r_{\rm obs}/2$; the nuclear and regular terms are fixed smooth functions. This gives the bounds on $B$. For the weights, $\partial_{y_i}\Phi_Y$ is minus the smeared potential gradient of one unit charge at $y_i$, whose gradient on $B(c,r_{\rm obs})$ is at most $C(1+|y_i-c|)^{-3}+Cl^{-3}$ (the second term is the periodic correction). Hence $|\partial_{y_i}\mathfrak M^2|\le C\mathfrak M\big((1+|y_i-c|)^{-3}+l^{-3}\big)$, so $|\partial_{y_i}\mathfrak M|^2\le C(1+|y_i-c|)^{-6}+Cl^{-6}$, and summing over the $N-1\le Cl^3$ spectators gives $|\nabla_Y\mathfrak M|^2\le C\mathfrak S$ by the lower bound on $s_l$. The bound for $\mathfrak S$ is $|\nabla s_l|^2\le Cs_l^2\le Cs_l$. The product rule and $\mathfrak M,\mathfrak S\ge1$ give the bound for $W$. $\square$

**Lemma 5.8 (insertion and the one-hole lower bound).** Fix $0<\beta<\beta'$ and a normalized radial smooth orbital $\phi$ supported in $B(c,\beta)$, with a fixed spin. For a spectator vector $u$ in the form domain with no spectator in $B(c,\beta')$, let $\Phi=\mathcal A(\phi\otimes u)$ be the antisymmetrized $N$-electron vector (componentwise in the tag spin and ensemble indices). Then $\|\Phi\|=\|u\|$ and

$$
\langle\Phi,(H_l-E_0)\Phi\rangle=\langle u,(H^{\rm sp}_c-E_0)u\rangle+\gamma_\phi\|u\|^2, \tag{5.3}
$$

with a constant $\gamma_\phi$ bounded uniformly in $l$ and $u$. In particular $\langle u,(H^{\rm sp}_c-E_0)u\rangle\ge-\gamma_\phi\|u\|^2$ for every such $u$, and $q_c$ is bounded below by a constant independent of $l$ and $\Gamma$.

*Proof.* The supports of $\phi$ and of the spectator orbitals are disjoint, so antisymmetrization is isometric and creates no exchange term in the kinetic energy or in the (multiplicative) Coulomb energy. The kinetic energy of $\Phi$ is $\tfrac12\|\nabla\phi\|^2\|u\|^2$ plus that of $u$. For a spectator at $y\notin B(c,\beta')$ the function $x\mapsto G_l(x-y)$ satisfies $\Delta_xG_l=4\pi/|Q_l|$ on $B(c,\beta)$, so its average against the radial density $|\phi|^2$ equals $G_l(c-y)+\tfrac{2\pi}{3|Q_l|}m_2(\phi)$, with $m_2(\phi)=\int|x-c|^2|\phi|^2$. Summing over the $N-1$ spectators, their interaction with the inserted electron equals their interaction with an electron frozen at $c$ (which is in $H^{\rm sp}_c$) plus $(N-1)\tfrac{2\pi}{3|Q_l|}m_2(\phi)$. The interaction of the inserted electron with the nuclei is not part of $H^{\rm sp}_c$; it enters once, as $-\int V|\phi|^2$. Hence (5.3) holds with
$$
\gamma_\phi=\tfrac12\|\nabla\phi\|^2+(N-1)\tfrac{2\pi}{3|Q_l|}m_2(\phi)-\int V|\phi|^2,
$$
which is bounded uniformly in $l$ because $(N-1)/|Q_l|\le q/|Q|$, $V$ is the fixed periodic potential of Section 2.1, independent of $l$ and locally integrable, and $\phi$ is fixed and bounded. The lower bound follows from $H_l\ge E_0$. $\square$

**Lemma 5.9 (field and count moments of the chart column).** For every width $\sigma\ge\delta_*$ (in particular every width of the list of §5.2), every $p\ge1$, $m\ge0$ and $r<\min(r_{\rm obs},\sigma)/2$ there is $C$ such that

$$
\int_{B(0,r)}\big\|\mathfrak M^{p}\mathfrak S^{m}\,b_\sigma F(c+x)\big\|^2\,dx\le C .
$$

The same holds with $\mathfrak M$, $\mathfrak S$ computed at any observation centre within $r_{\rm obs}$ of $c$.

*Proof.* (a) *Reduction to the full ground law.* $\int_{B(0,r)}\|Wb_\sigma F(c+x)\|^2dx$ is the expectation under the $N$-electron ground law of $\sum_i\mathbf 1\{x_i\in B(c,r)\}W(X_{-i})^2b_\sigma(X_{-i})^2$, where $X_{-i}$ are the other electrons. Since $r<\sigma$, $b_\sigma(X_{-i})\ne0$ forces $x_i$ to be the only electron in $B(c,r)$, so at most one term is nonzero. $\mathfrak M(X_{-i})$ differs from the amplitude $\mathfrak M_{\rm full}$ computed with all electrons and all nuclei by the fields of at most two smeared charges (the electron $i$, and the nucleus at $c$ when $c$ is a nucleus), whose energy on $B(c,r_{\rm obs})$ is bounded. Hence the left side is at most $C\,\mathbb E_\Gamma[\mathfrak M_{\rm full}^{2p}\mathfrak S_{\rm full}^{2m}]$, and by Hölder it suffices to bound $\mathbb E_\Gamma\mathfrak S_{\rm full}^{q}$ and $\mathbb E_\Gamma\int_{B(c,r_{\rm obs})}|\mathcal E|^{q}$ for every $q\ge1$, where $\mathcal E$ is the smeared electric field of all charges. For $\mathfrak S$ this is (S3) with Jensen's inequality over the summable weights $a_\gamma=\sup_{\gamma+\bar Q_0}s_l$, $\gamma\in\Lambda/l\Lambda$, where $\bar Q_0$ is a closed primitive cell of $\Lambda$, so that the patches $\gamma+\bar Q_0$ cover $Q_l$ and $\mathfrak S\le1+\sum_\gamma a_\gamma N_{c+\gamma+\bar Q_0}$ (Section 2.4). The nuclear contribution to $\mathcal E$ is bounded (S5). Let $\Phi_e=-\sum_jG^\eta_l(\cdot-x_j)$ be the smeared potential of the electrons, so that $\Delta\Phi_e=4\pi(\rho-\bar\rho)$ with $\rho=\sum_j\eta(\cdot-x_j)$ and $\bar\rho=N/|Q_l|$, and put $u=\Phi_e/(4\pi)$ and $\mathcal E_e=\nabla u$. Then $\Delta u=\rho-\bar\rho$, and $\mathcal E_e$ is $-1/(4\pi)$ times the smeared field of the electrons, so it remains to bound the moments of $\mathcal E_e$. Since $1+|\mathcal E_e|^p$ dominates every lower power, it suffices to prove
$$
\int_{B(y,r)}\mathbb E_\Gamma|\mathcal E_e|^p\le C_{p,r}\qquad\text{for every even }p\ge4,\text{ every fixed }r\text{ and every }y .
$$
Fix such $p$.

(b) *A pointwise inequality.* For one configuration put $w=|\mathcal E_e|^p$ (a polynomial in $\mathcal E_e$, since $p$ is even), $\mathcal H=D\mathcal E_e$, $A=w|\mathcal H|^2+p|\mathcal E_e|^{p-2}|\mathcal H^T\mathcal E_e|^2$ and $D=\operatorname{div}(w\mathcal E_e)$. Two integrations by parts on the torus and $\Delta\mathcal E_e=\nabla\rho$ give $\int A=\int\rho D$; Cauchy–Schwarz gives $D^2\le(3+p)wA$; and $\operatorname{div}\mathcal E_e=\rho-\bar\rho$ gives $\bar\rho^2w\le2\rho^2w+6A$. Combining, $\bar\rho^2\int|\mathcal E_e|^p\le C_p\int\rho^2|\mathcal E_e|^p$. Since $\bar\rho=q/|Q|$ is fixed, the field moment is controlled by its moment on occupied regions.

(c) *Occupied moment.* Fix an observation point $x\in Q_l$ and a Cartesian component $j$.

*A signed receiver bound.* By compactness there are finitely many points $p_1,\dots,p_M$ and radii $\varrho_1,\dots,\varrho_M$ such that $B(p_m,\varrho_m)$ contains no nucleus other than $p_m$ and the balls $B(p_m,\varrho_m/24)$ and their $\Lambda$-translates cover $\mathbb R^3$. Fix $R\ge6r_\eta+3\max_m\varrho_m$, write $N_x=N_{B(x,R)}$, and let $\mathcal P_x$ be the set of nuclei in $B(x,R)$; their number and charges are bounded by a constant. For a tag position $t\in B(x,6r_\eta)$ that is not a nucleus and a form vector $v$ put
$$
W_t[v]=\langle v,(H_t-E_0)v\rangle+\sum_{P\in\mathcal P_x}\frac{Z_P}{|t-P|}\|v\|^2+C_\star\big\langle v,(1+N_x)^2v\big\rangle ,
$$
with $C_\star$ the largest of the count constants $D_m/\varrho_m^2$ of (S4) at the points $p_m$. For $l\ge L_0$, (S4) at the translate $p$ of some $p_m$ with $0<|t-p|<\varrho_m/24$ gives $W_t[v]\ge0$ for every form vector $v$ and every such $t$ outside the discrete set of translates of the $p_m$: the pole of $p$ is one of the poles of $W_t$ (or $Z_p=0$), the other poles are nonnegative, and $B(p,2\varrho_m)\subset B(x,R)$.

Only the potential $U(t;Y)=\sum_iG_l(t-y_i)-V(t)$ of the frozen electron depends on $t$. Let $a$ be a smooth radial probability density supported in $B(0,4r_\eta)$ with $a\ge c_a>0$ on $B(0,3r_\eta)$, and let $z'\in B(x,2r_\eta)$ not be a nucleus. On $B(z',4r_\eta)$ each $G_l(\cdot-q)$ is $|\cdot-q|^{-1}$ (if $q$ lies in the ball) plus a function with constant Laplacian $4\pi/|Q_l|$. A radial probability average about $z'$ therefore reproduces harmonic functions, adds $\beta_am_2(a)$, $\beta_a=2\pi/(3|Q_l|)$, $m_2(a)=\int|y|^2a(y)\,dy$, for each unit charge, and replaces $|z'-q|^{-1}$ by $|z'-q|^{-1}-K_a(z'-q)$ with $K_a=|\cdot|^{-1}-a*|\cdot|^{-1}\ge0$ (Newton's theorem). The added poles of the nuclei in $\mathcal P_x$ average to $Z_P(|z'-P|^{-1}-K_a(z'-P))$, which cancels the $K_a$ terms of these nuclei, and neutrality ($N-1$ spectators against the nuclear charge $N$) leaves the background coefficient $-1$. Hence, by Fubini,
$$
\int a(t-z')\,W_t[v]\,dt=W_{z'}[v]-\Big\langle v,\sum_iK_a(z'-y_i)v\Big\rangle-\beta_am_2(a)\|v\|^2\le W_{z'}[v] .
$$
The derivative $\partial_j\eta(x-\cdot)$ is supported in $B(x,r_\eta)\subset B(z',3r_\eta)$, so $|\partial_j\eta(x-t)|\le Ca(t-z')$, and $W_t[v]\ge0$ for almost every $t$ in the support. Therefore
$$
\Big|\int\partial_j\eta(x-t)\,W_t[v]\,dt\Big|\le C\int a(t-z')\,W_t[v]\,dt\le C\,W_{z'}[v] .
$$
The integral of $\partial_j\eta(x-t)$ over $t$ vanishes, so the terms of $W_t$ that do not depend on $t$ drop out, and $\int\partial_j\eta(x-t)G_l(t-y)\,dt=\partial_jG^\eta_l(x-y)$. The left side is therefore $\big|\langle v,(f_j+g_j)v\rangle\big|$ with
$$
f_j(x;Y)=\sum_i\partial_jG^\eta_l(x-y_i),\qquad g_j(x)=-\partial_j(\eta*V)(x)+\sum_{P\in\mathcal P_x}Z_P\,\partial_j\big(\eta*|\cdot|^{-1}\big)(x-P),
$$
and $|g_j|\le C$ by (S5) and $|\nabla(\eta*|\cdot|^{-1})|\le C$. So for every $x$, every $z'\in B(x,2r_\eta)$ that is not a nucleus and every form vector $v$ we obtain the *signed receiver bound*
$$
\big|\langle v,f_j(x)\,v\rangle\big|\le C\big(W_{z'}[v]+\|v\|^2\big),
$$
with $C$ and $L_0$ independent of $x$, $l$ and $\Gamma$. The function $f_j(x;\cdot)$ is $-4\pi$ times the $j$-th component of the contribution of the spectators to $\mathcal E_e(x)$.

*Application to the column.* Let $\chi$ be a smooth radial cutoff equal to $1$ on $B(x,r_\eta)$, supported in $B(x,2r_\eta)$, with $|\nabla\chi|\le C/r_\eta$. Put $B(Y)=1+\sum_i\eta(x-y_i)$, $f=f_j(x;Y)$, $g_+(s)=s_+^{(p-1)/2}$, $g_-(s)=g_+(-s)$, $b_\pm=B\,g_\pm(f)$ and $v_\pm(z')=\chi(z')\,b_\pm F(z')$. The functions $g_\pm$ are $C^1$ because $(p-1)/2\ge\tfrac32$, and $B$, $f$ are smooth, bounded at fixed $l$ and symmetric in the spectators, so $v_\pm(z')$ is an antisymmetric form vector for almost every $z'$. Since $s\,(g_+(s)^2-g_-(s)^2)=|s|^p$, the signed receiver bound gives
$$
\int\chi^2\big\langle F,B^2|f|^pF\big\rangle\,dz'=\int\big(\langle v_+,fv_+\rangle-\langle v_-,fv_-\rangle\big)\,dz'\le C\sum_\pm\int\big(W_{z'}[v_\pm(z')]+\|v_\pm(z')\|^2\big)\,dz' .
$$
The multiplier $\chi(x_1)\,b_\pm(X_{-1})$ is bounded, Lipschitz and symmetric in the spectators. The IMS identity for the eigenvectors $\Psi_n$ of $H_l$ with this multiplier, computed in labelled coordinates, where $H_l\Psi_n=E_0\Psi_n$ is an identity of functions, and summed over the ensemble with the factor $N$, reads, with $H_l=-\tfrac12\Delta_{z'}+H_{z'}$,
$$
\tfrac12\int\|\nabla_{z'}v_\pm\|^2dz'+\int\big\langle v_\pm,(H_{z'}-E_0)v_\pm\big\rangle\,dz'=\tfrac12\int\Big(|\nabla\chi|^2\big\langle F,b_\pm^2F\big\rangle+\chi^2\big\langle F,|\nabla_Yb_\pm|^2F\big\rangle\Big)dz' .
$$
Hence $\int W_{z'}[v_\pm]\,dz'$ equals the right side, minus $\tfrac12\int\|\nabla_{z'}v_\pm\|^2$, plus the pole terms $\sum_PZ_P\int\|v_\pm\|^2/|z'-P|$, plus $C_\star\int\langle v_\pm,(1+N_x)^2v_\pm\rangle$. By Hardy's inequality in three dimensions and Cauchy–Schwarz, $Z_P\int\|v\|^2/|z'-P|\le2Z_P\|v\|\,\|\nabla_{z'}v\|$ in $L^2(dz';K_1)$; summed over the boundedly many poles, the pole terms are at most $\tfrac12\int\|\nabla_{z'}v_\pm\|^2+C\int\|v_\pm\|^2$. The count term is kept. Now $B\le C(1+N_x)$, $|\nabla_YB|^2\le CN_x$, $g_\pm(f)^2\le|f|^{p-1}$, $g_\pm'(f)^2\le C|f|^{p-3}$, and $|\nabla_Yf|^2\le C(1+T_x)$ with $T_x=\sum_i(1+|y_i-x|)^{-6}$, because the second derivatives of $G^\eta_l$ at $u$ are at most $C\big((1+|u|)^{-3}+l^{-3}\big)$ and $Nl^{-6}\le C$. So $b_\pm^2+|\nabla_Yb_\pm|^2\le C(1+N_x)^2(1+T_x)(1+|f|^{p-1})$, and
$$
\int\chi^2\big\langle F,B^2|f|^pF\big\rangle\,dz'\le C\int_{B(x,2r_\eta)}\big\langle F,(1+N_x)^4(1+T_x)(1+|f|^{p-1})F\big\rangle\,dz' .
$$

*Density comparison.* With $B_i=1+\sum_{k\ne i}\eta(x-x_k)$: if $\eta(x-x_i)\ne0$, then $\chi(x_i)=1$ and $\rho(x)\le\|\eta\|_\infty+B_i\le CB_i$, so $\rho(x)^2=\sum_i\eta(x-x_i)\rho(x)\le C\sum_i\chi(x_i)^2B_i^2$. The contribution of electron $i$ to $\mathcal E_e(x)$ is bounded, so $|\mathcal E_e(x)|^p\le C\big(1+\sum_j|f_j(x;X_{-i})|^p\big)$. By (2.2), applied to the symmetric spectator functions $B^2|f_j|^p$ (by monotone convergence), and the last display for each $j$,
$$
\mathbb E\big[\rho(x)^2|\mathcal E_e(x)|^p\big]\le C\,\mathbb E\Big[\sum_i\chi(x_i)^2B_i^2\Big]+C\,\mathbb E\big[(1+N_x)^5(1+T_x)(1+|\mathcal E_e(x)|^{p-1})\big] :
$$
by (2.2) again, at most $N_x$ electrons lie in $B(x,2r_\eta)$, and removing one electron does not increase $N_x$ or $T_x$ and changes $f_j$ by $O(1)$. Young's inequality with exponents $p$ and $p/(p-1)$ bounds the right side by $\epsilon\,\mathbb E|\mathcal E_e(x)|^p+C_\epsilon\,\mathbb E\big[(1+N_x)^{5p}(1+T_x)^p\big]$. By (S3), $\mathbb E(1+N_x)^m\le C_m$; and $T_x\le C\sum_{\gamma\in\Lambda/l\Lambda}(1+|\gamma|)^{-6}N_{x+\gamma+\bar Q_0}$ with summable weights, so Jensen's inequality and (S3) bound $\mathbb ET_x^m$. Hence
$$
\mathbb E\big[\rho(x)^2|\mathcal E_e(x)|^p\big]\le\epsilon\,\mathbb E|\mathcal E_e(x)|^p+C_\epsilon ,
$$
uniformly in $x$, $l\ge L_0$ and $\Gamma$.

(d) *Absorption.* Take the expectation of (b), insert (c) at every $x$ with $\epsilon=\bar\rho^2/(2C_p)$, and absorb; the absorbed term is finite at fixed $l$, since the smeared field of finitely many charges is bounded. This bounds $|Q_l|^{-1}\int_{Q_l}\mathbb E|\mathcal E_e|^p$. The function $x\mapsto\mathbb E|\mathcal E_e(x)|^p$ is $\Lambda$-periodic, because $\Gamma$ is invariant under primitive translations, so $\int_{B(y,r)}\mathbb E|\mathcal E_e|^p\le C_{p,r}$ for every $y$. $\square$

Lean: Lemma 5.7 is `oneHoleIncrementRep_le` (OneHoleJetIncrementBound) with the field-jet bounds it uses; Lemma 5.8 is `Transport.oneHoleLowerAt_physical` (TransportHoleLower); Lemma 5.9 is `oneHole_chart_weighted_mass` (OneHoleChartWeightedMass), with the bulk moment in the OneHoleP4\* and OneHoleEvenMoment\* modules and the chart transfer in OneHoleFieldChart. The signed receiver bound is `signedReceiver_fullElectronField_le` (OneHoleSignedReceiverField), obtained from `derivativeReceiverPacket_field_le` (OneHoleDerivativeReceiverPacket) and `signedReceiverPacket_tagPairing_le` (OneHoleSignedReceiverPacket) by the same positive domination of a derivative packet by a radial one; the Lean form is stated for the full electronic field including the frozen electron, which differs from $f_j$ by the bounded field of one smeared charge, with the nuclear poles periodized and truncated at a fixed radius. The half-line selectors are `evenMomentSelector_signed` (OneHoleEvenMomentGate), with $p=2n+4$.

### 5.2 Three-dimensional estimates near the contact point

**Masks and weights.** The estimates of §§5.2–5.5 are proved for finitely many masks and weights, fixed with $\delta$ and $k$ before $l$. A *pair* is a mask $b_\sigma$ with $\sigma=\delta2^{-i}$, $i\ge0$, and a weight $W=\mathfrak M^p\mathfrak S^q$ with integers $p,q\ge0$. The required outputs are Theorem 5.13(b) with $W=1$ and Lemma 5.9, at the widths $\delta,\delta/4,\delta/8,\delta/16,\delta/64$ (used in §5.5 and §5.8). The bounds are proved in finitely many steps: Lemma 5.10, Lemma 5.12, the three-dimensional coordinate product estimates of §5.4 order by order, and the induction of Theorem 5.13 on $s=0,\dots,k+2$. Each step proves its bound for a pair $(b_\sigma,W)$ from bounds of earlier steps for pairs $(b_{\sigma'},W\mathfrak M^{a}\mathfrak S^{a'})$ with $\sigma'\in\{\sigma,\sigma/4\}$ and $a,a'\in\{0,1\}$ (half-integer powers are dominated by integer ones, since $\mathfrak M,\mathfrak S\ge1$), and Lemma 5.10 uses Lemma 5.9 for such pairs. Starting from the outputs and going backwards through the steps, assign to each step the pairs that the later steps require of it. The number of steps depends only on $k$, so this gives a finite list: widths $\delta2^{-i}$, $0\le i\le I(k)$, and finitely many weights. Put $\delta_*=\delta2^{-I(k)}$ and $r_{\rm obs}=\min(\delta_*/4,\rho_c)$. The smear of Section 2.4 satisfies $16r_\eta\le\min(\delta_*,4\rho_c)$, so $4r_\eta\le r_{\rm obs}$, and Lemmas 5.7 and 5.9 apply to every pair of the list. Each estimate below is asserted only for the pairs assigned to its step, and "every mask and weight of the list" in a statement means these pairs; the constants may depend on them. We say $b'$ *encloses* $b$ if $b'=1$ on a neighbourhood of the support of $b$; $b_{\delta2^{-i-2}}$ encloses $b_{\delta2^{-i}}$ (the adjacent mask $b_{\delta2^{-i-1}}$ equals $1$ on the support of $b_{\delta2^{-i}}$, but not on a neighbourhood of it). When a proof for $b_\sigma$ uses "an enclosing mask", it means $b_{\sigma/4}$. For a mask with a smaller hole, $\mathcal Q_c$ and $\|\cdot\|_{\mathcal Q}$ are defined in the same way with that hole; Lemma 5.8 applies with any fixed hole. Tag cutoffs $\chi(x)$ are smooth, radial, equal to $1$ near $0$, and nested in the same way; terms in which a derivative falls on $\chi$ live on a fixed annulus and are bounded by the estimate of the preceding step on a larger ball. We do not repeat these remarks.

All derivative estimates below are first proved for difference quotients in the tag variable, which act on (5.2) without changing the spectator tests, and then passed to the limit; at fixed $l$ the column is in $H^1_{\rm loc}$ and the masked column is in the form domain, so the tested identities make sense. We say this once.

**Lemma 5.10 (weighted energy).** For every mask $b$ and weight $W$ of the list there are $r_2>0$ and $C$ such that
$$
\|bWF\|_{H^1(B(0,r_2);K_1)}+\|bWF\|_{L^2(B(0,r_2);\mathcal Q_c)}\le C .
$$

*Proof.* Let $\theta=\chi(x)b(Y)W(Y)$. Testing (5.2) with $\theta^2F$ and using the IMS identity in both the tag and the spectator variables,
$$
\tfrac12\|\nabla_x(\theta F)\|^2+\int\langle\theta F,A_0\theta F\rangle
=\int\tfrac{Z}{|x|}\|\theta F\|^2-\int\langle\theta F,B\,\theta F\rangle+\tfrac12\int\big\langle F,\big(|\nabla_x\chi|^2b^2W^2+\chi^2|\nabla_Y(bW)|^2\big)F\big\rangle .
$$
By Lemma 5.8, $\langle w,A_0w\rangle\ge\|w\|_{\mathcal Q}^2-C\|w\|^2$ on vectors with a hole. Hardy's inequality in three dimensions, $\int|w|^2/|x|\le\epsilon\|\nabla w\|^2+C_\epsilon\|w\|^2$, absorbs the pole. By Lemma 5.7, $|\langle\theta F,B\theta F\rangle|\le C\|\theta\mathfrak M^{1/2}F\|^2$, and $|\nabla_Y(bW)|^2\le C\,b'^2W^2\mathfrak S$ with $b'$ enclosing $b$. All remaining terms are weighted masses $\int_{B(0,2r_2)}\|b'W'F\|^2$ with $W'\in\{W,W\mathfrak M^{1/2},W\mathfrak S^{1/2}\}$, bounded by Lemma 5.9 (half-integer powers are dominated by integer ones). $\square$

Lean: Lemma 5.10 is the base energy of the OneHoleJetLiftTwo, OneHoleJetLiftGate, OneHoleJetLiftMass and OneHoleJetLiftMoments modules.

### 5.3 The partial-wave lift

**Lemma 5.11 (Friedrichs lift).** Let $m\ge1$, $\ell\ge0$, let $P$ be a real homogeneous harmonic polynomial of degree $\ell$ on $\mathbb R^m$, normalized by $\int_{S^{m-1}}P^2=1$, and let $H$ be a Hilbert space. For $G(x)=P(x)\phi(|x|)$ with $\phi:(0,\infty)\to H$ put $\mathcal T G(X)=\phi(|X|)$, a radial function on $\mathbb R^{m+2\ell}$. Then, with $\sigma=|S^{m+2\ell-1}|$,
$$
\|\mathcal TG\|_{L^2}^2=\sigma\|G\|_{L^2}^2,\qquad\|\nabla\mathcal TG\|_{L^2}^2=\sigma\|\nabla G\|_{L^2}^2,\qquad\Delta_{m+2\ell}\mathcal TG=\mathcal T(\Delta_mG).
$$
So $\sigma^{-1/2}\mathcal T$ is an isometry for the $L^2$ and $H^1$ norms. Consequently $\mathcal T$ is an isomorphism, with constants depending only on $m,\ell,s$, from the degree-$P$ sector of $H^s(\mathbb R^m;H)$ onto the radial part of $H^s(\mathbb R^{m+2\ell};H)$, for every integer $s\ge0$.

*Proof.* Write $t=|x|$. The first identity is $\int|P\phi|^2dx=\int|\phi|^2t^{2\ell}t^{m-1}dt$. For the second, $|\nabla(P\phi)|^2$ integrates over spheres to $t^{2\ell}|\phi'|^2+\ell(2\ell+m-2)t^{2\ell-2}|\phi|^2+2\ell t^{2\ell-1}\operatorname{Re}\langle\phi,\phi'\rangle$ times $t^{m-1}$: on the unit sphere $|\nabla P|^2=(\partial_rP)^2+|\nabla_SP|^2$, where $\partial_rP=\ell P$ (from $x\cdot\nabla P=\ell P$) contributes $\ell^2$ and $|\nabla_SP|^2$ integrates to $\ell(\ell+m-2)$; the last term integrates by parts to $-\ell(2\ell+m-2)\int t^{2\ell+m-3}|\phi|^2dt$, and the sum is $\int|\phi'|^2t^{2\ell+m-1}dt$. The third identity is $\Delta(P\phi)=P(\phi''+\tfrac{m-1+2\ell}{t}\phi')$, which uses $\Delta P=0$ and $x\cdot\nabla P=\ell P$. Smooth compactly supported functions of the form $P\phi$ correspond to smooth radial functions, so the identities extend by closure; the $H^s$ statement follows for even $s$ from the Laplacian identity and the $L^2$ identity, and for odd $s$ by interpolation. $\square$

With $m=3$, $\ell=k$, $P=|x|^kY_{k,a}(x/|x|)$, the map $\mathcal T$ sends the degree-$(k,a)$ component of a function on $\mathbb R^3$ to a radial function on $\mathbb R^{n_k}$, and $U_k=e^{\kappa_k|X|}\,\mathcal T(P_{k,a}F)$ up to the constant normalization of $Y$.

**Lemma 5.12 (lifted equation).** On $B(0,r_2)\subset\mathbb R^{n_k}$, $U_k$ satisfies, against tests $\varphi(X)\Theta$ with $\varphi\in C_c^\infty(B(0,r_2))$ and $\Theta$ an interior spectator test,
$$
\big[-\tfrac12\Delta_X+\kappa_k\,\partial_t+A_0-\tfrac12\kappa_k^2\big]U_k=g_k,\qquad
g_k(X)=-e^{\kappa_kt}t^{-k}\int_{S^2}Y(\omega)\,B(t\omega)F(c+t\omega)\,d\sigma(\omega), \tag{5.4}
$$
where $t=|X|$ and $\partial_t=\frac X{|X|}\cdot\nabla_X$. For every mask and weight of the list there is $r_2'\in(0,r_2)$ with $\|bWU_k\|_{H^1(B(0,r_2');K_1)}+\|bWU_k\|_{L^2(B(0,r_2');\mathcal Q_c)}\le C$.

*Proof.* For radial $\varphi=\psi(|X|)$ use in (5.2) the tag test $|x|^kY(x/|x|)e^{\kappa_k|x|}\psi(|x|)$; it lies in $H^2$ with compact support, but it is not smooth at $0$ when $\kappa_k\ne0$. Mollifications converge to it in $H^2$, hence uniformly, and after division by $|x|$ in $L^2$ by Hardy's inequality; at fixed $l$ the terms of (5.2) are continuous for these convergences, so (5.2) holds for this test, with $\Delta$ its weak Laplacian. Write $P(x)=|x|^kY(x/|x|)$, $t=|x|$ and $\kappa=\kappa_k$. For $x\ne0$, $\Delta(P\,h(t))=P\,(h''+\tfrac{2k+2}th')$, because $\Delta P=0$ and $x\cdot\nabla P=kP$; with $h=e^{\kappa t}\psi$ and $n_k-1=2k+2$ this gives
$$
e^{-\kappa t}\big(-\tfrac12\Delta-\tfrac Zt\big)\big(Pe^{\kappa t}\psi\big)=P\Big[-\tfrac12\big(\psi''+\tfrac{n_k-1}t\psi'\big)-\kappa\psi'-\tfrac{\kappa(n_k-1)}t\psi-\tfrac12\kappa^2\psi\Big]+\frac{\kappa(k+1)-Z}{t}\,P\psi .
$$
The pole vanishes exactly when $\kappa=Z/(k+1)$. Read on $\mathbb R^{n_k}$ with $t=|X|$, the bracket is $L^*\psi$, where $L^*=-\tfrac12\Delta_X-\kappa\partial_t-\kappa\tfrac{n_k-1}{|X|}-\tfrac12\kappa^2$ is the formal adjoint of $L=-\tfrac12\Delta_X+\kappa\partial_t-\tfrac12\kappa^2$, because $\operatorname{div}(X/|X|)=(n_k-1)/|X|$. In (5.2) the angular integral of $Y(\omega)F(c+t\omega)$ is $f_k(t)=t^ke^{-\kappa t}U_k$, that of $Y(\omega)B(t\omega)F(c+t\omega)$ is $-t^ke^{-\kappa t}g_k$, and $t^2\cdot t^k\cdot t^k=t^{n_k-1}$. So (5.2) for this test is $|S^{n_k-1}|^{-1}$ times
$$
\int_{\mathbb R^{n_k}}\Big(\big\langle(L^*\psi)\,\Theta+\psi\,A_0\Theta,\;U_k\big\rangle-\big\langle\psi\,\Theta,\;g_k\big\rangle\Big)\,dX=0 ,
$$
which is the weak form of (5.4) for the test $\psi(|X|)\Theta$. The computation is on the test side, pointwise for $x\ne0$, and the weak Laplacian of the test is its pointwise Laplacian off $0$; so no integration by parts at $X=0$ enters and no term at $X=0$ arises. For nonradial $\varphi$, the identity for $\varphi$ and for its average over rotations coincide, because $U_k$ is radial and the operator is rotation invariant. For the energy bound let $\chi$ be a radial cutoff equal to $1$ on $B(0,r_2')$ and supported in $B(0,r_2)$. Lemma 5.10 bounds $bW\chi F$ in $H^1(\mathbb R^3;K_1)$ and in $L^2(\mathbb R^3;\mathcal Q_c)$; projection on one harmonic is a contraction for these norms and commutes with $\chi$, masks and weights; by Lemma 5.11, $\sigma^{-1/2}\mathcal T$ carries the projection isometrically to $\chi(|X|)\,bW\mathcal T(P_{k,a}F)$; and $e^{\kappa_kt}$ and its derivative are bounded near $0$. On $B(0,r_2')$ the cutoff equals $1$. $\square$

### 5.4 Lifted regularity

In dimension $n_k=2k+3$, order $k+3$ suffices for the trace asymptotics. The residual (Lemma 5.19) also involves annular averages of $\Delta_XJ$, so we bound the second derivatives uniformly, using $k+4>2+n_k/2$. The main work is to put the right side of (5.4) in $H^{k+2}$. At source order $s$ we use three-dimensional estimates at order $s-2$; keeping the angular projection on each Taylor monomial makes this possible.

**Hardy estimates at the origin.** Let $n\ge3$ be odd, $H$ a Hilbert space, $m\ge0$ an integer and $u\in H^m(\mathbb R^n;H)$. Suppose $D^iu(0)=0$ whenever $0\le i<m-n/2$. Then
$$
\big\||X|^{j-m}D^ju\big\|_{L^2}\le C_{m,n}\|D^mu\|_{L^2}\qquad(0\le j\le m). \tag{5.5}
$$
Indeed, for smooth compactly supported $u$ with these zeros take $f=D^ju$ and $a=m-j\ge1$. Integrating the divergence of $X|X|^{-2a}$ against $\|f\|^2$ outside a ball of radius $\tau$ gives
$$
|n-2a|\,\big\||X|^{-a}f\big\|_{L^2}\le2\big\||X|^{1-a}\nabla f\big\|_{L^2} .
$$
The boundary term at radius $\tau$ is at most $C\tau^{n-2a}\sup_{|X|=\tau}\|f\|^2$. If $2a>n$, Taylor's formula and the zeros give $f=O(|X|^{a-(n-1)/2})$, so the term still tends to zero; the factor $|n-2a|$ is never zero because $n$ is odd. Iteration proves (5.5). For general $u$ the evaluations $D^iu(0)$, $i<m-n/2$, are continuous on $H^m$ by Fourier inversion and Cauchy–Schwarz, since $(1+|\xi|^2)^{-m}|\xi|^{2i}$ is integrable. Smooth compactly supported approximants can therefore be given the same zeros, by subtracting their Taylor polynomials through the indicated orders times a fixed cutoff, and (5.5) passes to the limit.

We use (5.5) locally, after multiplication by a cutoff equal to one on a smaller ball. When a product rule off the origin gives $L^2$ bounds through some order, these are weak derivatives on the ball: at each first derivative, the error from removing a ball of radius $\tau$ is bounded against a smooth test by $C\tau^{n/2-1}$ times the $L^2$ norm of the preceding derivative on the transition annulus.

In particular, for even $f$ on $\mathbb R^{n_k}$ and $\partial_t=\frac X{|X|}\cdot\nabla_X$,
$$
\|\partial_tf\|_{H^s}\le C\|f\|_{H^{s+1}},\qquad0\le s\le k+2 .
$$
Differentiating $\frac X{|X|}\cdot\nabla f$ to order $m\le s$ gives terms bounded by $C|X|^{j-m}|D^j\nabla f|$, $0\le j\le m$; apply (5.5) to $\nabla f$. Only $m=k+2$ requires a zero, namely $\nabla f(0)=0$, which follows from evenness and the continuity of $\nabla f\in H^{k+2}$ ($k+2>n_k/2$).

Lean: `hilbert_hardy_iterate` and `hilbert_hardy_gradient_top_radial` (HilbertHardyWeak), `oneHole_tail_pole_table` (OneHoleJetLiftLocalTailPoleTable).

**The energy step.** In either tag dimension ($\mathbb R^3$ or $\mathbb R^{n_k}$), let $w$ satisfy
$$
\big(-\tfrac12\Delta+A_0\big)w=G
$$
on interior tests, with the local masked energy finite (Lemma 5.10 in $\mathbb R^3$, Lemma 5.12 in $\mathbb R^{n_k}$) and $G$ locally square integrable after masking. Let $b$ be a mask and $W$ a weight of the list, $b'$ an enclosing mask, and put $M=bW$, $M'=b'W\mathfrak S$. For every integer $s\ge0$ and concentric balls $D_0\Subset D_1$ of the chart,
$$
\|Mw\|_{H^{s+2}(D_0;K_1)}+\|Mw\|_{H^{s+1}(D_0;\mathcal Q_c)}\le C\big(\|M'w\|_{H^{s+1}(D_1;K_1)}+\|MG\|_{H^s(D_1;K_1)}\big).
$$
So the loss from localizing the spectator kinetic energy requires only the preceding order in $K_1$.

*Proof.* Write $\delta_h$ for a coordinate difference quotient, with adjoint $-\delta_{-h}$. Apply a product $P$ of $j$ such quotients, $0\le j\le s+1$, and test with $\chi^2M^2Pw$, where $\chi$ is a tag cutoff supported in $D_1$ and equal to one on $D_0$; the steps are so small that all translates stay in $D_1$. At fixed $l$ the enclosing mask supplies the form regularity of these tests, and they are admissible by density of finite sums of tensor tests in the energy norm (smooth in the tag; in the spectators, approximate the form values on the interior spectator domain).

Put $\Phi=\chi MPw$. Taking real parts, applying the IMS identity in both sets of variables and using Lemma 5.8,
$$
\tfrac12\|\nabla\Phi\|^2+\|\Phi\|_{L^2(\mathcal Q_c)}^2\le C\|M'w\|_{H^{s+1}(D_1;K_1)}^2+\big|\langle MPG,\chi\Phi\rangle_{L^2}\big| .
$$
Indeed, the shift and the derivatives of $\chi$ cost only $\|M'Pw\|^2$ on the cutoff support, and $|\nabla_YM|^2\le Cb'^2W^2\mathfrak S\le C(M')^2$ by Lemma 5.7 and the mask gradient bound. Each difference quotient is bounded in $L^2$ by the corresponding derivative on a larger ball (integration along segments). For $j\ge1$ write $P=\delta_hP_0$ and move $\delta_h$ onto the test:
$$
\big|\langle MPG,\chi\Phi\rangle\big|\le\|P_0(MG)\|\,\|\delta_{-h}(\chi\Phi)\|\le C\|MG\|_{H^s(D_1;K_1)}\big(\|\nabla\Phi\|+\|\Phi\|\big).
$$
For $j=0$ use Cauchy–Schwarz directly. Absorb a quarter of $\|\nabla\Phi\|^2$ and let the steps tend to zero. Weak compactness and the continuous injection $\mathcal Q_c\hookrightarrow K_1$ identify the limits in both spaces with the same derivatives of $Mw$. This proves the estimate, including the form bounds at all lower orders. $\square$

Lean: `oneHole_lift_gate_ims` (OneHoleJetLiftGate), `oneHole_ims_pair_back` (OneHoleJetLiftPairLimit), `oneHole_local_masked_gain` (OneHoleJetLiftLocalSixGain).

**Coordinate products in three dimensions.** Put $u(x)=e^{Zr}F(c+x)$ and $u_\alpha=x^\alpha u$ for a multi-index $\alpha$; $E_s$ is the projection onto angular degrees at least $s$ (Section 2.5). In the local $H^m$ norms below the values are in $K_1$. At physical order $s\ge1$ we prove
$$
\|bWu_\alpha\|_{H^{s+2}}\le C\quad(|\alpha|=s-1),\qquad
\|bWE_su_\alpha\|_{H^{s+2}}\le C\quad(|\alpha|<s-1).
$$
The longest products retain all harmonics. At $s=1$ this is $H^3$ for the gauged column. All estimates are local on successively smaller balls, for every mask and weight of the list.

Two facts about angular projections are used. They act boundedly on integer Sobolev spaces after a radial cutoff: they are $L^2$ contractions commuting with the Laplacian away from $0$, the squared norm is the quadratic form of $(1-\Delta)^m$, and for smooth functions Taylor expansion to arbitrary order shows that the projections are smooth across $0$ (each homogeneous term projects to a homogeneous polynomial of the same degree, and differentiating the remainder in polar coordinates costs at most one inverse power of $r$ per derivative); approximation gives the Sobolev assertion. Also
$$
E_s\partial_iv=E_s\partial_iE_{s-1}v,
$$
because a derivative of a harmonic polynomial of degree $d$ times a radial factor contains only angular degrees at most $d+1$.

The equation for $u$ is
$$
\big(-\tfrac12\Delta_x+A_0\big)u=\tfrac12Z^2u-Z\partial_ru-Bu ,
$$
which follows from (5.2) by the product rule, since $\Delta r=2/r$ and the pole cancels. Lemma 5.10 gives the $H^1$ and form bounds after multiplication by $bW$, and the right side is bounded in masked $L^2$ by the same estimate with weight $W\mathfrak M$ and Lemma 5.7. The energy step at source order zero gives $\|bWu\|_{H^2}\le C$.

Suppose the three-dimensional estimates hold through order $s-1$. For $p=|\alpha|\le s-1$ take $P=I$ if $p=s-1$ and $P=E_s$ otherwise. Then, omitting zero terms and with $e_i$ the coordinate multi-indices,
$$
\begin{aligned}
\big(-\tfrac12\Delta_x+A_0\big)Pu_\alpha={}&\tfrac12Z^2Pu_\alpha-Z\big(\partial_r-p/r\big)Pu_\alpha-P(Bu_\alpha)\\
&-\sum_i\alpha_iP\partial_iu_{\alpha-e_i}+\tfrac12\sum_i\alpha_i(\alpha_i-1)Pu_{\alpha-2e_i};
\end{aligned}
$$
the last two terms come from moving the derivative in $(\partial_ix^\alpha)\partial_iu$ onto the whole shorter product. We check that $bWPu_\alpha$ is bounded in $H^{s+1}$ and the masked right side in $H^s$.

*Terms inherited from lower orders.* At $s=1$ the $H^2$ bound just proved suffices. For $s\ge2$ we have full $H^{s+1}$ at length $s-2$, hence at length $s-1$ after multiplication by a coordinate. At smaller lengths we have $H^{s+1}$ after $E_{s-1}$, and can apply $E_s$. For a term with one coordinate removed, $E_{s-1}$ before differentiation suffices when $P=E_s$; when $P=I$ the shorter product has length $s-2$ and is controlled in full. For two coordinates removed we need only $H^s$: in the projected case the preceding order suffices, and in the full case the length is $s-3$, covered at order $s-2$.

*The radial derivative.* Write $v=bWPu_\alpha\in H^{s+1}(\mathbb R^3)$; it has continuous derivatives through order $s-1$. For $P=E_s$ its Taylor polynomial through degree $s-1$ vanishes: the spherical projection below degree $s$ fixes every term of this polynomial and annihilates $v$, so the polynomial is $o(r^{s-1})$ on spheres. For $P=I$ the polynomial is $x^\alpha(bWu)(0)$, by continuity of $bWu$ and $p=s-1$. In both cases $\partial_r-p/r$ kills the polynomial. Subtract it from $v$ near zero, using a fixed cutoff; the remainder $v_*$ has bounded $H^{s+1}$ norm by the evaluation estimate in the proof of (5.5). Derivatives of order $m\le s$ of the corrected radial term near zero are bounded by $C\sum_{j=0}^{m+1}r^{j-m-1}|D^jv_*|$, which is in $L^2$ by (5.5) at order $m+1$, since $v_*$ vanishes through order $s-1$. This also covers $s=1$.

*The regular potential.* For $p=s-1$ the full $H^{s+1}$ estimate with weight $W\mathfrak M$ and Lemma 5.7 suffice. Otherwise put $h=s-1-p\ge1$ and expand
$$
B(x)=\sum_{1\le|\beta|<h}B_\beta x^\beta+\sum_{|\beta|=h}C_\beta(x)x^\beta,\qquad B_\beta=\frac{\partial^\beta B(0)}{\beta!}.
$$
By Lemma 5.7 and Taylor's integral formula, $|B_\beta|$ and every required $|\partial_x^\gamma C_\beta|$ are at most $C\mathfrak M$ on the mask. Each constant coefficient leaves $B_\beta E_su_{\alpha+\beta}$ after projection, controlled at the preceding order with weight $W\mathfrak M$. The varying coefficients act on products of length exactly $s-1$, for which the full $H^{s+1}$ bound with the same weight holds; apply $E_s$ after estimating those products. This is why all harmonics are kept at the longest length. The extra field factor from $B$ is thus needed only in a $K_1$ norm.

The energy step at source order $s$ then applies, the preceding $H^{s+1}$ bound with $b'W\mathfrak S$ supplying the spectator localization term. This proves the induction step.

Lean: `oneHole_tag_gauged_row` (OneHoleJetLiftTagGaugedRow), `oneHole_word_error_order` (OneHoleJetLiftLocalWordCut), `oneHole_word_radial_order` (OneHoleJetLiftLocalWordRadial), `oneHole_word_full_radial` (OneHoleJetLiftLocalWordFullRadial), `oneHole_carrier_taylor` (OneHoleJetLiftLocalCarrierTaylor), `oneHole_carrier_induction` (OneHoleJetLiftLocalCarrierInduction).

**The lifted source.** For $0\le s\le k+2$,
$$
\|bWE_k(Bu)\|_{H^s(\mathbb R^3;K_1)}\le C
$$
with a radial cutoff understood. For $s\le2$ use the $H^2$ bound on $u$ with weight $W\mathfrak M$; for $s=3$ the $H^3$ bound at order one. For $s\ge4$ take $h=s-3$ in the Taylor formula and use the coordinate estimates at order $s-2$ with weight $W\mathfrak M$: the constant coefficients require only $E_ku_\beta$ at lengths $|\beta|<s-3$, controlled because $E_kE_{s-2}=E_k$, and the varying coefficients require full products of length $s-3$, exactly the length available at that order.

Retain the $(k,a)$ component and apply Lemma 5.11. The resulting radial function $L$ is bounded in $H^s(\mathbb R^{n_k};K_1)$, and near zero
$$
bWg_k(X)=-e^{(\kappa_k-Z)|X|}L(X).
$$
A derivative of order $1\le i\le s$ of this exponential costs at most $C|X|^{1-i}$ on the ball. Since $i-1\le k+1<n_k/2$, (5.5) applied to the remaining derivatives of $L$ bounds each product in $L^2$. So $bWg_k$ is locally bounded in $H^s$, including at the origin.

Lean: `oneHole_carrier_poly` (OneHoleJetLiftLocalCarrierPoly), `oneHole_poly_mode` (OneHoleJetLiftLocalPolyMode), `oneHole_poly_increment` (OneHoleJetLiftLocalPolyIncrement), `oneHole_regauge_budget` (OneHoleJetLiftRegaugeBudget).

**Theorem 5.13 (lifted regularity).** For every mask $b$ and weight $W$ assigned in §5.2 to the step $s=k+2$ (among them $W=1$ with $b=b_\sigma$, $\sigma\in\{\delta,\delta/4,\delta/8,\delta/16,\delta/64\}$) there are $r_3>0$, $C$ and $L_0$, chosen before $l\ge L_0$, $\Gamma$ and $a$, such that on $D=B(0,r_3)\subset\mathbb R^{n_k}$
$$
\text{(a)}\quad\|bWU_k\|_{H^{k+3}(D;K_1)}+\|bWU_k\|_{H^{k+2}(D;\mathcal Q_c)}\le C,
$$
$$
\text{(b)}\quad\|bWU_k\|_{H^{k+4}(D;K_1)}+\|bWU_k\|_{H^{k+3}(D;\mathcal Q_c)}+\|bWg_k\|_{H^{k+2}(D;K_1)}\le C .
$$

*Proof.* Start from Lemma 5.12 and the three-dimensional $H^2$ bound, and induct on $s=0,\dots,k+2$. For $1\le s\le k$ obtain the coordinate product estimates at order $s$ as above. For every $s$ apply the energy step to (5.4), written as
$$
\big(-\tfrac12\Delta_X+A_0\big)U_k=G,\qquad G=g_k+\tfrac12\kappa_k^2U_k-\kappa_k\partial_tU_k .
$$
At each step the $H^{s+1}$ bound already obtained controls the last two terms of $G$ in masked $H^s$, by the radial estimate following (5.5). The source estimate for $g_k$ uses at most the three-dimensional estimates through order $s-2$ once $s\ge3$. At $s=k+1$ this gives (a), and at $s=k+2$ it gives (b). Each application uses a larger ball and an enclosing mask at the preceding order, with at most one extra power each of $\mathfrak S$ and $\mathfrak M$; these are the masks and weights assigned to the preceding step in §5.2. $\square$

The Lean form of Theorem 5.13 is stated for the sharp inner profile and follows from (b): with $\mathbf 1_\flat$ the indicator that no spectator lies in $B(c,\delta/2)$, $\mathbf 1_\flat b_{\delta/4}=\mathbf 1_\flat$, and $\mathbf 1_\flat$ is a contraction on $K_1$ commuting with $X$-derivatives, so (b) for $b=b_{\delta/4}$, $W=1$ bounds a radial cutoff of $\mathbf 1_\flat U_k$ in $H^{k+4}(K_1)$; after multiplication by $b_\delta$ it agrees with the same cutoff of $b_\delta U_k$, so its form bounds are (b) at width $\delta$, and no sharp spectator mask is differentiated.

Lean: `oneHole_lift_graph_step` (OneHoleJetLiftLocalSevenStep), `oneHole_lift_inner_read` (OneHoleJetLiftInnerRead), `oneHole_lifted_regularity_holds` (OneHoleJetLiftLocalCarrierInner), `oneHole_weighted_first_lift_holds` (OneHoleJetLiftLocalCarrierWeighted).

### 5.5 The trace: proof of Theorem 5.1 and Corollary 5.2

**Lemma 5.14 (even Hilbert-valued Sobolev functions).** Let $H$ be a Hilbert space and $u\in H^s(\mathbb R^m;H)$ even.
(i) If $s=\tfrac m2+\tfrac32$, $u$ is continuous and $\|u(X)-u(0)\|^2\le C|X|^3\|u\|_{H^s}^2$.
(ii) If $s=\tfrac m2+\tfrac12$, $u$ is continuous and $\|u(X)-u(0)\|^2\le C|X|\,\|u\|_{H^s}^2$.
(iii) If $s=\tfrac m2+\tfrac52$, the second derivatives of $u$ are continuous and $\sup\|D^2u\|\le C\|u\|_{H^s}$.

*Proof.* For even $u$, $u(X)-u(0)=\int\hat u(\xi)(\cos(X\cdot\xi)-1)\,d\xi$. In (i) use $|\cos\theta-1|\le\min(2,\theta^2/2)$ and Cauchy–Schwarz against $(1+|\xi|^2)^{s}$:
$$
\|u(X)-u(0)\|^2\le\|u\|_{H^s}^2\Big(\int_{|\xi|<1/|X|}\tfrac14|X|^4|\xi|^{4-2s}d\xi+4\int_{|\xi|>1/|X|}|\xi|^{-2s}d\xi\Big),
$$
and with $2s=m+3$ both integrals are $C|X|^3$. In (ii) use $|\cos\theta-1|\le\min(2,|\theta|)$; with $2s=m+1$ both integrals are $C|X|$. In (iii), $\int|\xi|^2\|\hat u\|\le\|u\|_{H^s}(\int|\xi|^4(1+|\xi|^2)^{-s})^{1/2}$ and the integral converges since $2s-4>m$. Continuity follows by dominated convergence. $\square$

*Proof of Theorem 5.1.* Let $\chi$ be a radial cutoff equal to $1$ on $B(0,r_1)$, $r_1<r_3$, and $J=\chi\,b_\delta U_k$. By Theorem 5.13(b) with $W=1$, $J\in H^{k+4}(\mathbb R^{n_k};K_1)$ and $D^wJ\in L^2(\mathbb R^{n_k};\mathcal Q_c)$ for $|w|\le k+3$, with bounded norms; the $\mathcal Q_c$-valued functions are strongly measurable because $\mathcal Q_c$ embeds continuously and injectively in $K_1$. $J$ is radial, hence even, and $k+4>n_k/2$, so $J$ is continuous; by definition $z=J(0)$, and $\|z\|\le C$. Applying Lemma 5.14(ii) to $J$ as a $\mathcal Q_c$-valued $H^{k+2}$ function gives a continuous $\mathcal Q_c$-valued representative; the two representatives agree because the embedding is injective and continuous. Hence $z\in\mathcal Q_c$ and $\|z\|_{\mathcal Q}\le C$, so $|q_c[z]|\le C$. $\square$

*Proof of Corollary 5.2.* (1) is Lemma 5.14(i) applied to $J\in H^{k+3}$, with $\nabla J(0)=0$ built into evenness. For (2), polar coordinates identify $b_\delta U_k(te)$ with $e^{\kappa_kt}t^{-k}b_\delta f_k(t)$ for a.e. $t$ and every unit vector $e$ (both sides are radial), so $\|b_\delta f_k(t)-t^ke^{-\kappa_kt}z\|=t^ke^{-\kappa_kt}\|J(te)-z\|\le Ct^{k+3/2}$. The sharp mask $\mathbf 1_\sharp$ satisfies $\mathbf 1_\sharp b_\delta=\mathbf 1_\sharp$ and is a contraction; apply it to the vector inside the norm. For (3), $d_t=J(te)-z$ and Lemma 5.14(ii) for the $\mathcal Q_c$-valued $H^{k+2}$ function gives $\|d_t\|_{\mathcal Q}^2\le Ct$; with $C_H=C_{\mathcal Q}$, $q_c[d_t]+C_H\|d_t\|^2=\|d_t\|_{\mathcal Q}^2\in[0,Ct]$. $\square$

Lean: Theorem 5.1 is `cold_trace_jet` (OneHoleInputs), through `oneHole_trace_jet_of_lifted_regularity` (OneHoleJetTop) and `oneHole_ambient_jet_lift_holds` (OneHoleAmbientJetLift); Corollary 5.2 is `oneHole_harmonic_trace_asymptotics_of_slim_jet` (OneHoleHarmonicTrace), with the readout `oneHole_column_trace_of_radial_jet` (OneHoleTraceReduction) and Lemma 5.14 as `jet_even` (SobolevTraceRadial).

### 5.6 Moments of the trace: proof of Proposition 5.4

**Smeared fields.** $\eta$ is the smear of Section 2.4, supported in $B(0,r_\eta)$, and $G^\eta_l=G_l*\eta$. For a configuration of charges $q_a$ at points $x_a$ (electrons with $q_a=-1$, nuclei with $q_a=Z_R$) the smeared potential is $\Phi^\eta=\sum_aq_aG^\eta_l(\cdot-x_a)$ and the smeared field energy on a set $O$ is $\int_O|\nabla\Phi^\eta|^2$. For a spectator configuration $Y$, $\mathcal E_{y,r}(Y)$ is this energy on $\overline B(y,r)$ for the $N-1$ spectators, one electron at $c$ and all nuclei. Since the radial charge $\eta-\delta_0$ has zero total charge and no multipole moments, Newton's theorem gives $G_l^\eta(x)=G_l(x)+c_\eta$ for $|x|\ge r_\eta$ with a constant $c_\eta$ bounded uniformly in $l$ (as in the proof of Lemma 5.8). The smeared field of one unit charge has bounded total energy: since $-\Delta G^\eta_l=4\pi(\eta-|Q_l|^{-1})$ and $\int G^\eta_l=0$, $\int_{Q_l}|\nabla G^\eta_l|^2=4\pi\iint\eta(x)G_l(x-y)\eta(y)\,dx\,dy\le C$ uniformly in $l$ by (2.1); so its energy on every set is bounded. Moreover the smeared field of all nuclei is a fixed smooth $\Lambda$-periodic function, so its energy on $B(y,r)$ is at most $C(1+r^3)$.

**Lemma 5.15 (integrated moments).** Let $\sigma\ge\delta_*$ be a width, let $r<\sigma$ be a radius at which Lemma 5.9 applies at the width $\sigma$, let $r'>0$ and $q\ge0$, and let $w\ge1$ be either $w=1+N_{B(y,r')}$ or $w=(1+\mathcal E_{y,r'})^{1/2}$. There are $C$ and $L_0$, independent of $y$, such that
$$
\int_{B(0,r)}\|w^q\,b_\sigma F(c+x)\|^2\,dx\le C .
$$

*Proof.* Since $w\ge1$, $w^q\le w^{q'}$ with $q'=\max(1,\lceil q\rceil)$, so we may assume that $q\ge1$ is an integer. As in step (a) of Lemma 5.9, the left side is the ground-law expectation of $\sum_i\mathbf 1\{x_i\in B(c,r)\}\,b_\sigma(X_{-i})^2w(X_{-i})^{2q}$, and at most one term is nonzero. For the count weight, $w(X_{-i})\le1+N_{B(y,r')}(X)$ and (S3) applies. For the field weight, moving one electron from $x_i$ to $c$ changes the smeared potential by the potential of two smeared unit charges, whose field energy is bounded; hence $w(X_{-i})^{2q}\le C_q(1+\mathcal E^{\rm full}_{y,r'}(X))^q$, where $\mathcal E^{\rm full}$ is computed with all $N$ electrons. By Hölder, $\mathbb E_\Gamma(\mathcal E^{\rm full}_{y,r'})^q\le C|B_{r'}|^{q-1}\int_{B(y,r')}\mathbb E_\Gamma|\nabla\Phi^\eta|^{2q}$. Split $\nabla\Phi^\eta$ into the nuclear part, which is bounded, and the electron part; steps (b)–(d) of Lemma 5.9 use only that the smear is a fixed smooth radial profile, so they bound $\int_{B(y,r')}\mathbb E_\Gamma|\mathcal E_e|^{p}$ for the smear $\eta$ and every even $p\ge4$, uniformly in $y$; take $p=\max(4,2q)$ and use $|\mathcal E_e|^{2q}\le1+|\mathcal E_e|^{p}$. $\square$

**Lemma 5.16 (moments pass to the trace).** Let $H$ be a Hilbert space with a measurable weight $w\ge1$ acting by multiplication, let $n\ge1$, $m\ge0$, $R\in(0,1]$, $h=m+1$ and $q=hn+m+1$. Suppose $G:B(0,R)\subset\mathbb R^n\to H$ and $z\in H$ satisfy
$$
\int_{B(0,R)}\|w^qG(X)\|^2\,dX\le B,\qquad \|G(X)-z\|\le A|X|^{3/2}\ \text{ for a.e. }|X|<R .
$$
Then $\int w^{2m}|z|^2\le C(n,m,R)\,(B+A^2)$.

*Proof.* Let $P_j$ be multiplication by $\mathbf 1\{w\ge2^j\}$, $j\ge0$, a contraction. For a.e. $|X|<s\le R$, $\|P_jz\|^2\le2\|P_jG(X)\|^2+2A^2s^3$. Average over $B(0,s)$ and use $\|P_jG\|\le2^{-qj}\|w^qG\|$:
$$
\|P_jz\|^2\le\frac{2B\,2^{-2qj}}{\omega_ns^n}+2A^2s^3 ,
$$
with $\omega_n=|B_{\mathbb R^n}(0,1)|$. Take $s=R2^{-hj}$. The two terms decay like $2^{-(2q-hn)j}$ and $2^{-3hj}$, and both exponents exceed $2m$: $2q-hn=hn+2m+2$ and $3h=3m+3$. The bands $\{2^j\le w<2^{j+1}\}$ partition the configurations, so $\int w^{2m}|z|^2\le2^{2m}\sum_{j\ge0}2^{2mj}\|P_jz\|^2$, and the series converges with the stated bound. $\square$

*Proof of Proposition 5.4.* Let $G=b_\delta U_k$ on $B(0,R)\subset\mathbb R^{n_k}$, with $R\le\min(t_0,1)$ and $R$ smaller than the radius of Lemma 5.15. By Corollary 5.2(1), $\|G(X)-z\|\le C|X|^{3/2}$. The weight $w$ commutes with $b_\delta$ and with the angular integral, so by Cauchy–Schwarz on spheres $\|w^qb_\delta f_k(t)\|^2\le\int_{S^2}\|w^qb_\delta F(c+t\omega)\|^2d\sigma$. In polar coordinates the factor $t^{-2k}$ in $|G|^2$ cancels against $t^{n_k-1}=t^{2k+2}$, leaving $t^2$, so
$$
\int_{B(0,R)}\|w^qG\|^2\,dX\le|S^{n_k-1}|\,e^{2\kappa_kR}\int_{B(0,R)}\|w^qb_\delta F(c+x)\|^2\,dx\le C
$$
by Lemma 5.15. Lemma 5.16 with $w=1+N_{B(y,r)}$ gives the count moments, and with $w=(1+\mathcal E_{y,r})^{1/2}$ the field moments. All constants are independent of $y$, $l$, $\Gamma$ and $a$. $\square$

Lean: Lemma 5.16 and the count moments are `oneHole_uniform_trace_count_moments_of_slim_jet` (OneHoleTraceMoments); the field moments of the trace are `oneHole_restored_field_of_even_patch` (OneHoleResidualAnnularField), with the integrated moments of Lemma 5.15 from `oneHole_masked_chart_count_bound` (OneHoleTraceCount) and the even field moments of OneHoleIndependentFieldTransfer.

### 5.7 Local kinetic energy of spectator vectors

This subsection proves a local kinetic bound for any spectator vector that satisfies the frozen equation with a bounded right side on the support of a mask and has bounded count and field moments. It is used for the trace $z$ (Proposition 5.5, Theorem 5.6) and for a wider trace (Theorem 5.3).

For an $N$-electron vector $\Phi$ and a set $O$, $T_O[\Phi]=\sum_i\int\mathbf 1\{x_i\in O\}|\nabla_i\Phi|^2$; for spectator vectors $T_O$ is defined in the same way (Proposition 5.5). All vectors carry spin and ensemble components, and every statement below is applied componentwise and summed. Let $r_\eta$ be the smear radius of Section 2.4 and fix a patch radius $b\ge4r_\eta$; $L_0$ is so large that $B(y,8b)$ is isometric to a Euclidean ball for every $y$. We use the IMS identity: for $u$ in the operator domain and a bounded real Lipschitz multiplier $g$ in the spectator variables that is symmetric under permutations of the spectators (so that $gu$ is again antisymmetric), $\langle gu,(H^{\rm sp}_c-E_0)gu\rangle=\operatorname{Re}\langle g^2u,(H^{\rm sp}_c-E_0)u\rangle+\tfrac12\int|\nabla_Yg|^2|u|^2$ (Cycon–Froese–Kirsch–Simon, *Schrödinger Operators*, Springer 1987, Chapter 3).

**Lemma 5.17 (trial comparison).** There are $C$ and $L_0$ such that for $l\ge L_0$, every $y_0$, every $t\in[b,2b]$, $\ell>0$ and $K\ge0$: if $\Phi$ is an antisymmetric $N$-electron vector in the form domain of $H_l$ that vanishes a.e. on configurations with an electron in the shell $A=\{t-\ell\le|x-y_0|\le t+\ell\}$ and on configurations with more than $K$ electrons in $B(y_0,t)$, then
$$
T_{B(y_0,t)}[\Phi]\le4\langle\Phi,(H_l-E_0)\Phi\rangle+C(1+K)^3\|\Phi\|^2+CK\int\big(1+\mathcal E^{(N)}_{y_0,4b}\big)^{1/2}|\Phi|^2, \tag{5.6}
$$
where $\mathcal E^{(N)}_{y_0,4b}(X)$ is the smeared field energy on $\overline B(y_0,4b)$ of the $N$ electrons of $X$ and the nuclei.

*Proof.* *Sectors.* Let $\Phi_k$ be $\Phi$ times the indicator that exactly $k$ electrons lie in $B(y_0,t)$, $0\le k\le K$. On the support of $\Phi$ no electron lies in $A$, so there this indicator equals $p_k(\sum_i\sigma_t(x_i))$, where $\sigma_t$ is smooth, equal to $1$ on $B(y_0,t-\ell)$ and to $0$ outside $B(y_0,t+\ell)$, and $p_k$ is smooth, equal to $1$ near $k$ and to $0$ near the other integers; hence $\Phi_k$ is in the form domain and both sides of (5.6) are sums over $k$ of the same quantities for $\Phi_k$. For $k=0$ the left side vanishes, because $\Phi_0$ vanishes on configurations with an electron in $B(y_0,t)$, and the right side is nonnegative, because $H_l\ge E_0$. This covers $\ell\ge t$, where $A\supset B(y_0,t)$ and only $k=0$ occurs. We fix $k\ge1$, so $\ell<t$, and write $\Phi=\Phi_k$.

*Trial state.* Let $B_{\rm in}=B(y_0,t)$. By antisymmetry every quantity below equals its integral over the configurations with $x_1,\dots,x_k\in B_{\rm in}$ and $x_{k+1},\dots,x_N$ outside $\overline B_{\rm in}$, with $\Phi$ replaced by $\phi=\binom Nk^{1/2}\Phi$ there; we compute on this region. Write $\phi(X_{\rm in},X_{\rm out})$ for this restriction, $\gamma=\int dX_{\rm in}\,|\phi(X_{\rm in},\cdot)\rangle\langle\phi(X_{\rm in},\cdot)|$ for the outside density operator ($\operatorname{Tr}\gamma=\|\phi\|^2$), $H_{\rm out}$ for the part of $H_l$ involving only outside electrons (with the constant), $V_{\rm in}(X_{\rm in})=\sum_{i<j\le k}G_l(x_i-x_j)-\sum_{i\le k}V_{\rm nuc}(x_i)$ and $I(X)=\sum_{i\le k<j}G_l(x_i-x_j)$. Then
$$
\langle\Phi,(H_l-E_0)\Phi\rangle=\tfrac12T_{B(y_0,t)}[\phi]+\int V_{\rm in}|\phi|^2+\int I|\phi|^2+\operatorname{Tr}\big((H_{\rm out}-E_0)\gamma\big).
$$
Let $D_k$ be a Slater determinant of $k$ orthonormal orbitals $d_1,\dots,d_k$ with disjoint supports in $B(y_0,b/8)$ (constructed below). For each eigenvector $\psi$ of $\gamma$, the antisymmetrized product of $D_k$ and $\psi$ has disjoint one-body supports, so its energy splits in the same way, and by the variational principle its energy relative to $E_0$ is $\ge0$. Summing over the eigenvectors with weights the eigenvalues and subtracting,
$$
\langle\Phi,(H_l-E_0)\Phi\rangle\ge\tfrac12T_{B(y_0,t)}[\phi]+\int V_{\rm in}|\phi|^2-e_k\|\phi\|^2+\int|\phi(X_{\rm in},X_{\rm out})|^2\Big[I(X_{\rm in},X_{\rm out})-\int|D_k(X')|^2I(X',X_{\rm out})\,dX'\Big],
$$
with $e_k=\tfrac12T[D_k]+\langle D_k,V_{\rm in}D_k\rangle$.

*The trial energy.* Put $\rho_k=b/(40k^{1/3})$ (recall $k\ge1$). A cubic grid of spacing $4\rho_k$ in a cube of side $b/10$ inside $B(y_0,b/8)$ has at least $k$ points $p_i$; let $d_i=\rho_k^{-3/2}d((\cdot-p_i)/\rho_k)$ with a fixed normalized $d\in C_c^\infty(B(0,1))$, all with the same spin. Exchange terms vanish because the supports are disjoint. Then $T[D_k]\le Ck\rho_k^{-2}\le Ck^{5/3}$; the pair repulsion is at most $k^2(C+1/(2\rho_k))\le C(1+k)^{7/3}$ by (S6); and $-\sum_i\langle d_i,V_{\rm nuc}d_i\rangle\le Ck$. So $e_k\le C(1+k)^3$.

*The inside terms of $\Phi$.* By (S6), $\sum_{i<j\le k}G_l\ge-Ck^2$. At most $C$ nuclei lie within distance $1$ of $B(y_0,2b)$. For a.e. fixed values of the other variables, $x_i\mapsto\phi$ vanishes on the shell $t-\ell<|x_i-y_0|<t$, so it extends by zero from $B_{\rm in}$ to $f\in H^1(\mathbb R^3)$, and Hardy's inequality with Cauchy–Schwarz gives $Z_R\int|f|^2/|x-R|\le2Z_R\|f\|\,\|\nabla f\|$. Summing over these nuclei and using (S6), $\int\sum_{i\le k}V_{\rm nuc}(x_i)|\phi|^2\le\tfrac18T_{B(y_0,t)}[\phi]+Ck\|\phi\|^2$. Hence $\tfrac12T+\int V_{\rm in}|\phi|^2\ge\tfrac38T_{B(y_0,t)}[\phi]-C(1+k)^2\|\phi\|^2$.

*The cross term.* Fix a configuration $X=(X_{\rm in},X_{\rm out})$ and let $n$ be the number of its electrons in $B(y_0,3b)$. Outside electrons in $B(y_0,3b)$ (near) contribute $G_l(x_i-x_j)\ge-C$ to $I(X)$, and at most $C$ to the trial term, because points of $B(y_0,b/8)$ are at distance $\ge7b/8$ from them; their contribution is $\ge-Ckn$. The remaining (far) electrons give the potential $U(x)=\sum_{j\ \rm far}G_l(x-x_j)$, and their contribution is $\sum_{i\le k}\big(U(x_i)-\int|d_i|^2U\big)\ge-k\operatorname{osc}_{B(y_0,2b)}U$. On $B(y_0,3b)$, $\Delta U$ is a constant of size at most $4\pi N/|Q_l|\le C$. For a function $u$ on $B(y_0,11b/4)$ with constant Laplacian $\kappa$, $u-\kappa|x-y_0|^2/6$ is harmonic, and the mean value property for its gradient on balls $B(x,3b/4)$, $x\in B(y_0,2b)$, gives
$$
\operatorname{osc}_{B(y_0,2b)}u\le C\big(b^{-1/2}\|\nabla u\|_{L^2(B(y_0,11b/4))}+|\kappa|b^2\big). \tag{5.7}
$$
By Newton's theorem (§5.6) and $r_\eta\le b/4$, $\nabla U=\nabla U^\eta$ on $B(y_0,11b/4)$, where $U^\eta$ uses $G_l^\eta$; and $U^\eta$ is the smeared nuclear potential minus $\Phi^\eta$ minus the smeared potentials of the $n$ electrons in $B(y_0,3b)$. Hence $\|\nabla U\|_{L^2(B(y_0,11b/4))}\le\mathcal E^{1/2}+C(1+n)$ with $\mathcal E=\mathcal E^{(N)}_{y_0,4b}(X)$.

It remains to bound $n$. The $N$ electrons and the nuclei form a neutral system, so $-\Delta\Phi^\eta=4\pi\rho^\eta$ with $\rho^\eta$ the smeared charge density. For $\varrho\in[13b/4,4b]$ the charge of $\rho^\eta$ in $B(y_0,\varrho)$ is at most $C_1-n$: each electron in $B(y_0,3b)$ contributes $-1$, the other electrons contribute $\le0$, and $C_1$ bounds the nuclear charge within $B(y_0,5b)$. If $n\ge2C_1$, Gauss's theorem and Cauchy–Schwarz on the sphere give $\int_{\partial B(y_0,\varrho)}|\nabla\Phi^\eta|^2\ge4\pi(n-C_1)^2/\varrho^2\ge\pi n^2/\varrho^2$, and integrating over $\varrho$ gives $\mathcal E\ge c\,n^2/b$. Thus $n\le C(1+\mathcal E^{1/2})$, and with (5.7) the cross term is at least $-Ck(1+\mathcal E^{1/2})$ pointwise in $X$.

*Conclusion.* Collecting, $\langle\Phi,(H_l-E_0)\Phi\rangle\ge\tfrac38T_{B(y_0,t)}[\Phi]-C(1+k)^3\|\Phi\|^2-Ck\int(1+\mathcal E)^{1/2}|\Phi|^2$. Since $\langle\Phi,(H_l-E_0)\Phi\rangle\ge0$ and $k\le K$, (5.6) follows. $\square$

**Lemma 5.18 (local kinetic bound).** Fix $\beta'>0$. For all constants $C_f,C_\chi,C_{\rm cnt},C_{\rm fld}$ there are $C$ and $L_0$ such that for $l\ge L_0$ and every $y_0$ the following holds. Let $u\in\operatorname{dom}H^{\rm sp}_c$, let $\chi$ be a smooth symmetric spectator mask with values in $[0,1]$, put $v=\chi u$, and suppose: $v$ vanishes when a spectator lies in $B(c,\beta')$; there is $f$ with $\|f\|\le C_f$ and $\chi\,\big((H^{\rm sp}_c-E_0)u-f\big)=0$; and
$$
\int(1+N_{B(y_0,3b)})^4|v|^2\le C_{\rm cnt},\qquad\int(1+N_{B(y_0,3b)})\,|\nabla_Y\chi|^2|u|^2\le C_\chi,\qquad\int\mathcal E_{y_0,4b}\,|v|^2\le C_{\rm fld}.
$$
Then
$$
\int(1+N_{B(y_0,b)})\sum_i\mathbf 1\{y_i\in B(y_0,b)\}\,|\nabla_iv|^2\le C .
$$
The case $\chi=1$, $f=(H^{\rm sp}_c-E_0)u$ is a vector in the operator domain with a hole and a bounded residual.

*Proof.* *A collar.* Let $\beta=\min(\beta'/2,b/32)$ and fix a normalized radial orbital $\phi$ supported in $B(c,\beta)$, with a fixed spin. One of the two annuli $\{lo\le|x-y_0|\le lo+b/4\}$, $lo\in\{b,3b/2\}$, does not meet $B(c,\beta)$: their radial ranges are $b/4$ apart and the ball has diameter at most $b/16$. Fix such $lo$; this annulus is the collar.

*Count and strip multipliers.* Let $\sigma\in C_c^\infty(B(y_0,3b))$ with $0\le\sigma\le1$, $\sigma=1$ on $B(y_0,2b)$, $|\nabla\sigma|\le2/b$, and $S(Y)=\sum_i\sigma(y_i)$, so $N_{B(y_0,2b)}\le S\le N_{B(y_0,3b)}$ and $|\nabla_YS|^2\le4N_{B(y_0,3b)}/b^2$. Let $\psi\in C_c^\infty((\tfrac12,4))$ with $0\le\psi\le1$ and $\psi=1$ on $[1,2]$; put $\tilde\zeta_j(s)=\psi((1+s)/2^j)$, $j\ge0$, so that $1\le\sum_j\tilde\zeta_j^2\le3$ on $[0,\infty)$, and $\zeta_j=\tilde\zeta_j/(\sum_i\tilde\zeta_i^2)^{1/2}$. Then $\sum_j\zeta_j(S)^2=1$, $\zeta_j(S)\ne0$ implies $2^{j-1}<1+S<2^{j+2}$, and $|\nabla_Y\zeta_j(S)|^2\le C2^{-2j}N_{B(y_0,3b)}/b^2$.

For $j\ge0$ let $M=M_j=2^{j+2}$ and split the collar into $M$ concentric shells with centre radii $t_m=lo+(m-\tfrac12)\tfrac b{4M}$, $1\le m\le M$. Let $\beta_m$ be a smooth radial function of $|x-y_0|$ with values in $[0,1]$, equal to $1$ on the core shell $\{||x-y_0|-t_m|\le\tfrac b{16M}\}$, supported in $\{||x-y_0|-t_m|<\tfrac b{8M}\}$, with $|\nabla\beta_m|\le CM/b$; these supports are disjoint and lie in the collar. Put $e_m(Y)=\prod_i(1-\beta_m(y_i))$. On the support of $\zeta_j(S)$ at most $S<M$ spectators lie in the collar, so some support of a $\beta_m$ contains none and $\sum_me_m^2\ge1$; this holds on an open set containing the support of $\zeta_j(S)$. There define
$$
G_{j,m}=\zeta_j(S)\,e_m\Big/\Big(\sum_{m'\le M_j}e_{m'}^2\Big)^{1/2},
$$
and $G_{j,m}=0$ elsewhere. Then $\sum_mG_{j,m}^2=\zeta_j(S)^2$. Since normalizing a vector of length $\ge1$ does not increase the gradient, and each spectator lies in the support of at most one $\beta_m$, $\sum_m|\nabla_Y(e_m/|e|)|^2\le\sum_m|\nabla_Ye_m|^2\le CM_j^2N_{B(y_0,2b)}/b^2\le C2^{3j}/b^2$ on the support of $\zeta_j(S)$. Hence, with at most three $j$ contributing at each point and $2^j\le2(1+S)$ there,
$$
\sum_j2^j\sum_m|\nabla_YG_{j,m}|^2\le C\,(1+N_{B(y_0,3b)})^4,\qquad\sum_j2^j\zeta_j(S)^2\ge\tfrac14(1+S)\ge\tfrac14(1+N_{B(y_0,b)}). \tag{5.8}
$$

*Insertion and comparison.* Fix $(j,m)$, $g=G_{j,m}$, and let $\Phi$ be the antisymmetrized product of $\phi$ and $gv$ (Lemma 5.8). $\Phi$ vanishes when an electron lies in the core shell of radius $t_m$ and half-width $\ell=b/(16M_j)$: a spectator there makes $e_m=0$, and the inserted electron lies in $B(c,\beta)$, which misses the collar. On its support at most $S+1<2^{j+2}+1=:K_j$ electrons lie in $B(y_0,t_m)\subset B(y_0,2b)$, and $t_m\in[b,7b/4]$. Lemma 5.17 applies. Its left side dominates $T_{B(y_0,b)}[gv]$, because the supports of $\phi$ and of the spectators are disjoint. By (5.3), the first term on its right is $4\langle gv,(H^{\rm sp}_c-E_0)gv\rangle+4\gamma_\phi\|gv\|^2$. Moving the inserted electron from $c$ to a point of $B(c,\beta)$ changes the smeared field by that of two smeared unit charges, so $(1+\mathcal E^{(N)}_{y_0,4b})^{1/2}\le C(1+\mathcal E_{y_0,4b})^{1/2}$. By IMS with the symmetric multiplier $g\chi$, and since $g^2\chi\cdot\chi((H^{\rm sp}_c-E_0)u-f)=0$,
$$
\langle gv,(H^{\rm sp}_c-E_0)gv\rangle=\operatorname{Re}\langle g^2\chi v,f\rangle+\tfrac12\int|\nabla_Y(g\chi)|^2|u|^2 .
$$
So
$$
T_{B(y_0,b)}[G_{j,m}v]\le4\operatorname{Re}\langle G_{j,m}^2\chi v,f\rangle+4\!\int\!\big(|\nabla G_{j,m}|^2|v|^2+G_{j,m}^2|\nabla\chi|^2|u|^2\big)+C(1+K_j)^3\|G_{j,m}v\|^2+CK_j\!\int\!(1+\mathcal E_{y_0,4b})^{1/2}|G_{j,m}v|^2 .
$$

*Summation.* Multiply by $2^j$ and sum over $(j,m)$. On the left, $|\nabla_i(gv)|^2\ge\tfrac12g^2|\nabla_iv|^2-|\nabla_ig|^2|v|^2$ and (5.8) give at least $\tfrac18\int(1+N_{B(y_0,b)})\sum_{y_i\in B(y_0,b)}|\nabla_iv|^2-C\int(1+N_{B(y_0,3b)})^4|v|^2$. On the right, $\sum_{j,m}2^jG_{j,m}^2=\sum_j2^j\zeta_j^2\le2(1+N_{B(y_0,3b)})$, so the first term is at most $8\|(1+N_{B(y_0,3b)})v\|\,\|f\|\le8C_{\rm cnt}^{1/2}C_f$; the second is at most $C(C_{\rm cnt}+C_\chi)$ by (5.8); since $2^j(1+K_j)^3\le C2^{4j}\le C(1+S)^4$ on the support of $\zeta_j$, the third is at most $CC_{\rm cnt}$; and since $2^jK_j\le C(1+S)^2$, the last is at most $C\int\big((1+N_{B(y_0,3b)})^4+1+\mathcal E_{y_0,4b}\big)|v|^2\le C(C_{\rm cnt}+C_{\rm fld})$. $\square$

Lean: Lemma 5.17 is `ket_insideKinetic_le_excess` (MaskedJetPatchTrial); the collar is `exists_packet_avoiding_collar_interval` (MaskedJetPatchKinetic); Lemma 5.18 is `column_patch_weighted_kinetic_le` (MaskedJetPatchWeightedKinetic) for $\chi=1$ and `collar_patch_weighted_kinetic_le` (MaskedJetCollarResidual) for a mask.

### 5.8 The residual: proof of Theorem 5.3

We write $z_e$ for the trace with mask $b_e$ (so $z=z_\delta$). The results of §§5.1–5.7 are applied at the widths $\delta,\delta/4,\delta/8,\delta/16,\delta/64$, which are among the outputs fixed in §5.2. For $e'\ge2e$ the mask $b_e$ equals $1$ on the support of $b_{e'}$, so $b_{e'}b_eU_k=b_{e'}U_k$; evaluating the continuous representatives at $0$ gives
$$
b_{e'}z_e=z_{e'}\qquad(e'\ge2e). \tag{5.9}
$$
The spectator commutator is $[A_0,b]=-\tfrac12(\Delta_Yb)-\nabla_Yb\cdot\nabla_Y$. For the product mask $b_e$, $|\nabla_{y_i}b_e|\le C\,\mathbf 1\{y_i\in B(c,2e)\}$ and $|\Delta_Yb_e|\le CN_{B(c,2e)}$, and both vanish unless no spectator lies in $B(c,e)$. At fixed $l$ the form norm controls $\|\nabla_Yw\|$ (S1), so $[A_0,b_e]$ is bounded from $\mathcal Q_c$ to $K_1$; the bound depends on $l$, which is harmless below because it is used only to pass to limits at fixed $l$.

Let $\varphi\in C_c^\infty(\mathbb R^{n_k})$ be radial, $\varphi\ge0$, supported in $\{\tfrac12<|X|<1\}$, with $\int\varphi=1$, and $\varphi_s(X)=s^{-n_k}\varphi(X/s)$.

**Lemma 5.19 (the residual identity).** For $e\in\{\delta,\delta/16\}$ there are $C$ and $L_0$ such that for $l\ge L_0$, every $\Gamma$ and $a$: $z_e\in\operatorname{dom}H^{\rm sp}_c$ and
$$
(H^{\rm sp}_c-E_0)z_e=F_e+[A_0,b_e]\,z_{e/4},\qquad\|F_e\|\le C, \tag{5.10}
$$
with $F_e=\tfrac12\Delta_XJ(0)+(\tfrac12\kappa_k^2-\nu)z_e+(b_eg_k)(0)$, where $J$ is the function of Theorem 5.1 for the width $e$ and $(b_eg_k)(0)$ is the value at $0$ of the continuous representative of $b_eg_k$.

*Proof.* Write $b=b_e$ and $U'=b_{e/4}U_k$. Since $b_{e/4}=1$ on a neighbourhood of the support of $\nabla_Yb$, $[A_0,b]U_k=[A_0,b]U'$.

*Annular identity.* Let $\Theta$ be in a core of $H^{\rm sp}_c$ contained in its operator domain. Then $b\Theta$ is an admissible spectator test in (5.4). For a vector $w$ in the form domain, integration by parts in the spectator variables gives $\langle[A_0,b]\Theta,w\rangle=-\langle\Theta,[A_0,b]w\rangle$, hence $\langle A_0(b\Theta),w\rangle=\langle A_0\Theta,bw\rangle-\langle\Theta,[A_0,b]w\rangle$. Test (5.4) with $\varphi_s(X)\,b\Theta$ for $s<r_1$, apply this identity with $w=U'(X)$, and use $bU_k=J$ on $B(0,r_1)$:
$$
\langle(H^{\rm sp}_c-E_0)\Theta,z_s\rangle=\langle\Theta,w_s\rangle,\qquad z_s=\int\varphi_sJ,\qquad w_s=\int\varphi_s\Big(\tfrac12\Delta J-\kappa_k\partial_tJ+(\tfrac12\kappa_k^2-\nu)J+bg_k+[A_0,b]U'\Big),
$$
using $A_0=H^{\rm sp}_c-E_0+\nu$. Since $\Theta$ ranges over a core of the self-adjoint operator $H^{\rm sp}_c$, $z_s\in\operatorname{dom}H^{\rm sp}_c$ and $(H^{\rm sp}_c-E_0)z_s=w_s$.

*Limits at fixed $l$.* As $s\to0$: $z_s\to J(0)=z_e$ by continuity. $D^2J$ is continuous with $\sup\|D^2J\|\le C\|J\|_{H^{k+4}}$ (Lemma 5.14(iii); here the order $k+4$ is used), so $\int\varphi_s\tfrac12\Delta J\to\tfrac12\Delta J(0)$; and $\nabla J(0)=0$ by evenness, so $\|\partial_tJ(X)\|\le|X|\sup\|D^2J\|$ and $\int\varphi_s\partial_tJ\to0$. By Theorem 5.13(b), $bg_k\in H^{k+2}$ near $0$ with bounded norm; since $k+2>n_k/2$, the Fourier argument of Lemma 5.14 shows that $bg_k$ has a continuous representative bounded by $C$ near $0$, so $\int\varphi_sbg_k\to(bg_k)(0)$. By Theorem 5.13(a) for the mask $b_{e/4}$, $U'\in H^{k+2}(B(0,r_3);\mathcal Q_c)$, so $U'$ is continuous into $\mathcal Q_c$ with value $z_{e/4}$ at $0$; since $[A_0,b]$ is bounded from $\mathcal Q_c$ to $K_1$ at fixed $l$, $\int\varphi_s[A_0,b]U'\to[A_0,b]z_{e/4}$. The operator $H^{\rm sp}_c$ is closed, so $z_e\in\operatorname{dom}H^{\rm sp}_c$ and (5.10) holds.

*Bound.* $\|\tfrac12\Delta J(0)\|\le C$, $|\nu|\le C$, $\|z_e\|\le C$ and $\|(bg_k)(0)\|\le C$, all uniformly in $l$, $\Gamma$ and $a$. $\square$

*Proof of Theorem 5.3.* By (5.10) with $e=\delta$ it suffices to bound $\|[A_0,b_\delta]z_{\delta/4}\|$. By the bounds on $\nabla_Yb_\delta$ and $\Delta_Yb_\delta$ and Cauchy–Schwarz over the spectators,
$$
\|[A_0,b_\delta]z_{\delta/4}\|^2\le C\int N_{B(c,2\delta)}^2|z_{\delta/4}|^2+C\int(1+N_{B(c,2\delta)})\sum_i\mathbf 1\{y_i\in B(c,2\delta)\}|\nabla_iz_{\delta/4}|^2 .
$$
The first term is bounded by Proposition 5.4. For the second, apply Lemma 5.18 with $y_0=c$, patch radius $2\delta\ge4r_\eta$, $u=z_{\delta/16}$, $\chi=b_{\delta/4}$ and $\beta'=\delta/4$. By (5.9), $v=\chi u=z_{\delta/4}$, which vanishes when a spectator lies in $B(c,\delta/4)$. By (5.10) with $e=\delta/16$, $(H^{\rm sp}_c-E_0)u=F_{\delta/16}+[A_0,b_{\delta/16}]z_{\delta/64}$, and the last term vanishes unless a spectator lies in $B(c,\delta/8)$, where $\chi=0$; so $\chi((H^{\rm sp}_c-E_0)u-f)=0$ with $f=F_{\delta/16}$, $\|f\|\le C$. Where $\nabla_Y\chi\ne0$ no spectator lies in $B(c,\delta/4)$, so $b_{\delta/8}=1$ there and $|\nabla_Y\chi|^2|u|^2\le CN_{B(c,\delta/2)}|z_{\delta/8}|^2$ by (5.9). The count and field hypotheses of Lemma 5.18 therefore follow from Proposition 5.4 for the traces $z_{\delta/4}$ and $z_{\delta/8}$ and Cauchy–Schwarz. Lemma 5.18 bounds the second term. $\square$

Lean: Theorem 5.3 is `cold_trace_residual` (OneHoleInputs). Lemma 5.19 is `split_forcing` (OneHoleResidualAnnularSplit), assembled from `annular_graph` (OneHoleResidualAnnularReadout), `oneHoleResidualJetBase_average_bound` (OneHoleResidualJetBase), the increment bound of OneHoleResidualSourceStatements (its premise bounds annular averages of the gauged source; the proof above uses the stronger continuity of $b_eg_k$ at $0$, which Theorem 5.13(b) gives) and `exists_commutator_limit` (OneHoleResidualAnnularTranslated); the readout is `exists_closed_graph_residual_of_annular_sequence` and `oneHole_uniform_trace_residual_of_annular_graph` (OneHoleResidualSequenceReadout). The local equation and the kinetic bound for the wider trace are `exterior_forcing` (OneHoleResidualAnnularExteriorSource), `recover_trace` (OneHoleResidualAnnularRecover) and `oneHole_uniform_residual_local_kinetic_of_restored_field` (OneHoleResidualAnnularBudget).

### 5.9 Patch inputs and local budgets: proof of Proposition 5.5

Fix $b_0\in[4r_\eta,\delta]$; this interval is not empty because $16r_\eta\le\delta_*\le\delta$ (§5.2). By Theorems 5.1 and 5.3 and Proposition 5.4, the trace $z$ satisfies the hypotheses of Proposition 5.5: it vanishes when a spectator lies in $B(c,\delta)\supset B(c,b_0)$, $\|z\|\le C$, $z\in\operatorname{dom}H^{\rm sp}_c$ with $\|(H^{\rm sp}_c-E_0)z\|\le C$, and its count and field moments on every patch are bounded.

*Proof of Proposition 5.5.* Constants $C$ below depend only on $C_0,C_{\rm res},C_{\rm fld},C_{\rm cnt}$, $b_0$, $r_\eta$ and the motif. A ball of radius $3b_0$ or $4b_0$ is covered by a fixed number $P$ of balls of radius $b_0$, and $(1+\sum_{p\le P}N_p)^4\le P^4\sum_p(1+N_p)^4$, and the field energy on the larger ball is at most the sum of the field energies on the covering balls; so the fourth count moment and the first field moment on patches of radius $b_0$ give the hypotheses of Lemma 5.18 with $b=b_0\ge4r_\eta$ (for $l$ at least the $L_0$ of that lemma), $\chi=1$, $f=(H^{\rm sp}_c-E_0)u$ and $\beta'=b_0$. Hence, for every $y$,
$$
\int(1+N_{B(y,b_0)})\sum_i\mathbf 1\{y_i\in B(y,b_0)\}|\nabla_iu|^2\le C_1 . \tag{5.11}
$$
For $R\ge0$ the ball $B(c,R)$ is covered by at most $C(1+R^3)$ balls $B(y_p,b_0/4)$.

*Kinetic energy.* $T_{B(c,2D)}[u]\le\sum_pT_{B(y_p,b_0)}[u]\le C(1+D^3)$ by (5.11).

*Field and count.* The restored field energy on $B(c,R)$ is at most the sum of $\mathcal E_{y_p,b_0}$ over the cover, so its expectation is at most $C(1+R^3)$. The smeared field of the spectators alone is the full smeared field minus that of the nuclei and of the electron at $c$; the first has energy at most $C(1+R^3)$ on $B(c,R)$ and the second a bounded energy (§5.6). Hence $\langle\mathcal F_{2D+r_\eta}\rangle_u\le C(1+D^3)$. Next, $\langle\mathcal N_R\rangle_u=\int_{B(0,R)}\langle N_{B(c+v,5r_\eta)}^2\rangle_u\,dv\le C(1+R^3)$, since $5r_\eta\le2b_0$ and a ball of radius $2b_0$ is covered by a fixed number of patches. The count of $B(c,2D+r_\eta)$ is at most the sum of the patch counts.

*Short pairs.* The short kernel is $w=\sum_{\gamma}w_0(\cdot+l\gamma)$ with $w_0=|x|^{-1}-|x|^{-1}*\eta*\eta$; by Newton's theorem $w_0$ vanishes outside $B(0,2r_\eta)$, and $0\le w_0\le|x|^{-1}$ because $|x|^{-1}$ is superharmonic. Both members of a pair in $\mathcal P_{2D}$ lie in $B(c,2D+2r_\eta)$: one lies in $B(c,2D)$ and the other within $2r_\eta$ of it. Cover $B(c,2D+2r_\eta)$ by at most $C(1+D^3)$ balls $B(y_p,b_0/4)$. Each such pair has a member $y_j$ in some ball of the cover, so
$$
\langle\mathcal P_{2D}\rangle_u\le\sum_p\int\sum_j\mathbf 1\{y_j\in B(y_p,b_0/4)\}\sum_{i\ne j}w(y_i-y_j)\,|u|^2 .
$$
Fix $p$, $j$ and all variables except $y=y_i$, and let $\vartheta$ be a cutoff equal to $1$ on $B(y_j,2r_\eta)$, supported in $B(y_j,3r_\eta)$, with $|\nabla\vartheta|\le2/r_\eta$. Hardy's inequality and Cauchy–Schwarz in $y$ give
$$
\int w(y-y_j)|u|^2\,dy\le2\|\vartheta u\|\,\|\nabla_y(\vartheta u)\|\le C\int_{B(y_j,3r_\eta)}\big(|\nabla_iu|^2+|u|^2\big)dy .
$$
Since $y_j\in B(y_p,b_0/4)$ and $3r_\eta\le3b_0/4$, $B(y_j,3r_\eta)\subset B(y_p,b_0)$. For fixed $i$ the number of $j\ne i$ with $y_j\in B(y_p,b_0/4)$ is at most $N_{B(y_p,b_0)}$. Hence
$$
\langle\mathcal P_{2D}\rangle_u\le C\sum_p\int N_{B(y_p,b_0)}\sum_i\mathbf 1\{y_i\in B(y_p,b_0)\}\big(|\nabla_iu|^2+|u|^2\big),
$$
and each term is at most $C_1+\int(1+N_{B(y_p,b_0)})^2|u|^2\le C$ by (5.11) and the count moment, so $\langle\mathcal P_{2D}\rangle_u\le C(1+D^3)$. $\square$

Lean: the inputs for $z$ are `cfinalGD_patchInputs_of_trace_data` (GDGTInputs); Proposition 5.5 is `FieldWeightedJets.masked_column_budgets_of_patch_inputs` (MaskedJetLocalKineticAndPair), with (5.11) from `column_patch_weighted_kinetic_le` (MaskedJetPatchWeightedKinetic).

### 5.10 Nuclear chart regularity: proof of Theorem 5.6

Fix $r_0$ as in Theorem 5.6 and one smooth cutoff $\chi$ with values in $[0,1]$, equal to $1$ on $B(0,r_0)$ and supported in $B(0,2r_0)$; at every nucleus $R$ we use its translate $\chi_R=\chi(\cdot-R)$. Put
$$
B=B(R,2r_0),\qquad B_1=B(R,4r_0),\qquad B_2=B(R,8r_0),\qquad B_3=B(R,16r_0);
$$
then $r_\eta\le r_0/2$ is at most one eighth of the radius of $B_1$. All constants and the size threshold are chosen before $l$, $\Gamma$, $a$ and $R$, and $L_0$ is so large that for $l\ge L_0$ the balls of radius $32r_0$ lift isometrically to Euclidean balls. Spins and the ensemble index are carried along and suppressed; all norms include the corresponding sums.

By Theorem 5.3 and (S1), $z\in\operatorname{dom}H^{\rm sp}_c$, so at fixed $l$ it has two square-integrable derivatives. It is antisymmetric in the spectators and vanishes when a spectator lies in $B(c,\delta)$, both conditions being closed in $K_1$. If $R=c$ on $Q_l$, then $\chi_R\mathcal Sz=0$ and the weighted integral vanishes, because $2r_0\le\delta$. Let $R\ne c$ on $Q_l$. Every supercell translate of $R$ is then a nucleus different from $c$, so the torus distance from $c$ to $R$ is at least $4\rho_c\ge8r_0$: $c\notin B_2$ and $B$ misses $B(c,2r_0)$.

*The weighted $H^1$ bound.* Lemma 5.18 with $\chi=1$, $f=(H^{\rm sp}_c-E_0)z$ and patch radius $2r_0\ge4r_\eta$, whose hypotheses hold by Theorem 5.3 and Proposition 5.4, gives for every ball $B_*$ of radius $2r_0$
$$
\int(1+N_{B_*})\sum_i\mathbf 1\{y_i\in B_*\}|\nabla_iz|^2\le C ;
$$
covering $B_3$ by a fixed number of such balls, $T_{B_3}[z]\le C$. By antisymmetry, $(N-1)\int\mathbf 1\{y_1\in B\}h(Y)|\nabla_1z|^2=\int\sum_i\mathbf 1\{y_i\in B\}h(Y)|\nabla_iz|^2$ for every symmetric $h$, and $N'_B=N_B-1$ when $y_1\in B$. Hence
$$
\int_B\big\|(1+N'_B)^{1/2}\nabla_y\mathcal Sz(y)\big\|^2dy=\int N_B\sum_i\mathbf 1\{y_i\in B\}|\nabla_iz|^2,\qquad\int_B\big\|(1+N'_B)^{1/2}\mathcal Sz(y)\big\|^2dy=\int N_B^2|z|^2 .
$$
The first is bounded by the display above with $B_*=B$, the second by Proposition 5.4.

*Count shells.* Let $\sigma_R$ be a smooth count profile with values in $[0,1]$, equal to $1$ on $B_2$, supported in $B_3$, with derivatives bounded uniformly in $R$ and $|\nabla\sigma_R|^2\le C\sigma_R$ (take $\sigma_R$ the square of a smooth profile), and put $S_R=\sum_i\sigma_R(y_i)$. With $\psi$ as in the proof of Lemma 5.18 let $\tilde\zeta_j(s)=\psi((1+s)/2^j)$, so that $\sum_j\tilde\zeta_j^2\in[1,3]$, and put
$$
p_j=\tilde\zeta_j(S_R),\qquad L_j=2^{j+2},\qquad g=\chi_R\,\mathcal Sz,\qquad G_j=\chi_R\,\mathcal S(p_jz),
$$
functions on $Q_l$ with values in the $L^2$ space $K$ of the remaining $N-2$ spectators. Wherever $p_j$ or one of its derivatives is nonzero,
$$
1+N_{B_2}\le1+S_R<L_j,\qquad L_j\le8(1+S_R).
$$
For $y$ in the support of $\chi_R$, $\sigma_R(y)=1$, so $p_j$ is the function $\tilde\zeta_j(1+S'_R)$ of the remaining spectators alone. Hence for every Fourier mode $\xi\in(l\Lambda)^*$ of $Q_l$ the coefficient of $G_j$ is $\tilde\zeta_j(1+S'_R)$ times that of $g$, and
$$
\|\hat g(\xi)\|^2\le\sum_j\|\hat G_j(\xi)\|^2 . \tag{5.12}
$$
Here $\hat h(\xi)=|Q_l|^{-1/2}\int_{Q_l}e^{-i\xi\cdot y}h(y)\,dy$, so that $\|h\|_{L^2}^2=\sum_\xi\|\hat h(\xi)\|^2$, and $\lambda_\xi=\tfrac12|\xi|^2$.

**Proposition 5.20 (cubic shell bound).** There are $A$ and $L_0$, independent of the nucleus, such that for $l\ge L_0$, every $\Gamma$, $a$, every nucleus $R\ne c$ and every $j\ge0$: $G_j\in H^2(Q_l;K)$ and
$$
\big\|\tfrac12\Delta_yG_j\big\|_{L^2}^2=\sum_\xi\lambda_\xi^2\|\hat G_j(\xi)\|^2\le A\,2^{3j}.
$$

*Proof.* Fix $j$ and write $p=p_j$, $L=L_j$, $v=pz$, $H=H^{\rm sp}_c-E_0$ and $h=Hz$, so $\|h\|\le C$ by Theorem 5.3. We remove a spectator in a cut-off Fourier mode and put it back in a localized orbital. This preserves the number of particles and the hole at $c$, so the one-hole lower bound applies; averaging over sufficiently many orbitals controls the loss from occupied states. It suffices to bound $\sum_\xi\lambda_\xi^2\|\hat G_j(\xi)\|^2$ over every finite set of modes by $AL^3$.

*Removal and replacement.* For a one-particle orbital $f$ (with spin) let $a_f:K_1\to K$ be contraction against $f$ with the factor $\sqrt{N-1}$, and $a_f^*$ its adjoint. Antisymmetric insertion gives
$$
(a_d^*a_fu)(Y)=\sum_{i=1}^{N-1}d(y_i)\int\overline{f(x)}\,u(Y_{i\to x})\,dx ,
$$
where $Y_{i\to x}$ replaces $y_i$ by $x$ and the integral includes the spin sum. For a unit orbital $d$, splitting an exterior power into the orthogonal parts that contain $d$ and that lie in $d^\perp$ gives $\|a_d^*w\|^2=\|w\|^2-\|a_dw\|^2$; in particular $\|a_d^*\|\le\|d\|$.

For a spin basis vector $\mathbf e_s$ let $e_{\xi,s}=|Q_l|^{-1/2}e^{i\xi\cdot y}\mathbf e_s$ and $f=f_{\xi,s}=\chi_Re_{\xi,s}$. Then $\sum_s\|a_fv\|^2=\|\hat G_j(\xi)\|^2$, and for every antisymmetric $u$, Parseval and exchange of labels give
$$
\sum_{\xi,s}\|a_fu\|^2=\int M_\chi|u|^2,\qquad M_\chi=\sum_i\chi_R(y_i)^2\le N_B .
$$

Choose $2L$ orthonormal *donor* orbitals $d_1,\dots,d_{2L}$ of one spin, supported in disjoint balls in $B$, the same for every $\xi,s$: subdivide a fixed cube inside $B$ into $\lceil(2L)^{1/3}\rceil^3$ equal cubes and place a rescaled copy of one smooth unit bump in the inscribed ball of each of the first $2L$ of them. With the one-particle kinetic operator $\mathfrak t=-\tfrac12\Delta$, scaling and disjointness give
$$
\frac1{2L}\sum_t|d_t(x)|^2\le C\,\mathbf 1_B(x),\qquad\|\mathfrak td_t\|^2\le CL^{4/3}.
$$
Put $A_t=a_{d_t}^*a_f$. On the support of $a_fv$ at most $L$ of the remaining spectators lie in $B$, since $p$ vanishes above this count; Bessel's inequality in one coordinate and antisymmetry give $\sum_t\|a_{d_t}a_fv\|^2\le\int N'_B|a_fv|^2\le L\|a_fv\|^2$. The identity for $\|a_d^*w\|^2$ therefore gives
$$
\frac1{2L}\sum_t\|A_tv\|^2\ge\tfrac12\|a_fv\|^2 .
$$

*The lower bound at the original hole.* By the insertion formula, $u_t=A_tv$ still vanishes when a spectator lies in $B(c,2r_0)$, since $d_t$ is supported in $B$. Also $v,u_t\in\operatorname{dom}H$ by (S1): $p$ is smooth, and contraction and insertion against smooth orbitals preserve $H^2$ at fixed $l$. By Lemma 5.8 with $\beta=r_0$ and $\beta'=2r_0$, $\langle u_t,(H+\gamma_0)u_t\rangle\ge0$ with $\gamma_0=\max(\gamma_\phi,0)$. Pairing with $u_t$ and using Cauchy–Schwarz,
$$
\lambda_\xi\|u_t\|\le\|(H+\gamma_0+\lambda_\xi)u_t\| .
$$
Write $H=-\tfrac12\Delta_Y+\mathcal V$, with $\mathcal V$ the multiplication part (potentials and constant). Integrating by parts in the removed coordinate and differentiating the inserted orbital,
$$
(H+\gamma_0+\lambda_\xi)u_t=a^*_{\mathfrak td_t}a_fv-a^*_{d_t}a_{(\mathfrak t-\lambda_\xi)f}v+A_t(ph)+A_t\big[-\tfrac12\Delta_Y,p\big]z+\gamma_0A_tv+[\mathcal V,A_t]v .
$$
With the donor average this bounds $\lambda_\xi^2\|a_fv\|^2$ by twelve times the donor average of the sum of the six squared norms. We sum over a finite set of modes and both spins.

*The first five terms.* By Parseval and $\|a_d^*\|\le\|d\|$, for every $u$,
$$
\sum_{\xi,s}\|a_d^*a_f(pu)\|^2\le\|d\|^2\int M_\chi p^2|u|^2\le L\|d\|^2\|u\|^2 .
$$
For $u=z$ and $d=\mathfrak td_t$ this gives $CL\cdot L^{4/3}\le CL^3$; for $d=d_t$ and $u=h$ or $u=z$ it bounds the residual and shift terms by $CL$.

For the differentiated probe, $a_{(\mathfrak t-\lambda_\xi)f}v$ is the $(\xi,s)$ coefficient of $\nabla\chi_R\cdot\nabla_y\mathcal Sv+\tfrac12(\Delta\chi_R)\mathcal Sv$: the derivative of the plane wave in $(\mathfrak t-\lambda_\xi)f$ transfers to $(\nabla\chi_R)\mathcal Sv$ by parts. The selected derivative of $p$ vanishes on $B$, so Parseval bounds this sum of squares by $C(T_B[z]+\int N_B|z|^2)\le C$.

Finally $[-\tfrac12\Delta_Y,p]z=-\nabla_Yp\cdot\nabla_Yz-\tfrac12(\Delta_Yp)z$. Here $|\nabla_YS_R|^2\le CS_R$ and $|\Delta_YS_R|\le CN_{B_3}$, the first and second derivatives of $p$ with respect to $S_R$ are at most $C/L$ and $C/L^2$, and on their support $M_\chi\le S_R\le L$. Hence $|\Delta_Yp|\le CN_{B_3}/L$, and in the gradient term the factors $M_\chi$ and $|\nabla_YS_R|^2$ are absorbed by $L^{-2}$:
$$
M_\chi\big|[-\tfrac12\Delta_Y,p]z\big|^2\le C\Big(N_{B_3}^2|z|^2+\sum_i\mathbf 1\{y_i\in B_3\}|\nabla_iz|^2\Big).
$$
Integration, Parseval, Proposition 5.4 and $T_{B_3}[z]\le C$ bound the fourth term uniformly.

*The signed change of potential.* Moving spectator $i$ from $y_i$ to $x$ changes the potential by $\varpi_i(x,Y)=\mathcal V(Y_{i\to x})-\mathcal V(Y)$. Put $\mathcal D_i(Y)=\int_{B_1}|\varpi_i(x,Y)|^2\,dx$ (with the spin sum). For every finite set of modes,
$$
\frac1{2L}\sum_t\sum_{\xi,s}\|[\mathcal V,A_t]v\|^2\le C\int(1+N_{B_1})\sum_i\chi_R(y_i)^2\,\mathcal D_i(Y)\,p^2|z|^2 . \tag{5.13}
$$
Indeed, the commutator at a configuration $X$ is $\sum_id_t(X_i)\int\overline{f(y)}\big(\mathcal V(X)-\mathcal V(X_{i\to y})\big)v(X_{i\to y})\,dy$. Cauchy–Schwarz in $i$ costs at most $N_{B_1}(X)$, because the donor is supported in $B\subset B_1$. Apply Bessel's inequality in $y$ before estimating the difference; interchanging $X_i=x$ with $y$ gives $Y=X_{i\to y}$ and $N_{B_1}(X)\le1+N_{B_1}(Y)$, and averaging $|d_t(x)|^2$ over $t$ gives (5.13). The bounds below show that the right side is finite, and reversing the interchange of variables for the nonnegative integrands then justifies the use of Bessel's inequality by Fubini.

For $y=y_i\in B$ and $x\in B_1$ split the kernel as $G_l=G_l^{\eta\eta}+w+\text{constant}$, with $G_l^{\eta\eta}=G_l*\eta*\eta$ and $w$ the short kernel of §5.9, $0\le w(u)\le\mathbf 1\{|u|\le2r_\eta\}|u|^{-1}$ in the torus distance; the difference $G_l-G_l^{\eta\eta}-w$ is harmonic on $Q_l$, hence constant, and the constant cancels in $\varpi_i$. The nuclear potential $V$ is the sum of $Z_{R'}G_l(\cdot-R')$ over the nuclei of $Q_l$. Let $\Phi^\eta$ be the smeared potential of §5.6 for the spectators $Y$, the electron at $c$ and all nuclei, and $\tilde\Phi=\eta*\Phi^\eta$. The contribution of $G_l^{\eta\eta}$ to $\varpi_i$ is exactly
$$
\tilde\Phi(y)-\tilde\Phi(x)-\big(G_l^{\eta\eta}(x-y)-G_l^{\eta\eta}(0)\big),
$$
the last difference removing the selected electron's own contribution to $\tilde\Phi$; all terms that do not involve this electron cancel, and no bare nuclear potential is evaluated at $c$, even when $c$ is a nucleus. Along the segment from $y$ to $x$, which stays in $B_1$, Cauchy–Schwarz in the convolution gives $|\nabla\tilde\Phi|\le\|\eta\|_{L^2}\mathcal E_{R,8r_0}(Y)^{1/2}$, with the field energy $\mathcal E_{R,8r_0}$ of Proposition 5.4. Also $|G_l^{\eta\eta}(x-y)-G_l^{\eta\eta}(0)|\le C|x-y|^2$, because $G_l^{\eta\eta}$ is even and its second derivatives are bounded uniformly in $l$ on the ball of radius $8r_0$ by (2.1). So the squared smooth change is at most $C(1+\mathcal E_{R,8r_0})$; keeping the charge signs, the field is exactly the one of Proposition 5.4.

*The short-range change.* Only charges in $B_2$ contribute to $w$ at $x$ or $y$, since $B_1$ enlarged by $2r_\eta$ lies in $B_2$. List the nuclei in $B_2$ and the spectators in $B_2$ other than $i$ (the electron at $c$ is not in $B_2$), with positions $u_\nu$ and absolute charges $q_\nu$, and put
$$
\Pi_i(t)=\sum_\nu\frac{q_\nu}{|t-u_\nu|},\qquad q_i^*=\sum_\nu q_\nu,\qquad Z_{B_2}=\sum_{R'\in B_2}Z_{R'} .
$$
The list does not depend on $y_i$; $Z_{B_2}$ is bounded uniformly by periodicity; and $q_i^*\le L+Z_{B_2}$ where $p\ne0$, since $1+N_{B_2}<L$ there. The short-range change is at most $\Pi_i(x)+\Pi_i(y)$ in modulus. As $\int_{B_1}|x-u_\nu|^{-2}dx\le\int_{|x|\le12r_0}|x|^{-2}dx$, weighted Cauchy–Schwarz gives $\int_{B_1}\Pi_i(x)^2dx\le C(q_i^*)^2$. So for the terms active in (5.13)
$$
\mathcal D_i(Y)\le C\big(1+\mathcal E_{R,8r_0}(Y)+(L+Z_{B_2})^2+\Pi_i(y_i)^2\big).
$$
For the field use $(1+N_{B_1})M_\chi\le L^2$ on the shell; for the pole integrated in $x$ keep one count, $(1+N_{B_1})M_\chi\le LN_{B_1}$. Proposition 5.4 bounds these contributions to (5.13) by
$$
CL^2\int(1+\mathcal E_{R,8r_0})|z|^2+CL(L+Z_{B_2})^2\int N_{B_1}|z|^2\le CL^3 .
$$

*Hardy at the original position.* The remaining term contains the pole of $\Pi_i$ at $y_i$. First replace the shell weight by a bound independent of $y_i$: $(1+N_{B_1})p^2\le L\,\mathbf 1\{q_i^*\le L+Z_{B_2}\}$. Freeze the other spectators. Since $\Pi_i(y)^2\le q_i^*\sum_\nu q_\nu|y-u_\nu|^{-2}$, Hardy's inequality in the selected variable, $\int|g|^2|y-u|^{-2}\le4\int|\nabla g|^2$ applied to the zero extension of $\chi_R(y_i)z$, gives
$$
\int(1+N_{B_1})p^2\chi_R(y_i)^2\Pi_i(y_i)^2|z|^2\le4L(L+Z_{B_2})^2\int\big|\nabla_i\big(\chi_R(y_i)z\big)\big|^2 .
$$
The sum over $i$ of the right-hand integrals is at most $C(T_B[z]+\int N_B|z|^2)\le C$. This proves the cubic bound for the last term of (5.13).

Combining the six estimates bounds every finite sum of $\lambda_\xi^2\|\hat G_j(\xi)\|^2$ by $CL_j^3=64C\,2^{3j}$. Taking the supremum over finite sets and using $G_j\in L^2$ gives $G_j\in H^2$ and the proposition. $\square$

Lean: `oneHoleNuclear_selected_occupation` (OneHoleNuclearOccupation), `oneHoleNuclear_donors` (OneHoleNuclearDonors), `shell_replacement_vacancy` (SharedTaggedHessianShellTransfer), `oneHoleNuclear_sector_hole_shift` (OneHoleNuclearVacancyShift), `oneHoleNuclear_selected_shell_transfer` (OneHoleNuclearVacancyTransfer), `oneHoleNuclear_original_probe_cost` (OneHoleNuclearOriginalProbe), `oneHoleNuclear_bank_rows` (OneHoleNuclearBankRows), `oneHoleNuclear_cut_modes` (OneHoleNuclearCutModes), `oneHoleNuclear_original_gate_price` (OneHoleNuclearGatePrice), `oneHoleNuclear_gd_selected_rows` (GDSelectedRows), `oneHoleNuclear_signed_profile_cost` (OneHoleNuclearSignedProfile), `oneHoleNuclear_tagged_split` (OneHoleNuclearTaggedSplit), `relocProfile_smearedCoulomb_le` (GibbsFarFieldTagged), `oneHoleNuclear_tagged_price` (OneHoleNuclearTaggedPrice), `oneHoleNuclear_capped_hardy` (OneHoleNuclearCappedHardy), `oneHoleNuclear_tagged_hardy` (OneHoleNuclearTaggedHardy), `oneHoleNuclear_signed_slice` (OneHoleNuclearSignedSlice), `oneHoleNuclear_field_cubic` and `oneHoleNuclear_hardy_cubic` (OneHoleNuclearFieldScale), `oneHoleNuclear_grouped` (OneHoleNuclearGrouped), `oneHoleNuclear_cubic_shells` (OneHoleNuclearCubic), `oneHoleNuclear_gd_cubic` (GDSelectedCubic).

*Proof of Theorem 5.6 from Proposition 5.20.* For $\mu\ge1$ and $\lambda\ge0$,
$$
(1+2\lambda)^{7/4}\le9\big(\mu^{14}+\mathbf 1\{\lambda>\mu^8\}\lambda^2/\mu^2\big):
$$
if $\lambda\le\mu^8$ the left side is at most $(3\mu^8)^{7/4}\le9\mu^{14}$; if $\lambda>\mu^8\ge1$ it is at most $3^{7/4}\lambda^2\lambda^{-1/4}<9\lambda^2/\mu^2$. Apply this with $\lambda=\lambda_\xi$ and $\mu=\mu_j=4^j$ to each term of (5.12):
$$
\|g\|_{H^{7/4}}^2\le\sum_j\sum_\xi(1+|\xi|^2)^{7/4}\|\hat G_j(\xi)\|^2\le9\sum_j2^{28j}\|G_j\|^2+9\sum_j2^{-4j}\big\|\tfrac12\Delta G_j\big\|^2 .
$$
The second sum is at most $9A\sum_j2^{-j}=18A$. For the first, $\|G_j\|^2=\int M_\chi p_j^2|z|^2$ by antisymmetry, and on the support of $p_j$, $2^j<2(1+S_R)\le2(1+N_{B_3})$; since $\sum_jp_j^2\le3$ and $M_\chi\le N_{B_3}$, the first sum is at most $C\int(1+N_{B_3})^{29}|z|^2\le C$ by Proposition 5.4. All constants are independent of $R$, $l$, $\Gamma$ and $a$. $\square$

Lean: Theorem 5.6 is `oneHoleNuclear_gd_regularity` (GDSelectedRegularity), through `cfinalGD_nuclear_of_selected` (GDNuclearOffCentre); the clearance is `oneHoleNuclear_offCentre_torus_clearance` (OneHoleNuclearOffCentreGeometry) and the coincident case `oneHoleNuclear_projected_coincident_chart` (OneHoleNuclearCoincidentChart); the weighted $H^1$ bound is `cfinalGD_nuclear_mass_of_slim_jet` (GDNuclearMass), `oneHoleNuclear_selected_derivative` (OneHoleNuclearSelectedSector) and `oneHoleNuclear_gd_selected_derivative` (GDSelectedDerivative); (5.12) is `oneHoleNuclear_selected_shell_mode` and `oneHoleNuclear_selected_sq_le_shells` (OneHoleNuclearFourierShell); the synthesis is `oneHoleNuclear_uniform_fourier_of_cubic` (OneHoleNuclearShellGrowth), `oneHoleNuclear_selected_fourier_of_high` and `oneHoleNuclear_uniform_selected_fourier` (OneHoleNuclearFourierSynthesis) and `oneHoleNuclear_gd_selected_fourier` (GDSelectedCubic).

## 6. A zero gives a surviving coefficient

### Results of this section

Fix a bad ground sequence in the normal form of Lemma 4.3: centre $c$ with charge $Z\ge0$, separation radius $\varrho$, uniform limit $n$ with $n(c)=0$. For a ground ensemble, a degree $d$, an index $a$ and a mask scale $\sigma>0$, let $b_\sigma v_{d,a}$ be the masked trace of Section 5 at width $\sigma$ (defined once $l$ is at least the size threshold of Theorem 5.1 at width $\sigma$ and degree $d$), built with the mask $b_\sigma$ at the centre $c$ with chart radius $\rho_c=\varrho/4$. Each width $\sigma$ and degree $d$ is a separate application of Section 5, with its own smear and threshold; the masked traces do not depend on the smear (Section 2.4).

**Proposition 6.1** [RETAINED] (surviving coefficient). There are a subsequence, still indexed by $j$, and, fixed before $j$:

1. the chart radius $\rho_c=\varrho/4$, with no nucleus other than $c$ in $B(c,4\rho_c)$, and $N_j\ge2$ for all $j$;
2. a degree $m\ge1$, a mask scale $\delta>0$, an index $a\in\{1,\dots,2m+1\}$ and a floor $\kappa_*>0$ with
$$\|b_\delta v_{j,m,a}\|\ge\kappa_*\qquad\text{for all }j;$$
3. lower degrees vanish at every mask scale: for every $\sigma>0$, every $d<m$ and every $a'$,
$$\|b_\sigma v_{j,d,a'}\|\to0\qquad(j\to\infty).$$

All three properties pass to further subsequences.

The Lean statement asserts the existence of a ground sequence with these properties, its proof producing that sequence from the given one by passing to a tail and a subsequence; it also lets the index $a_j$ depend on $j$. There are only $2m+1$ indices, so a further subsequence makes it constant, which gives item 2.

Lean: `cfinal_surviving_coefficient_all_masks` (CFinalCoefficientAllMasks); its data are the first fields of `CFinalGDRetained` (CFinalGDRetained).

**Used from other sections.** From Section 5: Theorem 5.1 [JET] and Corollary 5.2 [ASYM], item 2, in the following form. For each $\sigma>0$ and $d\ge0$ there are $t_0,C$ and $L_0$ such that for $l\ge L_0$, every ground ensemble and every $a$, $\|b_\sigma v_{d,a}\|\le C$ and, for almost every $0<t\le t_0$,
$$\Big\|\,b_\sigma f_{d,a}(t)-t^de^{-\kappa_dt}\,b_\sigma v_{d,a}\Big\|\le C\,t^{d+3/2},\qquad f_{d,a}(t)=\int_{S^2}Y_{d,a}(\omega)\,F(c+t\omega)\,d\omega. \tag{6.0}$$
From Section 3: the uniform $W^{2,2}$ bound on $\rho_l$ and the density ceiling $\rho_l\le\bar\rho$ (Proposition 3.5(2); $\bar\rho$ is the constant named $U$ there, not the tag potential $U$ of §6.1); the superlinear count tail of Proposition 3.5(6): for every fixed ball $B$ there are $c_0,C_B>0$, depending on its radius, with $\sup\mathbb E\,e^{\,c_0N_B^{5/4}}\le C_B$ for its electron count $N_B$; and the uniform bound on the tag kinetic energy per primitive cell (Proposition 3.5(4)). We also use that $E_0$ is the bottom of the spectrum of $H_l$ on the antisymmetric $N$-electron space with both spins (Section 2.2).

### 6.1 Local objects at the centre

Fix a ground ensemble at size $l$. Write $x$ for the tag position relative to $c$, so $F(x)$ means $F(c+x)$ on the periodic lift, and $n(x)=\|F(x)\|^2=\rho_l(c+x)$ is the density in coordinates relative to $c$. The space $K_1$ carries the ensemble index and the tag spin as component labels. For a tag position $x$ with $c+x$ not a nucleus (in $B(c,\varrho)$: $x\ne0$ if $Z>0$) let $H_x$ be the frozen operator of Section 2.3 at $c+x$: $H_l$ with the tag frozen at $c+x$ and its kinetic energy removed, an operator on the $N-1$ spectators that contains the interaction of the tag with all nuclei. (It is not the spectator operator $H^{\rm sp}_c$ of Section 5, which omits that interaction.) Pointwise statements about $H_x$ below are made at such $x$; the set excluded is null, so integrated statements are unaffected. Its form, shifted by the ground energy, is
$$\mathfrak v_x[v]=\langle v,(H_x-E_0)v\rangle .$$
The part of $H_x$ that depends on $x$ is the tag potential
$$U(x;Y)=\sum_{i}G_l(x-y_i)-\sum_{R}Z_RG_l(x-R),$$
summed over the spectators $y_i$ and over all nuclei $R$ (in coordinates centred at $c$), with $-\Delta G_l=4\pi(\delta-|Q_l|^{-1})$. Since $H_l\Gamma=E_0\Gamma$, the column satisfies the tagged equation
$$\Delta F=2(H_x-E_0)F \tag{6.1}$$
weakly: $\int\Delta\varphi\,F=2\int\varphi\,(H_x-E_0)F$ for smooth $\varphi$ supported in a ball that embeds in $Q_l$. We use the densities
$$T=\sum_i\|\partial_iF\|^2,\quad \tau_{ik}=\operatorname{Re}\langle\partial_iF,\partial_kF\rangle,\quad S=\mathfrak v_x[F(x)],\quad g=\langle F,(\nabla_xU)F\rangle .$$
For almost every $x$ the vector $F(x)$ lies in the form domain of $H_{x'}$ for every $x'$ with $c+x'$ not a nucleus (this form domain is that of the spectator kinetic energy and does not depend on $x'$), and these are integrable functions on bounded sets. Pairing (6.1) with $F$ gives the Rellich identity
$$\tfrac14\Delta n=\tfrac12T+S . \tag{6.2}$$
Differentiating $S$ and using (6.1) once more gives the momentum balance
$$g_i=\partial_i\big(\tfrac14\Delta n\big)-\sum_k\partial_k\tau_{ik} \tag{6.3}$$
in distributions: indeed $\partial_iS=\operatorname{Re}\langle\partial_iF,\Delta F\rangle+g_i$ and $\sum_k\partial_k\tau_{ik}=\frac12\partial_iT+\operatorname{Re}\langle\partial_iF,\Delta F\rangle$. All terms are locally integrable: $F\in H^2(Q_l;K_1)$ by Lemma 3.4, and near the centre $|\nabla_xU|\le C\big(\sum_i|x-y_i|^{-2}+\sum_R|x-R|^{-2}+1\big)$, so $g$ is locally integrable by Hardy's inequality in the tag variable about each spectator and each nucleus, applied to the $H^1$ eigenvectors of Lemma 3.4; the Coulomb terms of $S$ are controlled in the same way. So (6.3) holds tested against smooth compactly supported functions, after one integration by parts.

**Scales.** Let $\varrho$ be the separation radius of $c$. Put
$$\varrho_1=\varrho/4,\qquad\varrho_2=3\varrho/4,\qquad r_\star=\varrho/24,\qquad \mathcal U=B(c,2\varrho),\qquad L_{\mathcal U}=(1+N_{\mathcal U})^2,$$
where $N_{\mathcal U}$ counts the spectators in $\mathcal U$, and the count density $\nu(x)=\langle F(x),L_{\mathcal U}F(x)\rangle$. We take $l$ so large that $B(c,2\varrho)$ embeds in $Q_l$. The *receivers* are the tag positions $z$ with $\varrho_1-r_\star\le|z|\le\varrho_2+r_\star$; they lie at distance at least $5\varrho/24$ from every nucleus.

Lean: `GroundCell.chartColumn` (SlotHarmonicBase), `chart_weak_equation` (SlotChartEquation), `momentum_balance` (MomentumBalance), `ChartSeparated` (ChartCentre), `GroundCell.chartCount` (NuclearFormBound).

### 6.2 The empty-shell form bound

**Lemma 6.2** (empty shells). There are $D$ and $L_0$, depending only on the lattice, the motif and $\varrho$, such that for $l\ge L_0$, every receiver $z$ and every $v$ in the form domain of $H_z$,
$$\mathfrak v_z[v]\ge-\frac{D}{\varrho^2}\,\langle v,L_{\mathcal U}v\rangle . \tag{FB}$$

*Proof.* Put $a'=\varrho/10$ and $B=B(z,2a')\subset\mathcal U$. The ball $B(z,a')$ contains no nucleus. The operators $\mathfrak v_z$ and $L_{\mathcal U}$ act diagonally in the component labels of $K_1$ (the ensemble index and the tag spin), so it suffices to prove (FB) for each label. Fix one, and let $s$ be its tag spin, which is the spin of the electron to be inserted; spectators of the other spin play no role below.

*Partition.* Let $\chi$ be a smooth function, $0\le\chi\le1$, equal to $1$ on $B(z,a')$, supported in $B$, with $|\nabla\chi|^2\le Ca'^{-2}\chi$, and let $k(Y)=\sum_{i:s_i=s}\chi(y_i)$. Choose dyadic cutoffs $D_P(k)$, $P=1,2,4,\dots$, with $\sum_PD_P^2=1$, bounded overlap, $k\le c_1P$ and $P\le c_1(1+k)$ on the support of $D_P$, and $|D_P'|\le C/P$. Then $\sum_P|\nabla_YD_P|^2\le Ca'^{-2}$. On the window $P$ take $J=\lceil4c_1P+4\rceil$ disjoint radial intervals about $z$ inside $[a'/4,3a'/4]$, each of length comparable to $a'/J$. Inside the $i$-th interval take a smaller core interval, and inside the core the support of a normalized radial packet $f_i$ about $z$ with $\langle f_i,-\frac12\Delta f_i\rangle\le C(J/a')^2$. Let $h_i$ be a one-particle function with values in $[0,1]$, zero on the core shell, one outside the $i$-th interval, and $|\nabla h_i|^2\le C(J/a')^2(1-h_i^2)$. Put $b_i(Y)=\prod_{t:s_t=s}h_i(y_t)$. Expanding $\prod_t\big(h_i(y_t)^2+(1-h_i(y_t)^2)\big)=1$ gives $|\nabla_Yb_i|^2\le C(J/a')^2$. On the support of $D_P$ at most $c_1P$ spectators of spin $s$ lie in $B(z,a')$, and each spoils at most one interval, so $\beta:=\sum_ib_i^2\ge J-c_1P\ge J/2$. The normalized cutoffs $\theta_i=b_i/\sqrt\beta$ satisfy $\sum_i\theta_i^2=1$ and $\sum_i|\nabla_Y\theta_i|^2\le\beta^{-1}\sum_i|\nabla_Yb_i|^2\le C(J/a')^2$. The products $\chi_\alpha=D_P\theta_i$ are permutation-invariant, form a squared partition, and
$$\tfrac12\sum_\alpha|\nabla_Y\chi_\alpha|^2\le C\Big(\sum_P|\nabla_YD_P|^2+\sum_PD_P^2(J_P/a')^2\Big)\le Ca'^{-2}(1+N_B)^2,$$
since $J_P\le C(1+k)\le C(1+N_B)$ on the support of $D_P$.

*Insertion.* Fix $\alpha=(P,i)$ and $w=\chi_\alpha v$. The vector $w$ vanishes whenever a spectator of spin $s$ lies in the core shell, and $f_i$ is supported strictly inside it. Hence in the antisymmetrized product $\Psi=\mathcal A(f_i\otimes w)$ (the inserted electron has spin $s$) the terms with different assignments of the inserted electron have disjoint supports separated by a buffer. Their overlaps and their kinetic and potential cross terms vanish, and the variational principle $\langle\Psi,(H_l-E_0)\Psi\rangle\ge0$ reads
$$\|w\|^2\langle f_i,-\tfrac12\Delta f_i\rangle+\int|f_i(x)|^2\,\mathfrak v_x[w]\,dx\ \ge\ 0 .$$
Only the tag potential depends on $x$. The function $U(\cdot;Y)$ is superharmonic away from the nuclei ($\Delta U=-4\pi\sum_i\delta_{y_i}-4\pi/|Q_l|$ there, by neutrality), so its average against the radial probability density $|f_i|^2$ about $z$ is at most $U(z;Y)$ (Lemma 6.3 below gives the exact defect). Therefore $\mathfrak v_z[w]\ge-C(J/a')^2\|w\|^2$.

*Summation.* The IMS formula for the squared partition gives
$$\mathfrak v_z[v]=\sum_\alpha\mathfrak v_z[\chi_\alpha v]-\tfrac12\Big\langle v,\sum_\alpha|\nabla_Y\chi_\alpha|^2v\Big\rangle\ge-Ca'^{-2}\langle v,(1+N_B)^2v\rangle .$$
Since $B\subset\mathcal U$ and $a'=\varrho/10$, this is (FB). $\square$

The bound holds on arbitrary form vectors, and in particular on $F(z)$; it is a statement about $H_l$ and $E_0$ only.

Lean: `GroundCell.emptyShell_form_lower` (EmptyShellBoundary), `shell_form_lower` (EmptyShellForm).

### 6.3 Radial smears and four consequences

Let $\eta$ be a bounded radial probability density supported in $\{\varrho_1\le|y|\le\varrho_2\}$, with radial profile $\tilde\eta$ (an annular averaging density, used only in this section and unrelated to the smear of Section 2.4), and put
$$\Theta(y)=\int_{|y|}^\infty\frac{3\tilde\eta(s)}{s}\,ds .$$
Then $\Theta\ge0$ is radial, supported in $B_{\varrho_2}$, constant equal to $\Theta_0$ on $B_{\varrho_1}$, $\nabla\Theta(y)=-3\eta(y)\,y/|y|^2$ and $\int\Theta=1$. For a radial probability density $\theta$ let
$$K_\theta=\frac1{|\cdot|}-\theta*\frac1{|\cdot|},\qquad m_2(\theta)=\int|y|^2\theta(y)\,dy .$$
Newton's theorem for radial densities gives: $K_\theta\ge0$, $K_\theta$ vanishes outside the support radius of $\theta$, $\nabla K_\theta(y)=-(1-m_\theta(|y|))\,y/|y|^3$ with $m_\theta$ the enclosed mass. For our $\eta$ and $\Theta$, with $c_\eta=\int\eta(y)|y|^{-1}dy$ and $c_3=\int\eta(y)|y|^{-3}dy=\frac{4\pi}3\Theta_0$,
$$K_\eta(y)=\frac1{|y|}-c_\eta,\qquad\nabla K_\Theta(y)=-\frac{y}{|y|^3}+c_3\,y\qquad(|y|\le\varrho_1).$$
Write $\beta_l=2\pi/(3|Q_l|)$.

**Lemma 6.3** (smear of the tag potential). Let $\theta$ be a radial probability density supported in $B_b$, and let $x$ be a tag position with $c+x$ not a nucleus such that $B(x,b)$ contains no nucleus other than possibly $c$ and embeds in $Q_l$. For almost every spectator configuration,
$$\int\theta(y)\,U(x+y;Y)\,dy=U(x;Y)-\sum_iK_\theta(x-y_i)+Z\,K_\theta(x)-\beta_l\,m_2(\theta), \tag{6.4}$$
where $y_i$ is the image of the $i$-th spectator nearest $x$. Moreover, for $0<|x|<r_\star$,
$$x\cdot\nabla(\Theta*U)(x;Y)=x\cdot\nabla_xU(x;Y)-\sum_ix\cdot\nabla K_\Theta(x-y_i)+Z\,x\cdot\nabla K_\Theta(x). \tag{6.5}$$

*Proof.* On $B(x,b)$ each $G_l(\cdot-p)$ equals $1/|\cdot-p|$ (if an image of $p$ lies in the ball) plus a function with constant Laplacian $4\pi/|Q_l|$, that is, a harmonic function plus $\beta_l|\cdot-x|^2$. A radial probability average reproduces harmonic functions at the centre, contributes $\beta_lm_2(\theta)$ on the quadratic, and turns the pole into $1/|x-p|-K_\theta(x-p)$. Summing with charge $+1$ at the $N-1$ spectators and $-Z_R$ at the nuclei, whose total is $-N$, the background coefficient is $(N-1)-N=-1$; nuclei other than $c$ are outside the ball and contribute no $K$ term. (6.5) is the same computation with $\Theta$, differentiated; the quadratic part contributes a constant. $\square$

Lean: `tagged_smear`, `integral_smear_tagPotential` (TagSmear).

Below, $D_\varrho=D/\varrho^2$ with $D$ from (FB). For a form vector $v$ and a tag position $x$ with $c+x$ not a nucleus define the *shifted form*
$$\mathfrak w_x[v]=\mathfrak v_x[v]+\frac{Z}{|x|}\|v\|^2+D_\varrho\langle v,L_{\mathcal U}v\rangle,\qquad W(x)=\mathfrak w_x[F(x)]=S(x)+\frac{Z\,n(x)}{|x|}+D_\varrho\nu(x).$$

**Proposition 6.4** (nuclear form bound). For $l\ge L_0$, every $0<|x|<r_\star$ and every form vector $v$, $\mathfrak w_x[v]\ge0$. In particular $W\ge0$ on $B_{r_\star}$.

*Proof.* Average (FB) at the receivers $z=x+y$ against $\eta(y)\,dy$. The count term does not depend on $z$. By (6.4) with $\theta=\eta$,
$$\int\eta(y)\,\mathfrak v_{x+y}[v]\,dy=\mathfrak v_x[v]-\Big\langle v,\sum_iK_\eta(x-y_i)v\Big\rangle+Z\Big(\frac1{|x|}-c_\eta\Big)\|v\|^2-\beta_lm_2(\eta)\|v\|^2 .$$
The left side is at least $-D_\varrho\langle v,L_{\mathcal U}v\rangle$, and the subtracted terms on the right are nonpositive. $\square$

**Proposition 6.5** (supermean). Let $\theta$ be a radial probability density supported in $B_b$, $|x|+b\le\varrho$, and $c+x$ not a nucleus. Then $\int\theta(y)\,\mathfrak w_{x+y}[v]\,dy=\mathfrak w_x[v]-\mathrm{Def}_\theta(x,v)$ with
$$\mathrm{Def}_\theta(x,v)=\Big\langle v,\sum_iK_\theta(x-y_i)v\Big\rangle+\beta_lm_2(\theta)\|v\|^2\ \ge0 .$$
In particular $\int\theta(y)\,\mathfrak w_{x+y}[v]\,dy\le\mathfrak w_x[v]$. If $\theta_t(y)=t^{-3}\theta(y/t)$, then $t\mapsto t\int\theta_t(y)\,\mathfrak w_{x+y}[v]\,dy$ is concave on $0<t\le(\varrho-|x|)/b$.

*Proof.* The identity is (6.4) for the electron and nuclear terms; the pole $Z/|x+y|$ averages to $Z/|x|-ZK_\theta(x)$, which cancels the term $ZK_\theta(x)$ of (6.4). For concavity, $t\,\mathfrak w_x[v]$ is linear in $t$, $t\,m_2(\theta_t)=t^3m_2(\theta)$ is convex, and
$$t\,K_{\theta_t}(u)=\int\theta(y)\Big(\frac t{|u|}-\frac{t}{\max(|u|,t|y|)}\Big)dy$$
is convex in $t$ because $t\mapsto t/\max(A,tB)$ is concave. $\square$

Lean: `nuclear_form_lower`, `supermean_greenSmear` (NuclearFormBound), `GroundCell.shiftedForm_average_eq`, `GroundCell.shiftedForm_scale_three` (CrossRadiusSupermean).

**Proposition 6.6** (receiver inequality). For $0<|x|<r_\star$ and a form vector $v$ with $\langle v,|\nabla_xU(x)|v\rangle<\infty$,
$$\mathfrak v_x[v]+\langle v,(x\cdot\nabla_xU(x))v\rangle\ \ge\ \Big\langle v,\sum_i k(x,y_i)\,v\Big\rangle-D_\varrho\langle v,L_{\mathcal U}v\rangle,$$
where $k(x,y)=K_\eta(x-y)+x\cdot\nabla K_\Theta(x-y)$ satisfies
$$k(x,y)\ \ge\ \mathbf 1_{|x-y|<\varrho_1}\Big[\frac1{|x-y|}-\frac{x\cdot(x-y)}{|x-y|^3}\Big]-\frac{C}{\varrho}\,\mathbf 1_{|x-y|<\varrho_2}. \tag{6.6}$$

*Proof.* The signed smear $p_x(y)=\eta(y)-x\cdot\nabla\Theta(y)=\eta(y)\big(1+3x\cdot y/|y|^2\big)$ has total mass one, and $p_x\ge\eta/2\ge0$ because $3|x|/|y|\le3r_\star/\varrho_1=\frac12$. For any $f\in W^{1,1}_{\rm loc}$, $\int p_x(y)f(x+y)\,dy=(\eta*f)(x)+x\cdot\nabla(\Theta*f)(x)$. Average (FB) against $p_x$ and use (6.4) and (6.5). The own-nucleus terms combine to
$$Z\big[K_\eta(x)+x\cdot\nabla K_\Theta(x)\big]=Z\Big[\frac1{|x|}-c_\eta-\frac1{|x|}+c_3|x|^2\Big]=-Z\big(c_\eta-c_3|x|^2\big)\le0,$$
since $|x|<\varrho_1\le|y|$ on the support of $\eta$: the pole cancels exactly. With the nonpositive background term this gives the inequality. For the kernel: if $d=|x-y|<\varrho_1$, then $k=\frac1d-\frac{x\cdot(x-y)}{d^3}-c_\eta+c_3\,x\cdot(x-y)$ with $|c_\eta|+c_3|x|d\le C/\varrho$; if $\varrho_1\le d<\varrho_2$, then $K_\eta\ge0$ and $|x\cdot\nabla K_\Theta|\le r_\star/\varrho_1^2$; if $d\ge\varrho_2$ both vanish. $\square$

Applied to $v=F(x)$ (the hypothesis holds at fixed size by Hardy's inequality in the tag), (6.6) gives, for almost every $|x|<r_\star$,
$$S(x)+x\cdot g(x)\ \ge\ \mathcal P(x)-C\nu(x),\qquad\mathcal P(x)=\Big\langle F(x),\sum_i\mathbf 1_{d_i<\varrho_1}\Big[\frac1{d_i}-\frac{x\cdot(x-y_i)}{d_i^3}\Big]F(x)\Big\rangle, \tag{6.7}$$
with $d_i=|x-y_i|$ and $N_{B(c+x,\varrho_2)}\le L_{\mathcal U}$.

**Proposition 6.7** (pair exchange). If $\omega\ge0$ is radial, nonincreasing, and zero outside $B_{r_\star}$, then $\int\omega\,\mathcal P\ge0$.

*Proof.* $\int\omega\mathcal P$ is the integral, against the two-particle density of the ensemble, of $\omega(x)\mathbf 1_{d<\varrho_1}\big[1/d-x\cdot(x-y)/d^3\big]$ over pairs $(x,y)$ of lifts in a common chart, $d=|x-y|$. The two-particle density is symmetric, so we may replace the integrand by its symmetrization in $x\leftrightarrow y$. The identity
$$(\omega(x)x-\omega(y)y)\cdot(x-y)=\tfrac12(\omega(x)+\omega(y))\,d^2+\tfrac12(\omega(x)-\omega(y))(|x|^2-|y|^2)$$
has a nonpositive last term. So the symmetrized integrand is at least $\frac14(\omega(x)+\omega(y))\mathbf 1_{d<\varrho_1}/d\ge0$. $\square$

Lean: `receiver_dipole_lower` (ReceiverDipole), `pair_exchange`, `pair_exchange_gauss_cutoff` (PairExchange).

We also record the two-ball form of the supermean, used for the tangent (Section 6.7) and the cross-radius estimate (Section 6.8).

**Lemma 6.8** (cross-ball supermean). Let $0<r\le s$ with $16s\le r_\star$, and let $l\ge L_0$. Then for almost every $z\in B_s$
$$\int_{B_r}\mathfrak w_x[F(z)]\,dx\ \le\ C_0\,r^2s\,W(z),\qquad\text{hence}\qquad\int_{B_s}\!\int_{B_r}\mathfrak w_x[F(z)]\,dx\,dz\le C_0\,r^2s\int_{B_s}W ,$$
with an absolute constant $C_0$.

*Proof.* Let $\theta$ be a fixed smooth radial probability density supported in $B_3$ and equal to a constant $\theta_0>0$ on $B_2$, and $\theta_t(y)=t^{-3}\theta(y/t)$. Fix $v=F(z)$. By Proposition 6.4, $x\mapsto\mathfrak w_x[v]$ is nonnegative on $B_{r_\star}$. Pick an auxiliary centre $y_0\in B_r$ (almost every point will do) and set $G(t)=t\int\theta_t(y)\,\mathfrak w_{y_0+y}[v]\,dy$, which is nonnegative and, by Proposition 6.5, concave on $(0,2s]$. Hence $G(r)\le2G(s)$ for $r\le s$: concavity on $[r,2s]$ gives $G(s)\ge\frac{2s-s}{2s-r}G(r)\ge\frac12G(r)$. Since $B_r\subset B(y_0,2r)$ and $\theta_r\ge\theta_0r^{-3}$ there,
$$\int_{B_r}\mathfrak w_x[v]dx\le\frac{r^3}{\theta_0}\int\theta_r(y)\mathfrak w_{y_0+y}[v]dy=\frac{r^2}{\theta_0}G(r)\le\frac{2r^2}{\theta_0}G(s)\le\frac{2r^2s}{\theta_0}\,\|\theta\|_\infty s^{-3}\int_{B_{4s}}\mathfrak w_x[v]\,dx .$$
Finally $B_{4s}\subset B(z,5s)$, the density $\theta_{5s/2}$ equals $\theta_0(5s/2)^{-3}$ on $B_{5s}$, and $\mathfrak w_\cdot[v]\ge0$ on $B(z,8s)\subset B_{r_\star}$; so Proposition 6.5 at the centre $z$ gives $\int_{B_{4s}}\mathfrak w_x[v]\,dx\le\theta_0^{-1}(5s/2)^3\,\mathfrak w_z[v]=Cs^3W(z)$. $\square$

Lean: `GroundCell.crossBall_core` (CrossRadiusSupermean), `GroundCell.crossRadius_offDiagonal` (CrossRadiusOffDiagonal); the case $r=s$ is `offDiagonal_form` (SlotSupermean).

**Lemma 6.9** (pairing bound). Let $0<r\le s$ with $16s\le r_\star$, let $\varphi$ be supported in $B_r$ and $h$ in $B_s$, both bounded. Then
$$\Big|\Big\langle\int hF,\ \int\varphi\,(H_x-E_0)F\Big\rangle\Big|\le C\|\varphi\|_\infty\|h\|_\infty\Big[r s^2\Big(\int_{B_s}W\int_{B_r}W\Big)^{1/2}+D_\varrho\Big(s^3r^3\!\int_{B_s}\!\nu\int_{B_r}\!\nu\Big)^{1/2}+Z\Big(s^3\!\int_{B_s}\!n\cdot r^3\!\int_{B_r}\!\frac{n}{|x|^2}\Big)^{1/2}\Big].$$

*Proof.* Write $H_x-E_0=(H_x-E_0+Z/|x|+D_\varrho L_{\mathcal U})-D_\varrho L_{\mathcal U}-Z/|x|$. The first operator has the nonnegative form $\mathfrak w_x$ for $|x|<r_\star$ (Proposition 6.4), so by Cauchy–Schwarz for that form $|\langle F(z),(\dots)F(x)\rangle|\le\mathfrak w_x[F(z)]^{1/2}W(x)^{1/2}$. Integrating against $\bar h(z)\varphi(x)$ and using Cauchy–Schwarz in $(x,z)$ with Lemma 6.8,
$$\int_{B_s}\!\int_{B_r}\mathfrak w_x[F(z)]^{1/2}W(x)^{1/2}\le\Big(C_0r^2s\!\int_{B_s}\!W\Big)^{1/2}\Big(|B_s|\!\int_{B_r}\!W\Big)^{1/2}.$$
The count part is bounded by $D_\varrho\langle F(z),L_{\mathcal U}F(z)\rangle^{1/2}\nu(x)^{1/2}$ and Cauchy–Schwarz on each ball. The pole part is $\langle\int hF,\int\varphi Z|x|^{-1}F\rangle$, bounded by Cauchy–Schwarz on each ball. $\square$

Lean: `crossRadius_stress_pairing_bound` (CrossRadiusPairingBound); `form_pair_bound` (SlotFormPair) is the form Cauchy–Schwarz.


### 6.4 The Gaussian frequency

In Sections 6.4 and 6.5 the centre may be any point $c'$ of the lift with a radius $\varrho'>0$ such that $B(c',\varrho')$ contains no nucleus other than $c'$; its charge $Z'$ is zero if $c'$ is not a nucleus. Sections 6.1–6.3 used nothing else about $c$, so they hold at $c'$ with $\varrho'$ in place of $\varrho$, and we keep writing $c,\varrho,Z$. We work along a ground sequence and write $n_j,F_j,S_j,W_j,\nu_j,T_j,g_j$ for the objects of Section 6.1 at size $l_j$, in coordinates relative to the centre; thus $n_j(x)=\rho_j(c+x)$, with $\rho_j$ the folded density lifted periodically, and $B_r$ is the ball of radius $r$ about $0$, always for $l_j$ beyond the thresholds of Sections 6.2–6.3. Constants depend on the motif, the centre, $\varrho$ and the anchor mass $m_0$ below, never on $j$. At fixed size the column is in $H^1_{\rm loc}$ and every Gaussian integral below converges absolutely by periodicity, so the integrations by parts are justified; we do not repeat this.

Put $k_r(x)=e^{-|x|^2/(2r^2)}$ and, with integrals over $\mathbb R^3$,
$$M_j(r)=\int k_rn_j,\qquad\mathcal N_j(r)=\frac r2\,\partial_r\log\frac{M_j(r)}{r^3},\qquad\mathcal J_j(r)=\int k_r\frac{n_j}{|x|},\qquad\mathcal K_j(r)=\int_{B_{r_\star}}k_r\,\nu_j .$$
We call $\mathcal N_j$ the *frequency*. Since $\partial_rM_j=r^{-3}\int|x|^2k_rn_j\ge0$, $\mathcal N_j\ge-\frac32$. The density ceiling gives $M_j(r)\le B_0r^3$ with $B_0=(2\pi)^{3/2}\bar\rho$. The centre is *anchored* along the sequence if for some $m_0>0$
$$\int_{B_{\varrho/96}}n_j=\int_{B(c,\varrho/96)}\rho_j\ge m_0\quad\text{for all }j,\qquad\text{hence}\qquad M_j(r)\ge m_0\,e^{-(\varrho/96)^2/(2r^2)} . \tag{6.8}$$

**Lemma 6.10** (Gaussian identities). Drop the index $j$, and let $R_2=\int k_r\|x\cdot\nabla F\|^2$ and $\mathcal E=\int\|\nabla(k_r^{1/2}F)\|^2$. Then
$$\int k_r(T+2S)=\frac{M\mathcal N}{r^2},\qquad\int k_r\operatorname{Re}\langle F,x\cdot\nabla F\rangle=M\mathcal N,\qquad\mathcal E=\frac{M}{r^2}\Big(\frac{\mathcal N}2+\frac34\Big)-2\int k_rS,$$
$$r\,\mathcal N'=\frac{2\,(MR_2-\mathcal N^2M^2)}{M^2}+\frac{2r^2}{M}\int k_r\,(2S+x\cdot g),\qquad MR_2\ge(\mathcal N M)^2 .$$

*Proof.* Let $\mu_p=\int|x|^pk_rn$, so $\mathcal N=\mu_2/(2r^2M)-\frac32$. By (6.2), $T+2S=\frac12\Delta n$, and $\Delta k_r=(|x|^2/r^4-3/r^2)k_r$ gives the first identity. The second follows from $\operatorname{Re}\langle F,x\cdot\nabla F\rangle=\frac12x\cdot\nabla n$ and $\operatorname{div}(k_rx)=(3-|x|^2/r^2)k_r$. Expanding $\nabla(k_r^{1/2}F)=k_r^{1/2}(\nabla F-xF/(2r^2))$ and using the first two gives the third. For the derivative, $M'=\mu_2/r^3$ and $\mu_2'=\mu_4/r^3$, so
$$r\mathcal N'+2\mathcal N^2=\frac92-\frac{4\mu_2}{r^2M}+\frac{\mu_4}{2r^4M}=\frac{r^2}{2M}\int\Big(\frac{|x|^2}{r^2}-1\Big)k_r\,\Delta n ,$$
where the last step uses $\Delta[(|x|^2/r^2-1)k_r]=r^{-2}(9-8|x|^2/r^2+|x|^4/r^4)k_r$. Pairing the momentum balance (6.3) with $k_rx$ and using (6.2) gives
$$\frac14\int\Big(\frac{|x|^2}{r^2}-1\Big)k_r\Delta n=\frac{R_2}{r^2}+\int k_r(2S+x\cdot g),$$
and the two displays combine to the formula for $r\mathcal N'$. Finally $(M\mathcal N)^2=\big(\int k_r\operatorname{Re}\langle F,x\cdot\nabla F\rangle\big)^2\le MR_2$ by Cauchy–Schwarz. $\square$

Lean: `GroundCell.freqEnergy_identities` (FrequencyEnergy), `frequency_cauchy_schwarz`, `GroundCell.frequency_derivative_ge` (FrequencyCauchySchwarz), `GroundCell.freqLower_moment` (FrequencyDerivativeMoment).

Fix a smooth radial nonincreasing $\chi$ equal to $1$ on $B_{r_\star/2}$ and to $0$ off $B_{r_\star}$, and put $\omega_r=k_r\chi$ and $\varepsilon_r=C\,e^{-r_\star^2/(16r^2)}$.

**Lemma 6.11** (frequency derivative). For $0<r\le1$ and every $j$,
$$\mathcal N_j'(r)\ \ge\ \frac{2r}{M_j}\Big[\int\omega_rW_j-Z\mathcal J_j-C\mathcal K_j-\varepsilon_r\Big],\qquad\int k_rS_j\ \ge\ -Z\mathcal J_j-D_\varrho\mathcal K_j-\varepsilon_r . \tag{6.9}$$

*Proof.* By Lemma 6.10, $\mathcal N'\ge(2r/M)\int k_r(2S+x\cdot g)$. Split $k_r=\omega_r+k_r(1-\chi)$. *Near part.* By (6.7) and Proposition 6.7 ($\omega_r$ is radial, nonincreasing and zero off $B_{r_\star}$),
$$\int\omega_r(2S+x\cdot g)\ge\int\omega_rS+\int\omega_r\mathcal P-C\int\omega_r\nu\ge\int\omega_rW-Z\!\int\omega_r\frac n{|x|}-(D_\varrho+C)\!\int\omega_r\nu ,$$
and $\omega_r\le k_r\mathbf 1_{B_{r_\star}}$. *Far part.* Write $2S=\frac12\Delta n-T$ by (6.2) and $\int k_r(1-\chi)x\cdot g$ by (6.3) as integrals of $\Delta n$ and $\tau$ against derivatives of $k_r(1-\chi)x$; move the Laplacian onto the weight. The result is a sum of integrals of $n$, $T$ and $|\tau|\le T$ against weights supported in $|x|\ge r_\star/2$ and bounded by $Cr^{-4}(1+|x|^2/r^2)^2k_r$. Split $k_r=e^{-|x|^2/(4r^2)}\,e^{-|x|^2/(8r^2)}\,e^{-|x|^2/(8r^2)}$. On $|x|\ge r_\star/2$ the first factor is at most $e^{-r_\star^2/(16r^2)}$; the second absorbs the polynomial prefactor, since there $r^{-4}\le16r_\star^{-4}(|x|^2/r^2)^2$ and so $r^{-4}(1+|x|^2/r^2)^2e^{-|x|^2/(8r^2)}\le C(r_\star)$; the third is at most $e^{-|x|^2/8}$ for $r\le1$ and is used to sum over primitive cells; the per-cell mass $q$ and the per-cell tag kinetic bound of Proposition 3.5(4) give $|\text{far part}|\le\varepsilon_r$. The second inequality of (6.9) is the same split applied to $\int k_rS$, with $S=W-Zn/|x|-D_\varrho\nu\ge-Zn/|x|-D_\varrho\nu$ on $B_{r_\star}$ (Proposition 6.4). $\square$

Lean: `frequency_derivative_lower` (FrequencyDerivativeLower), `frequency_stress_tail` (FrequencyTails), `frequency_form_lower` (FrequencyBounds).

**Lemma 6.12** (pole and count). For $0<r\le1$ and every $j$ (index dropped),
$$\frac{r\mathcal J}M\le C\sqrt{\mathcal N+\tfrac32}+Cr+Cr\Big(\frac{\mathcal K+\varepsilon_r}{M}\Big)^{1/2},\qquad \int k_r\frac{n}{|x|^2}\le4\mathcal E, \tag{6.10}$$
$$\mathcal K\le C\Big(1+\log\frac{B_0}{M}\Big)^{8/5}M . \tag{6.11}$$

*Proof.* Hardy's inequality for the $K_1$-valued function $k_r^{1/2}F$ gives $\int k_rn/|x|^2\le4\mathcal E$, and Cauchy–Schwarz gives $\mathcal J^2\le M\int k_rn/|x|^2\le4M\mathcal E$. Lemma 6.10 and (6.9) give $\mathcal E\le M(\mathcal N+\frac32)/(2r^2)+2Z\mathcal J+2D_\varrho\mathcal K+2\varepsilon_r$. With $X=r\mathcal J/M$ this reads $X^2\le2(\mathcal N+\frac32)+8ZrX+8r^2(D_\varrho\mathcal K+\varepsilon_r)/M$, hence $X\le8Zr+\big(2(\mathcal N+\frac32)+8r^2(D_\varrho\mathcal K+\varepsilon_r)/M\big)^{1/2}$.

For (6.11) split the count at a level $p\ge0$: $\nu\le(1+p)^2n+\langle F,L_{\mathcal U}\mathbf 1_{N_{\mathcal U}>p}F\rangle$. The integral of the second term over $B_{r_\star}$ is the ground expectation of $\sum_i\mathbf 1\{x_i\in B(c,r_\star)\}(1+N^{(i)}_{\mathcal U})^2\mathbf 1\{N^{(i)}_{\mathcal U}>p\}$, where $N^{(i)}_{\mathcal U}$ counts the other electrons in $\mathcal U$. This is at most $\mathbb E[(1+N)^3\mathbf 1_{N>p}]\le Ce^{-c_0p^{5/4}/2}$ for the count $N$ of all electrons in the fixed ball $\mathcal U$, by the count tail of Proposition 3.5(6). Hence $\mathcal K\le(1+p)^2M+Ce^{-c_0p^{5/4}/2}$. Take $p=\big((2/c_0)\log(CB_0/M)\big)^{4/5}$, which makes the last term at most $M$. $\square$

Lean: `freqAsm_pole_hardy` (FrequencyCeilingAssembly), `freqEnergy_energy_upper` (FrequencyEnergy), `countBound_split`, `countBound_log`, `countBound_ball` (FrequencyCountBound).

**Proposition 6.13** (frequency ceiling). Let the centre be anchored along the sequence, (6.8). There are $r_{\rm f}>0$, $j_0$, $N_*$ and $C$, and for each $b\ge1$ constants $C_b$ and $\kappa_b>0$, such that for $j\ge j_0$ and $0<t\le r_{\rm f}$ (and $bt\le r_\star/2$ where $b$ occurs):

- (F1) $-\frac32\le\mathcal N_j(t)\le N_*$, $\ M_j(t)\ge C^{-1}t^{3+2N_*}$ and $M_j(2t)\le2^{3+2N_*}M_j(t)$;
- (F2) $\mathcal N_j'(t)\ge\kappa_b\,\dfrac t{M_j(t)}\displaystyle\int_{B_{bt}}W_j-C$;
- (F3) $\displaystyle\int_{B_{bt}}\nu_j\le C_b\,(1+|\log t|)^{8/5}M_j(t)$;
- (F4) $t\,\mathcal J_j(t)\le CM_j(t)$, $\ t^2\displaystyle\int_{B_{bt}}T_j\le C_bM_j(t)$ and $\ t^2\displaystyle\int_{B_{bt}}\frac{n_j}{|x|^2}\le C_bM_j(t)$;
- (F5) $\displaystyle\int_{B_{bt}}n_j\ge\tfrac12M_j(t)$ for one fixed $b=b_0$.

*Proof.* Let $R=1$. We bound $\mathcal N_j$ on $(0,R]$ and then put $r_{\rm f}=\min(R/2,r_\star/2)$, so that the radii $2t$ and $\sqrt2t$ used below for $t\le r_{\rm f}$ lie in $(0,R]$. For $0<r\le R$: by (6.8), $\varepsilon_r/M_j(r)\le Ce^{-r_\star^2/(16r^2)+(\varrho/96)^2/(2r^2)}$; since $r_\star=\varrho/24$ the exponent is $-\varrho^2/(18432\,r^2)$, so $\varepsilon_r/M_j\le C$. Drop $\int\omega_rW_j\ge0$ in (6.9) and insert (6.10):
$$\mathcal N_j'(r)\ge-C\sqrt{\mathcal N_j+\tfrac32}-Cr\Big(1+\frac{\mathcal K_j}{M_j}\Big). \tag{6.12}$$
*Bootstrap.* Put $\lambda=\log(R/r)$, $Y(\lambda)=\log(B_0r^3/M_j(r))\ge0$ and $z=Y'+3=2\mathcal N_j+3\ge0$ (primes in $\lambda$). Then $z'=Y''=-2r\mathcal N_j'(r)$. Since $\log(B_0/M_j)=Y+3\log(1/r)\le C(1+\lambda+Y)$, (6.11) and (6.12) give, with $r\le e^{-\lambda}$ and $\sqrt z\le1+z$,
$$z'\le Ce^{-\lambda}z+Ce^{-\lambda}+Ce^{-2\lambda}(1+\lambda+Y)^{8/5}.$$
The initial data are bounded uniformly in $j$: $Y(0)\le C$ by (6.8), and $z(0)\le C$ because $\partial_rM_j(R)\le C\bar\rho$ and $M_j(R)\ge m_0e^{-(\varrho/96)^2/2}$. Since $\int_0^\infty Ce^{-s}ds<\infty$, Gronwall's inequality gives $z(\lambda)\le C\big(1+\int_0^\lambda e^{-2s}(1+s+Y(s))^{8/5}ds\big)$, and then $Y(\lambda)\le Y(0)+\int_0^\lambda z$. If $Y\le Ce^{a\lambda}$ with $a>0$ and $\frac85a\ne2$, these give $Y\le C(1+\lambda+e^{a'\lambda})$ with $a'=\frac85a-2$; we use this only for $a=2$ and $a=\frac65$. By (6.8), $Y\le C+(\varrho/96)^2e^{2\lambda}/(2R^2)$, so $a=2$ is allowed; then $a'=\frac65$, and then $a''=-\frac2{25}<0$, which gives $z\le C$ and $Y\le C(1+\lambda)$. Hence $\mathcal N_j\le N_*$ on $(0,R]$.

*Consequences.* Integrating $\partial_r\log M_j=(3+2\mathcal N_j)/r$ from $t$ to $R$ and from $t$ to $2t\le R$ gives the two mass bounds in (F1). Then $\log(B_0/M_j(t))\le C(1+|\log t|)$, so (6.11) and $k_t\ge e^{-b^2/2}$ on $B_{bt}$ give (F3). In (6.9), $\omega_t\ge e^{-b^2/2}$ on $B_{bt}$ when $bt\le r_\star/2$, and the remaining terms are bounded below by $-C$: $t\mathcal J_j/M_j\le C$ by (6.10), $\varepsilon_t/M_j\le C$, and $t\mathcal K_j/M_j\le Ct(1+|\log t|)^{8/5}\le C$ by (6.11) and the bound on $\log(B_0/M_j(t))$. This is (F2). Next, (6.10) gives $t\mathcal J_j\le CM_j$, and then $\mathcal E\le CM_j/t^2$; Lemma 6.10 gives $\int k_tT=M\mathcal N/t^2-2\int k_tS\le CM_j/t^2$ by (6.9) and (6.11), and $\int k_tn/|x|^2\le4\mathcal E$; restricting to $B_{bt}$ costs $e^{b^2/2}$, which is (F4). For (F5), $\int_{|x|>bt}k_tn_j\le e^{-b^2/4}M_j(\sqrt2t)\le e^{-b^2/4}2^{(3+2N_*)/2}M_j(t)$, which is at most $\frac12M_j(t)$ for $b$ large, and $k_t\le1$. $\square$

Lean: `frequency_ceiling`, `frequency_form_lower`, `count_ball`, `pole_moment` (FrequencyBounds); `frequency_bootstrap_uniform` (FrequencyBootstrapUniform).

### 6.5 Every ball is an anchor

Return to the bad sequence in the normal form of Lemma 4.3, with folded densities $\rho_j\to n$ uniformly; we lift $\rho_j$ and $n$ periodically to $\mathbb R^3$. In this section and the next, balls $B(p,s)$ and the limit $n$ are in physical coordinates.

**Lemma 6.14** (anchors). Every ball $B\subset\mathbb R^3$ has $\int_Bn>0$. Consequently, for every centre $c'$ and radius $\varrho'$ as in Section 6.4 there is $m_0>0$ with $\int_{B(c',\varrho'/96)}\rho_j\ge m_0$ for all large $j$, and Proposition 6.13 applies at $c'$ along the sequence.

*Proof.* Let $\mathcal R$ be the set of nuclei, a discrete set, and $\Sigma=\{p\in\mathbb R^3\setminus\mathcal R:\int_{B(p,s)}n>0\text{ for all }s>0\}$, which is $\operatorname{supp}n\setminus\mathcal R$. It is closed in $\mathbb R^3\setminus\mathcal R$, and nonempty because $\int_Qn=q>0$ while $\mathcal R$ is null. It is open: let $p\in\Sigma$, let $a$ be half the distance from $p$ to $\mathcal R$, and let $|c'-p|<a/192$. Then $B(c',a)$ contains no nucleus, so $c'$ with $\varrho'=a$ and $Z'=0$ is a centre as in Section 6.4. Since $B(p,a/192)\subset B(c',a/96)$ and $\rho_j\to n$ uniformly, $\int_{B(c',a/96)}\rho_j\ge\frac12\int_{B(p,a/192)}n>0$ for large $j$. Proposition 6.13 (F1) and (F5) at $c'$ give $\int_{B(c',b_0t)}\rho_j\ge c\,t^{3+2N_*}$ for small $t$ and large $j$, and the uniform limit gives $\int_{B(c',b_0t)}n>0$ for every small $t$. So $c'\in\Sigma$, and $B(p,a/192)\subset\Sigma$. The complement of a discrete set in $\mathbb R^3$ is connected, so $\Sigma=\mathbb R^3\setminus\mathcal R$, and every ball meets $\Sigma$. The second statement follows from uniform convergence. $\square$

The argument uses Proposition 6.13 at points that are not nuclei; it is the same statement with $Z'=0$. In particular the centre $c$ of the bad sequence is anchored, and from here on Proposition 6.13 holds at $c$ for $j\ge j_0$.

Lean: `punctured_cell_isConnected`, `interstitial_propagation` (AnchorPropagation); `anchor` (FrequencyBounds); `anchor_of_frequency_ceiling` (FrequencyAnchor).

### 6.6 The limit frequency

Let $M(r)=\int k_r(x)\,n(c+x)\,dx$ and $\mathcal N(r)=\frac r2\partial_r\log(M(r)/r^3)$ be the Gaussian mass and frequency of the limit density at $c$.

**Lemma 6.15** (limit frequency). There is $C_1$ such that, for $j\ge j_0$:

1. $M_j\to M$ and $\partial_rM_j\to\partial_rM$ uniformly on compact subsets of $(0,r_{\rm f}]$, so $\mathcal N_j\to\mathcal N$ there;
2. $\mathcal N_j(r)+C_1r$ and $\mathcal N(r)+C_1r$ are nondecreasing on $(0,r_{\rm f}]$;
3. the limit $\ell=\lim_{r\to0}\mathcal N(r)$ exists, $0\le\ell\le N_*$, and $M(\beta r)/M(r)\to\beta^{3+2\ell}$ for every $\beta>0$;
4. with $\mathfrak A(r)=M(r)/r^{3+2\ell}$, $\mathfrak A(r)\le e^{2C_1s}\mathfrak A(s)$ for $0<r<s\le r_{\rm f}$;
5. (window) for $b\ge1$: if $0<r<s$ with $2s\le r_{\rm f}$ and $2bs\le r_\star/2$, then the first bound below holds; if $0<r$ with $2r\le r_{\rm f}$ and $2br\le r_\star/2$, then the second holds:
$$\int_r^s\frac{t}{M_j(t)}\int_{B_{bt}}W_j\,dt\le C_b\big[\mathcal N_j(s)-\mathcal N_j(r)+C_1s\big],\qquad\frac{r^2}{M_j(r)}\int_{B_{br}}W_j\le C_b\big[\mathcal N_j(2r)-\mathcal N_j(r)+C_1r\big].$$

*Proof.* (1) $|M_j(r)-M(r)|\le(2\pi)^{3/2}r^3\|\rho_j-n\|_\infty$, similarly for the derivative, and $M\ge m_0e^{-(\varrho/96)^2/(2r^2)}>0$. (2) is (F2) with $W_j\ge0$, and passes to the limit by (1). (3) A bounded function that is nondecreasing up to $C_1r$ has a limit at $0$; $\ell\le N_*$ by (F1). Integrating $\partial_t\log M=(3+2\mathcal N)/t$ from $r$ to $\beta r$ gives the mass ratio. If $\ell<0$, then $\mathcal N<\ell/2$ near $0$ and $M(r)/r^3\to\infty$, contradicting $M(r)\le B_0r^3$. (4) $\partial_t\log \mathfrak A=2(\mathcal N-\ell)/t\ge-2C_1$ by (2) and (3). (5) The first bound is (F2) integrated over $[r,s]$. For the second, integrate (F2) over $[r,2r]$: there $B_{br}\subset B_{bt}$ and $M_j(t)\le M_j(2r)\le CM_j(r)$ by monotonicity and (F1), so the integrand is at least $C^{-1}(r/M_j(r))\int_{B_{br}}W_j$. $\square$

Lean: `limit_frequency` (FrequencyBounds), `freqLimit_of_bounds` (FrequencyLimit).

From here on $\mathfrak A(r)=M(r)/r^{3+2\ell}$; after Proposition 6.18 we write $m=\ell$.

### 6.7 The harmonic tangent

A *tangent diagonal* is a pair of sequences $r_i\downarrow0$, $j_i\to\infty$ such that
$$\mathcal N_{j_i}(2^kr_i)\to\ell\ \text{ for every }k\in\mathbb Z,\qquad M_{j_i}(r_i)/M(r_i)\to1 .$$

**Lemma 6.16** (diagonals). Let $r_i\downarrow0$ and let $\mathcal T_i\subset\mathbb N$ be infinite sets. There are $j_i\in\mathcal T_i$ such that $(r_i,j_i)$ is a tangent diagonal.

*Proof.* For fixed $i$, the finitely many conditions $|\mathcal N_j(2^kr_i)-\mathcal N(2^kr_i)|\le1/i$ for $|k|\le i$, $2^kr_i\le r_{\rm f}$, and $|M_j(r_i)/M(r_i)-1|\le1/i$ hold for all large $j$ by Lemma 6.15(1). Choose $j_i\in\mathcal T_i$ beyond them and beyond $j_{i-1}$. Since $\mathcal N(2^kr_i)\to\ell$, the diagonal has the required limits. $\square$

Lean: `exists_tangentDiagonal` (TangentDiagonalExists), `exists_tangentDiagonal_extremal` (TangentTraceAssembly).

Along a tangent diagonal put
$$F_i^*(\xi)=\Big(\frac{r_i^3}{M_{j_i}(r_i)}\Big)^{1/2}F_{j_i}(r_i\xi),\qquad\Lambda_i(\varphi,h)=\Big\langle\int h(\zeta)F_i^*(\zeta)\,d\zeta,\ \int\varphi(\xi)F_i^*(\xi)\,d\xi\Big\rangle$$
for $\varphi,h\in L^2(\mathbb R^3)$ with compact support. $\Lambda_i$ is linear in $\varphi$, conjugate-linear in $h$, Hermitian ($\Lambda_i(h,\varphi)=\overline{\Lambda_i(\varphi,h)}$) and positive ($\Lambda_i(\varphi,\varphi)\ge0$).

**Lemma 6.17** (tangent data). Along a tangent diagonal, for every $b\ge1$ and large $i$:

1. $\int_{B_b}\|F_i^*\|^2\le e^{b^2/2}$ and $\int_{B_b}\|\nabla F_i^*\|^2\le C_b$;
2. $\int e^{-|\xi|^2/(2\beta^2)}\|F_i^*(\xi)\|^2d\xi\to\beta^{3+2\ell}$ for every $\beta>0$;
3. $\Lambda_i(\Delta\varphi,h)\to0$ for all $\varphi,h\in C_c^\infty(B_b)$.

*Proof.* (1) The first bound is $k_{r_i}\ge e^{-b^2/2}$ on $B_{br_i}$; the second is (F4), since $\int_{B_b}\|\nabla F_i^*\|^2=r_i^2M_{j_i}(r_i)^{-1}\int_{B_{br_i}}T_{j_i}$.

(2) The integral equals $M_{j_i}(\beta r_i)/M_{j_i}(r_i)=\exp\int_{r_i}^{\beta r_i}(3+2\mathcal N_{j_i}(t))\,dt/t$. For $t\in[2^kr_i,2^{k+1}r_i]$, Lemma 6.15(2) traps $\mathcal N_{j_i}(t)$ between $\mathcal N_{j_i}(2^kr_i)-2^{k+1}C_1r_i$ and $\mathcal N_{j_i}(2^{k+1}r_i)+2^{k+1}C_1r_i$, both of which tend to $\ell$. So $\mathcal N_{j_i}\to\ell$ uniformly on $[\min(1,\beta)r_i,\max(1,\beta)r_i]$, which gives the limit.

(3) This is the harmonicity of the tangent. Drop $i$ and write $r,j$; put $\varphi_r=\varphi(\cdot/r)$, $h_r=h(\cdot/r)$. Changing variables and using the tagged equation (6.1) with the test $\varphi_r$,
$$\Lambda(\Delta\varphi,h)=\frac{2}{M_j(r)\,r}\Big\langle\int h_rF_j,\ \int\varphi_r\,(H_x-E_0)F_j\Big\rangle .$$
Both tests are supported in $B_{br}$, and $16br\le r_\star$ for large $i$. The pairing bound, Lemma 6.9 with both radii equal to $br$, gives
$$|\Lambda(\Delta\varphi,h)|\le C\,b^3\|\varphi\|_\infty\|h\|_\infty\Big[\frac{r^2}{M_j}\int_{B_{br}}W_j+D_\varrho\frac{r^2}{M_j}\int_{B_{br}}\nu_j+Z\,r\Big(\frac1{M_j}\int_{B_{br}}n_j\Big)^{1/2}\Big(\frac{r^2}{M_j}\int_{B_{br}}\frac{n_j}{|x|^2}\Big)^{1/2}\Big].$$
The first term is at most $C_b[\mathcal N_j(2r)-\mathcal N_j(r)+C_1r]$ by the window bound, Lemma 6.15(5), and this tends to $0$ along the diagonal. The second is at most $C_bD_\varrho r^2(1+|\log r|)^{8/5}$ by (F3). In the third, the first factor is at most $e^{b^2/4}$ and the second is bounded by (F4), so the term is $O(r)$. $\square$

Lean: `tangentColumn_tangentData` (TangentColumnData); for (3), `khtPackage` (TangentHarmonicInterface), assembled by `slot_harmonic_harm` (SlotHarmonicAssembly) from `slot_harmonic_of_inputs`, `diagonal_form_vanish` (SlotHarmonic), `scaled_pairing_bound` (SlotPairingBound), `scaled_kinetic`, `pole_square`, `diagonal_count_vanish` (SlotLocalBounds) and `chart_weak_equation` (SlotChartEquation).

Fix a smooth radial probability density $\theta$ supported in $B_1$, put $\theta_\rho(y)=\rho^{-3}\theta(y/\rho)$, and let $P_a(\xi)=|\xi|^mY_{m,a}(\xi/|\xi|)$ for an integer $m$. Fix a smooth $\mu\ge0$ on $(0,\infty)$, not identically zero, supported in $[1,2]$, and put
$$\psi_{d,a}(\xi)=\mu(|\xi|)\,Y_{d,a}(\xi/|\xi|),\qquad I_d=\int_0^\infty\mu(t)t^{d+2}dt>0,\qquad\gamma_d=\int_0^\infty e^{-t^2/2}t^{2d+2}dt,\qquad h_d=\frac{I_d^2}{\gamma_d}.$$

**Proposition 6.18** (scalar harmonic tangent). Every tangent diagonal has a subsequence along which $\Lambda_i(\varphi,h)\to\Lambda(\varphi,h)$ for all compactly supported $\varphi,h\in L^2$. For every such limit, $\ell=m$ is an integer, and there is a Hermitian positive semidefinite matrix $(c_{ab})_{a,b\le2m+1}$ with $\gamma_m\operatorname{tr}c=1$ and
$$\Lambda(\varphi,h)=\sum_{a,b}c_{ab}\int\varphi P_a\ \overline{\int hP_b}\qquad\text{in particular}\qquad\sum_a\Lambda(\psi_{m,a},\psi_{m,a})=h_m .$$

*Proof.* *Limit.* By Cauchy–Schwarz and Lemma 6.17(1), $|\Lambda_i(\varphi,h)|\le e^{b^2/2}\|\varphi\|_2\|h\|_2$ for supports in $B_b$. A diagonal subsequence over a countable set dense in each $L^2(B_b)$ gives convergence for all compactly supported $\varphi,h\in L^2$. The limit $\Lambda$ is sesquilinear, Hermitian, positive, bounded on $L^2(B_b)^2$ for each $b$, and $\Lambda(\Delta\varphi,h)=0=\Lambda(h,\Delta\varphi)$ for test functions by Lemma 6.17(3) and Hermitian symmetry.

*Mollifier invariance.* For a test function $\varphi$ and $\rho>0$, $\varphi-\theta_\rho*\varphi=\Delta\Phi$ with $\Phi=-(4\pi)^{-1}K_{\theta_\rho}*\varphi$, because $\Delta K_{\theta_\rho}=-4\pi(\delta-\theta_\rho)$; and $\Phi$ is a test function because $K_{\theta_\rho}$ is integrable and vanishes outside $B_\rho$ (Section 6.3). Hence $\Lambda(\varphi,h)=\Lambda(\theta_\rho*\varphi,h)=\Lambda(\varphi,\theta_\rho*h)$, and by density for all compactly supported $\varphi,h\in L^2$.

*Kernel.* Put $\Gamma(\xi,\zeta)=\Lambda(\theta_\rho(\cdot-\xi),\theta_\rho(\cdot-\zeta))$. Since $\theta_{\rho'}*\theta_\rho(\cdot-\xi)=\theta_\rho*\theta_{\rho'}(\cdot-\xi)$, invariance shows that $\Gamma$ does not depend on $\rho$. It is continuous, Hermitian, and $|\Gamma(\xi,\zeta)|^2\le d(\xi)d(\zeta)$ with $d(\xi)=\Gamma(\xi,\xi)\ge0$, by positivity. Writing $\theta_\rho*\varphi=\int\varphi(\xi)\theta_\rho(\cdot-\xi)d\xi$ as an $L^2$-valued integral gives the representation $\Lambda(\varphi,h)=\iint\varphi(\xi)\overline{h(\zeta)}\Gamma(\xi,\zeta)\,d\xi\,d\zeta$, and the same computation gives the mean-value identity
$$\Gamma(\xi,\zeta)=\int\theta_\rho(x-\xi)\,\Gamma(x,\zeta)\,dx\qquad\text{for every }\rho>0, \tag{6.13}$$
and likewise in $\zeta$. Moreover $\int\Delta\varphi(\xi)\Gamma(\xi,\zeta)d\xi=\Lambda(\Delta\varphi,\theta_\rho(\cdot-\zeta))=0$.

*Diagonal.* For $\phi\in C_c(B_b)$, $\big|\int\phi\|F_i^*\|^2-\int\phi\|\theta_\rho*F_i^*\|^2\big|\le C_b\|\phi\|_\infty\|F_i^*-\theta_\rho*F_i^*\|_{L^2(B_b)}\le C_b\|\phi\|_\infty\rho$ by Lemma 6.17(1). Also $\|\theta_\rho*F_i^*(\xi)\|^2=\Lambda_i(\theta_\rho(\cdot-\xi),\theta_\rho(\cdot-\xi))\to d(\xi)$ boundedly. Letting $i\to\infty$ and then $\rho\to0$, $\|F_i^*\|^2\to d$ against $C_c$ functions. By Lemma 6.17(2) at $\sqrt2\beta$ the Gaussian tails $\int_{|\xi|>R}e^{-|\xi|^2/(2\beta^2)}\|F_i^*\|^2\le Ce^{-R^2/(4\beta^2)}$ are uniformly small, so
$$\int e^{-|\xi|^2/(2\beta^2)}d(\xi)\,d\xi=\beta^{3+2\ell}\qquad(\beta>0). \tag{6.14}$$

*Growth.* By (6.13) in both variables, the bound on $|\Gamma|$, and Jensen's inequality,
$$d(\xi)=\iint\theta_\rho(x-\xi)\theta_\rho(y-\xi)\Gamma(x,y)\le\Big(\int\theta_\rho(x-\xi)\sqrt{d(x)}\,dx\Big)^2\le\|\theta\|_\infty\rho^{-3}\int_{B_\rho(\xi)}d .$$
For $|\xi|\le\rho$, $\int_{B_\rho(\xi)}d\le e^{1/2}\int e^{-|x|^2/(8\rho^2)}d=e^{1/2}(2\rho)^{3+2\ell}$ by (6.14). Hence $d(\xi)\le C\rho^{2\ell}$ for $|\xi|\le\rho$, and $d(\xi)\le C|\xi|^{2\ell}$.

*Classification.* Fix $\zeta$ and let $f=\Gamma(\cdot,\zeta)$, so $|f|\le C_\zeta\rho^\ell$ on $B_{2\rho}$. By (6.13), $f=\theta_\rho*f$, so $\partial^\alpha f=(\partial^\alpha\theta_\rho)*f$ and $|\partial^\alpha f(\xi)|\le C\rho^{-|\alpha|}C_\zeta(2\rho)^\ell$ for $|\xi|\le\rho$. Letting $\rho\to\infty$, $\partial^\alpha f=0$ for $|\alpha|>\ell$: $f$ is a polynomial of degree at most $\ell$. Since $|f(\xi)|\le C_\zeta|\xi|^\ell$, all its homogeneous parts of degree $<\ell$ vanish. So $f$ is zero or homogeneous of degree exactly $\ell$, and it is harmonic because $\int\Delta\varphi f=0$. By (6.14), $d\not\equiv0$, so some section is nonzero: $\ell=m$ is an integer and every $\Gamma(\cdot,\zeta)$ lies in the span of $P_1,\dots,P_{2m+1}$. By Hermitian symmetry so does $\overline{\Gamma(\xi,\cdot)}$; as the $P_a$ are real, $\Gamma(\xi,\zeta)=\sum c_{ab}P_a(\xi)P_b(\zeta)$ with $c$ Hermitian, and positive semidefinite because $\Lambda$ is positive. Inserting into (6.14) at $\beta=1$ and using orthonormality of the $Y_{m,a}$ gives $\gamma_m\operatorname{tr}c=1$. Finally $\int\psi_{m,a}P_{a'}=I_m\delta_{aa'}$, so $\Lambda(\psi_{m,a},\psi_{m,a})=I_m^2c_{aa}$ and the sum is $I_m^2/\gamma_m$. $\square$

Lean: `exists_tangent_limit` (HarmonicTangent/Limit), `tangentKernel_spec` (HarmonicTangent/Spec), `diagonal_growth_global` (HarmonicTangent/Classification), `tangentKernel_gauss` (HarmonicTangent/Gaussian), `scalar_harmonic_tangent` (HarmonicTangent/FinalClassification).

From here on $m=\ell\ge0$ and $\mathfrak A(r)=M(r)/r^{3+2m}$. For each $j$, $a\le2m+1$ and $r>0$ put
$$u_{j,a}(r)=r^{-m}\int\psi_{m,a}(\xi)\,F_j(r\xi)\,d\xi\in K_1,\qquad H_j(r)=\sum_a\|u_{j,a}(r)\|^2,\qquad \mathfrak A_j(r)=\frac{M_j(r)}{r^{3+2m}} .$$

**Corollary 6.19** (trace limit). With $h=h_m$,
$$\lim_{r\to0}\ \limsup_{j\to\infty}\frac{H_j(r)}{\mathfrak A(r)}=\lim_{r\to0}\ \liminf_{j\to\infty}\frac{H_j(r)}{\mathfrak A(r)}=h .$$

*Proof.* Let $\Lambda^{(j,r)}$ be the Gram functional of $(r^3/M_j(r))^{1/2}F_j(r\cdot)$. Scaling gives $H_j(r)=\mathfrak A_j(r)\sum_a\Lambda^{(j,r)}(\psi_{m,a},\psi_{m,a})$, and $\mathfrak A_j(r)/\mathfrak A(r)\to1$ for fixed $r$. Suppose there are $\epsilon>0$ and $r_i\downarrow0$ with $\limsup_j\sum_a\Lambda^{(j,r_i)}(\psi_{m,a},\psi_{m,a})>h+\epsilon$. Let $\mathcal T_i$ be the infinite set of $j$ where the sum exceeds $h+\epsilon$. Lemma 6.16 gives a tangent diagonal with $j_i\in\mathcal T_i$, and Proposition 6.18 along a subsequence gives $\sum_a\Lambda(\psi_{m,a},\psi_{m,a})=h$, a contradiction. The lower bound is the same with $\liminf$ and $h-\epsilon$. $\square$

Lean: `exists_tiiLimit_unconditional`, `kht_crossRadiusH_div_limit_data` (TangentTraceAssembly), `TangentPhysical.sum_tangentForm_crossRadiusTest_re` (TangentAngularTrace).

### 6.8 The cross-radius estimate and a positive mass limit

For an index $a$ put $\chi_a(\xi)=P_a(\xi)\,g(|\xi|)$ with $g(\rho)=\int_\rho^\infty t^{1-m}\mu(t)\,dt$. Then $\chi_a$ is smooth, supported in $B_2$, and since $\nabla P_a\cdot\xi=mP_a$ and $\Delta P_a=0$,
$$\Delta\chi_a=-\big[(m+3)\mu(|\xi|)+|\xi|\mu'(|\xi|)\big]Y_{m,a}=-\operatorname{div}(\xi\,\psi_{m,a})-m\,\psi_{m,a}. \tag{6.15}$$
Lean: `compactPrimitive_smooth`, `compactPrimitive_laplacian` (CompactPrimitive).

At fixed $j$, $u_{j,a}(r)=r^{-m-3}\int\psi_{m,a}(x/r)F_j(x)\,dx$ is differentiable in $r$, and differentiating the test function and using (6.15) and then (6.1) with the test $\chi_a(\cdot/r)$,
$$r\,\partial_ru_{j,a}(r)=r^{-m}\int\Delta\chi_a(\xi)\,F_j(r\xi)\,d\xi=2\,r^{2-m}\int\chi_a(\xi)\,\big[(H_x-E_0)F_j\big](r\xi)\,d\xi. \tag{6.16}$$
Lean: `radialMoment_hasDerivAt_of_local` (CrossRadiusDerivative).

Let $e_j(t)=t^2M_j(t)^{-1}\int_{B_t}W_j$, and $s_{\rm f}=\min(r_{\rm f}/4,r_\star/32)$.

**Lemma 6.20** (cross-radius estimate). For $j\ge j_0$, $0<r\le s\le s_{\rm f}$ and indices $a,b$,
$$\big|\langle u_{j,b}(s),\,r\partial_ru_{j,a}(r)\rangle\big|\le C\sqrt{\mathfrak A_j(r)\mathfrak A_j(s)}\Big[\sqrt{r/s}\,\sqrt{e_j(2r)\,e_j(2s)}+r\Big]. \tag{6.17}$$
Consequently, with $\bar{\mathfrak A}_j=\sup_{[r,s]}\mathfrak A_j$,
$$\|u_{j,a}(r)-u_{j,a}(s)\|^2\le C\bar{\mathfrak A}_j\Big[\int_{2r}^{2s}e_j(t)\frac{dt}t+e_j(2s)+s\Big]. \tag{6.18}$$

*Proof.* By (6.16) and $u_{j,b}(s)=s^{-m-3}\int\psi_{m,b}(z/s)F_j(z)dz$, the left side of (6.17) is $2r^{-1-m}s^{-3-m}$ times the pairing of Lemma 6.9 with $\varphi=\chi_a(\cdot/r)$ supported in $B_{2r}$ and $h=\psi_{m,b}(\cdot/s)$ supported in $B_{2s}$; here $32s\le r_\star$. We bound the three terms of Lemma 6.9, using doubling (F1) in the form $\int_{B_{2t}}W_j\le Ce_j(2t)M_j(t)/t^2$ and $M_j(t)=\mathfrak A_j(t)t^{3+2m}$. The form term gives
$$r^{-m}s^{-1-m}\Big(\int_{B_{2s}}W_j\int_{B_{2r}}W_j\Big)^{1/2}\le Cr^{-1-m}s^{-2-m}\big(M_j(r)M_j(s)\big)^{1/2}\sqrt{e_j(2r)e_j(2s)}=C\sqrt{\mathfrak A_j(r)\mathfrak A_j(s)}\sqrt{r/s}\sqrt{e_j(2r)e_j(2s)} .$$
The count term, by (F3), is at most $Cr^{1/2-m}s^{-3/2-m}(1+|\log r|)^{8/5}(M_j(r)M_j(s))^{1/2}=C\sqrt{\mathfrak A_j(r)\mathfrak A_j(s)}\,r^2(1+|\log r|)^{8/5}\le C\sqrt{\mathfrak A_j(r)\mathfrak A_j(s)}\,r$. The pole term, by $\int_{B_{2s}}n_j\le e^2M_j(s)$ and (F4), is at most $Cr^{-1/2-m}s^{-3/2-m}(M_j(r)M_j(s))^{1/2}=C\sqrt{\mathfrak A_j(r)\mathfrak A_j(s)}\,r$.

For (6.18), $D(t)=u_{j,a}(t)-u_{j,a}(s)$ satisfies $\|D(r)\|^2=-2\int_r^s\operatorname{Re}\langle u_{j,a}(t)-u_{j,a}(s),t\partial_tu_{j,a}(t)\rangle\,dt/t$. Apply (6.17) at the pairs $(t,t)$ and $(t,s)$:
$$\|D(r)\|^2\le C\bar{\mathfrak A}_j\int_r^s\Big[e_j(2t)+t+\sqrt{t/s}\sqrt{e_j(2t)e_j(2s)}+t\Big]\frac{dt}t .$$
By Cauchy–Schwarz in $dt/t$, $\int_r^s\sqrt{t/s}\sqrt{e_j(2t)}\,dt/t\le\big(\int_{2r}^{2s}e_j\,dt/t\big)^{1/2}$, and $2xy\le x^2+y^2$ gives (6.18). $\square$

Lean: `crossRadiusDerivative_holds` (CrossRadiusDerivativeBound), `crossRadius_stress_pairing_bound` (CrossRadiusPairingBound), `crossRadiusIntegrated_holds` (CrossRadiusIntegrated).

Let $\varepsilon(s)=\sup\{|\mathcal N(\sigma)-\mathcal N(\rho)|:0<\rho\le\sigma\le4s\}+s$; then $\varepsilon(s)\to0$ as $s\to0$, because $\mathcal N\to m$.

**Lemma 6.21** (limsup form). For $0<r<s\le s_{\rm f}$ and every $a$,
$$\limsup_{j\to\infty}\|u_{j,a}(r)-u_{j,a}(s)\|^2\le C\,\mathfrak A(s)\,\varepsilon(s).$$

*Proof.* By the window bound, Lemma 6.15(5) with $b=1$, $\int_{2r}^{2s}e_j\,dt/t\le C[\mathcal N_j(2s)-\mathcal N_j(2r)+C_1s]$. The second window bound at radius $2s$ (allowed, since $4s\le r_{\rm f}$ and $4s\le r_\star/2$) gives $e_j(2s)\le C[\mathcal N_j(4s)-\mathcal N_j(2s)+C_1s]$. By Lemma 6.15(1) the right sides converge to the same expressions for $\mathcal N$, which are at most $C\varepsilon(s)$, and $\bar{\mathfrak A}_j\to\sup_{[r,s]}\mathfrak A\le e^{2C_1s}\mathfrak A(s)$ by Lemma 6.15(4). Insert into (6.18). $\square$

Lean: `crossRadius_energy_facts` (CrossRadiusEnergyFacts), `crossRadiusABove` (CrossRadiusUpper).

**Proposition 6.22** (positive mass limit). $\mathfrak A(r)\to \mathfrak A_0$ as $r\to0$, with $0<\mathfrak A_0<\infty$. Moreover $m\ge1$.

*Proof.* Let $\mathcal H(r)=\limsup_j H_j(r)^{1/2}$. By the triangle inequality in $\bigoplus_aK_1$ and Lemma 6.21, $|\mathcal H(r)-\mathcal H(s)|\le C\sqrt{\mathfrak A(s)\varepsilon(s)}$ for $r<s\le s_{\rm f}$. By Corollary 6.19 there is $s_1\le s_{\rm f}$ with $\frac h2\mathfrak A(s)\le\mathcal H(s)^2\le2h\mathfrak A(s)$ for $s\le s_1$; $\mathfrak A(s)>0$ because $M(s)>0$. Hence $|\mathcal H(r)-\mathcal H(s)|\le C'\sqrt{\varepsilon(s)}\,\mathcal H(s)$. Choose $s_2\le s_1$ with $C'\sqrt{\varepsilon(s)}\le\frac12$ for $s\le s_2$. Then $\frac12\mathcal H(s_2)\le\mathcal H(r)\le\frac32\mathcal H(s_2)$ for $r<s_2$, and for $r,r'<s\le s_2$, $|\mathcal H(r)-\mathcal H(r')|\le3C'\sqrt{\varepsilon(s)}\,\mathcal H(s_2)\to0$ as $s\to0$. So $\mathcal H(r)\to\mathcal H_0\in(0,\infty)$. Corollary 6.19 gives $\mathcal H(r)^2/\mathfrak A(r)\to h$, so $\mathfrak A(r)\to\mathcal H_0^2/h=:\mathfrak A_0>0$.

If $m=0$, then $\mathfrak A(r)=M(r)/r^3=\int e^{-|\xi|^2/2}n(c+r\xi)\,d\xi\to(2\pi)^{3/2}n(c)=0$ by continuity and boundedness of $n$, a contradiction. $\square$

Lean: `crossRadius_positive_limit_of_relative_error` (CrossRadiusLimit), `crossRadiusALimit_holds` (CrossRadiusALimit); `gaussMass_div_cube`, `one_le_degree_of_zero` (ContactDegree).

### 6.9 Mask selection and the surviving coefficient

**Lemma 6.23** (mask loss). For each $0<s\le s_{\rm f}$ there is $C_s$ such that for $j\ge j_0$, every $a$ and every $\delta>0$,
$$\|(1-b_\delta)\,u_{j,a}(s)\|^2\le C_s\,\delta^{3/2}.$$

*Proof.* As multiplication operators, $0\le1-b_\delta\le\mathbf 1_E$ with $E$ the event that some spectator lies in $B(c,2\delta)$. By Cauchy–Schwarz, $\|\mathbf 1_Eu_{j,a}(s)\|^2\le Cs^{-2m-3}\int_{B_{2s}}\|\mathbf 1_EF_j\|^2$. The integral is the ground expectation of $\sum_i\mathbf 1\{x_i\in B(c,2s)\}\mathbf 1\{\text{another electron in }B(c,2\delta)\}\le N_V\mathbf 1\{N_{W}\ge1\}$, with $N_V,N_W$ the electron counts of $V=B(c,2s)$ and $W=B(c,2\delta)$. By Cauchy–Schwarz it is at most $(\mathbb EN_V^2)^{1/2}\,\mathbb P(N_W\ge1)^{1/2}\le C\,(\mathbb EN_W)^{1/2}\le C(\bar\rho\,|W|)^{1/2}\le C\delta^{3/2}$, using the count tail and the density ceiling of Proposition 3.5. $\square$

Lean: `crossRadiusExtraction9_holds` (CrossRadiusExtraction), `holeInd_le_configCountE` (CrossRadiusExtractionCount).

**Lemma 6.24** (averaged traces). For each $\sigma>0$ and degree $d\ge0$ there are $C_\sigma$ and $r_\sigma>0$ such that for $j\ge j_0(\sigma,d)$, every $a$ and $0<r\le r_\sigma$,
$$\Big\|\,b_\sigma u^{(d)}_{j,a}(r)-I_d\,b_\sigma v_{j,d,a}\Big\|\le C_\sigma\,r,\qquad u^{(d)}_{j,a}(r)=r^{-d}\int\psi_{d,a}(\xi)F_j(r\xi)\,d\xi .$$

*Proof.* In polar coordinates $u^{(d)}_{j,a}(r)=r^{-d}\int_0^\infty\mu(\tau)\tau^2f_{d,a}(r\tau)\,d\tau$, where $f_{d,a}$ is the angular component of (6.0) for $F_j$. Hence
$$b_\sigma u^{(d)}_{j,a}(r)-I_db_\sigma v_{j,d,a}=r^{-d}\!\int\mu(\tau)\tau^2\big[b_\sigma f_{d,a}(r\tau)-(r\tau)^de^{-\kappa_dr\tau}b_\sigma v_{j,d,a}\big]d\tau+\int\mu(\tau)\tau^{d+2}\big(e^{-\kappa_dr\tau}-1\big)d\tau\ b_\sigma v_{j,d,a}.$$
For $2r\le t_0$, (6.0) bounds the first term by $Cr^{3/2}$ and $\|b_\sigma v_{j,d,a}\|\le C$ bounds the second by $C\kappa_dr$. $\square$

Lean: `oneHole_coefficient_step_of_trace` (CrossRadiusCoefficientOfTrace).

*Proof of Proposition 6.1.* Item 1 is Lemma 4.3. By Proposition 6.22, $m\ge1$ and $\mathfrak A(s)\to \mathfrak A_0>0$. We write $u_{j,a}=u^{(m)}_{j,a}$ and $h=h_m$.

*Selection of $s$ and $\delta$.* By Corollary 6.19 and Lemma 6.21 choose $s\le s_{\rm f}$ with
$$\liminf_jH_j(s)\ge\tfrac34h\mathfrak A(s),\qquad(2m+1)\,C\,\mathfrak A(s)\,\varepsilon(s)\le\tfrac1{12}h\mathfrak A(s),$$
and then $\delta>0$ with $(2m+1)C_s\delta^{3/2}\le\frac1{12}h\mathfrak A(s)$ (Lemma 6.23). Put $L=\frac1{12}h\mathfrak A(s)>0$. For $r\le s$, $u_{j,a}(s)=b_\delta u_{j,a}(r)+b_\delta(u_{j,a}(s)-u_{j,a}(r))+(1-b_\delta)u_{j,a}(s)$ and $\|b_\delta\|\le1$ give
$$H_j(s)\le3\sum_a\|b_\delta u_{j,a}(r)\|^2+3\sum_a\|u_{j,a}(r)-u_{j,a}(s)\|^2+3\sum_a\|(1-b_\delta)u_{j,a}(s)\|^2 .$$
Taking $\liminf_j$ and using Lemmas 6.21 and 6.23, $\liminf_j\sum_a\|b_\delta u_{j,a}(r)\|^2\ge\frac14h\mathfrak A(s)-2L=L$ for every $0<r\le s$.

*The coefficient.* By Lemma 6.24 at $(\delta,m)$, $\sum_a\|b_\delta u_{j,a}(r)\|^2\le2I_m^2\sum_a\|b_\delta v_{j,m,a}\|^2+2(2m+1)C_\delta^2r^2$. Fix $r\le\min(s,r_\delta)$ with $2(2m+1)C_\delta^2r^2\le L/2$. For large $j$ the left side is at least $3L/4$, so $\sum_a\|b_\delta v_{j,m,a}\|^2\ge L/(8I_m^2)$, and some index $a_j$ has
$$\|b_\delta v_{j,m,a_j}\|\ge\kappa_*:=\Big(\frac{L}{8(2m+1)I_m^2}\Big)^{1/2}.$$
One index occurs for infinitely many $j$; pass to that subsequence. This gives item 2.

*Lower degrees.* Let $d<m$, $\sigma>0$ and an index $a'$. By Cauchy–Schwarz, $\|u^{(d)}_{j,a'}(t)\|^2\le t^{-2d}\|\psi_{d,a'}\|_2^2\,t^{-3}\int_{B_{2t}}n_j\le Ct^{-2d-3}M_j(t)=C\mathfrak A_j(t)\,t^{2(m-d)}$, so $\limsup_j\|b_\sigma u^{(d)}_{j,a'}(t)\|\le C\,t^{m-d}$ for small $t$, since $\mathfrak A$ is bounded near $0$. With Lemma 6.24, $\limsup_jI_d\|b_\sigma v_{j,d,a'}\|\le C_\sigma t+Ct^{m-d}$ for every small $t>0$. Since $m-d\ge1$ and $I_d>0$, $\|b_\sigma v_{j,d,a'}\|\to0$. This holds along every subsequence, which gives item 3. Items 2 and 3 are inherited by subsequences. $\square$

Lean: `crossRadiusMaskSelection_of_integrated` (CrossRadiusMaskSelection), `oneHole_lower_masked_trace_tendsto` (CrossRadiusCoefficientStep), `cfinal_surviving_coefficient_all_masks` (CFinalCoefficientAllMasks).

## 7. The two-hole column and its conormal tail

**Results of this section.**
[TWOCOL] consists of Proposition 7.1 (the two-tag column and its equation), Proposition 7.2 (the exterior form: lower bound,
comparison, jets, IMS and weight identities, second-tag form fields, multipliers and locality, change of width), Lemma 7.3
(multiplier bounds, the weight rule, the tag increments and the potentials $B$, $W_y$), Lemma 7.4 (the basic energy bound),
Proposition 7.5 (count and field moments) and Proposition 7.6 (the tested lifted equation, ungauged and gauged).
[TAIL] is Theorem 7.7. Lemma 7.8 (Hardy-type inequalities) is also used in Sections 9 and 10.

**Used from other sections.** The setting of Section 2 (the supercell Hamiltonian $H_l$, its ground ensembles, the periodic
Coulomb kernel); the count tail of Proposition 3.5(1) (exponential moments of the number of electrons in a ball of the
fixed radius of that proposition, uniformly in $l$, the ensemble and the position of the ball). Nothing else.

**Standing data.** Fix a contact point $c$ with charge $Z\ge 0$ ($Z=0$ if $c$ is interstitial), a nucleus $R\neq c$ with
charge $\zeta>0$, and radii $r_0,s_0>0$ such that $B(c,4r_0)$ and $B(R,4s_0)$ are disjoint and contain no nucleus other than
$c$ (if $c$ is a nucleus) and $R$. Put $x=$ first tag $-\,c$, $y=$ second tag $-\,R$, $r=|x|$, $s=|y|$, $e=y/s$.
Throughout, "constant" means a number that depends only on the motif, on the standing data and on the parameters fixed
in the statement at hand before $l$; it never depends on $l$, on the ground ensemble, on the point of the chart, on the
regularization parameter $\tau$ of §7.5, or on the difference steps of §7.7. $C$ denotes such a constant and may change
from line to line. We use the periodic Coulomb kernel $G_l$ of $Q_l$ normalized so that $G_l(z)-|z|^{-1}$ is smooth near
$0$; thus $-\Delta G_l=4\pi(\delta_0-|Q_l|^{-1})$ on $Q_l$.

### 7.1 The two-tag column and its equation

**Ground ensembles and the spectator space.** A ground ensemble is as in Section 2.2: $\Gamma=\sum_\alpha\lambda_\alpha|\Psi_\alpha\rangle
\langle\Psi_\alpha|$ with $\lambda_\alpha\ge 0$, $\sum_\alpha\lambda_\alpha=1$, orthonormal $\Psi_\alpha$ in the ground
eigenspace, $H_l\Psi_\alpha=E_0\Psi_\alpha$, and $\Gamma$ invariant under primitive translations. We take $N\ge2$. The equation of
Proposition 7.1 uses only $H_l\Psi_\alpha=E_0\Psi_\alpha$; the moment bounds of §7.3, which rest on Proposition 3.5, use the
invariance as well. Since the Coulomb potential of $Q_l$ is $\Delta$-bounded with relative bound
zero, $H_l$ is self-adjoint on $H^2$ and $\Psi_\alpha\in H^2$ (Kato's theorem, [M. Reed, B. Simon, Methods of Modern
Mathematical Physics II, Academic Press 1975, Section X.2]; the proof applies on the torus because $G_l\in L^2(Q_l)$). Let $K$ be the $L^2$ space of functions $\xi(\alpha,\tau_1,\tau_2,q)$, where $\alpha$ is the ensemble index,
$\tau_1,\tau_2$ are the two tag spins and $q=(q_1,\dots,q_{N-2})$ are the space–spin coordinates of the remaining
("spectator") electrons, antisymmetric in $q$, with counting measure in $\alpha,\tau_1,\tau_2$. A *spectator function* is a
function of $q$; it is *symmetric* if it is invariant under simultaneous permutations of the spectator space–spin
coordinates $q_1,\dots,q_{N-2}$. Multiplication by a bounded symmetric spectator function preserves antisymmetry, so it is a
bounded operator on $K$; multiplication by a nonsymmetric one in general is not. Every spectator function used below as an
operator on $K$ or on a form domain (masks, weights, cutoffs, multipliers and the coefficients of source terms) is symmetric,
and "multiplier" always means a symmetric one. In integrals over the tags, a factor $a\ge0$ that depends on the spectators,
placed in front of $\|v\|^2$, stands for $\langle v,av\rangle_K$; for instance $\psi^2\|F\|^2=\|\psi F\|^2$. The two-tag column is

$$F(x,y)(\alpha,\tau_1,\tau_2,q)=\sqrt{\lambda_\alpha N(N-1)}\;\Psi_\alpha\big((c+x,\tau_1),(R+y,\tau_2),q\big)\in K .$$

By antisymmetry, weighted masses of $F$ are sums over ordered pairs of electrons: for bounded cutoffs $\chi,\eta$ and a
bounded symmetric spectator function $f$,
$\iint\chi(x)^2\eta(y)^2\langle F(x,y),fF(x,y)\rangle\,dx\,dy=\sum_\alpha\lambda_\alpha\langle\Psi_\alpha,\sum_{i\ne j}
\chi(x_i-c)^2\eta(x_j-R)^2 f_{ij}\Psi_\alpha\rangle$, where $f_{ij}$ is $f$ evaluated with the electrons $i,j$ as tags.

**Masks.** For $\sigma>0$ let $\theta_\sigma=\theta^c_\sigma+\theta^R_\sigma$ (Section 2.4), a smooth function on $Q_l$ with values in $[0,1]$, equal to $1$ on the
$\sigma$-neighbourhoods of $c$ and $R$, equal to $0$ outside their $2\sigma$-neighbourhoods, with $|\nabla\theta_\sigma|\le
K_0/\sigma$, $K_0=\sup|\theta'|$. The two-hole mask of width $\sigma$ is the symmetric spectator function

$$J_\sigma(q)=\prod_{i=1}^{N-2}\cos\!\big(\tfrac\pi2\,\theta_\sigma(q_i)\big).$$

It has the three properties used below:
(J1) $0\le J_\sigma\le 1$; $J_\sigma(q)=0$ if some spectator lies in the $\sigma$-neighbourhood of $c$ or $R$, and
$J_\sigma(q)=1$ if all lie outside the $2\sigma$-neighbourhoods;
(J2) $J_{\sigma/2}=1$ on the support of $J_\sigma$, hence $J_\sigma\le J_{\sigma/2}$ and $\nabla J_{\sigma/2}=0$ there;
(J3) $\sum_i|\nabla_{q_i}J_\sigma|^2\le (\pi K_0/2\sigma)^2$, uniformly in $N$.
For (J3), write $s_i=\sin^2(\frac\pi2 \theta_\sigma(q_i))\in[0,1]$. Then
$\sum_i|\nabla_{q_i}J_\sigma|^2\le(\pi K_0/2\sigma)^2\sum_i s_i\prod_{k\ne i}(1-s_k)$, and the last sum is the probability
of exactly one success among independent trials with success probabilities $s_i$, so it is at most $1$.
The gradient of $J_\sigma$ vanishes unless every spectator lies outside the $\sigma$-neighbourhoods, where
$J_{\sigma/2}=1$; hence $\sum_i|\nabla_{q_i}J_\sigma|^2\le(\pi K_0/2\sigma)^2J_{\sigma/2}^2$.
Lean: `twoHoleSmoothMask` (TwoHoleMask), `twoHoleSmoothFirstDerivatives_bound` (GenericTwoTagExteriorEnergy).

**Exterior domain.** $\mathcal Q_\sigma\subset K$ is the set of $\xi\in K$ that are $H^1$ in the spectator coordinates and
vanish a.e. on configurations with a spectator in the $\sigma$-neighbourhood of $c$ or $R$. If $\sigma'\le\sigma$ then
$\mathcal Q_\sigma\subset\mathcal Q_{\sigma'}$, and $J_\sigma\xi\in\mathcal Q_\sigma$ for every $\xi$ that is $H^1$ in the
spectators.

**The frozen operator.** Write $H_l=-\frac12\sum_j\Delta_j+\mathcal W$, with $\mathcal W$ the Coulomb energy of
Section 2. With the tags frozen at $c+x$ and $R+y$, let

$$A(x,y)=-\tfrac12\Delta_q+\mathcal W(c+x,R+y,q)+\frac Z{|x|}+\frac\zeta{|y|}-E_0 ,$$

acting on spectator functions (diagonally in $\alpha,\tau_1,\tau_2$). Adding $Z/|x|$ and $\zeta/|y|$ removes the two bare
poles of the own nuclei; we write $\mathcal W_{\rm reg}=\mathcal W+Z/|x|+\zeta/|y|$ for the remaining potential. Put

$$L_x=-\tfrac12\Delta_x-\frac Zr,\qquad L_y=-\tfrac12\Delta_y-\frac\zeta s,\qquad B(x,y)=A(x,y)-A(0,y).$$

For $x,y$ in a chart of radius smaller than $\sigma/2$ and spectators outside the $\sigma$-neighbourhoods, the $(x,y)$-dependent
part of $\mathcal W_{\rm reg}$ (the tag–spectator, tag–nucleus and tag–tag terms) is smooth in $(x,y)$, and for fixed $l$
all its $(x,y)$-derivatives are bounded. In particular $B(x,y)$ is multiplication by a real function of $(x,y,q)$ that
vanishes at $x=0$.

**Proposition 7.1 (two-tag equation).** For every ground ensemble, $F\in H^2_{\rm loc}$ in $(x,y)$ with values in $K$,
$F(x,y)$ is $H^2$ in the spectator coordinates for a.e. $(x,y)$, and

$$\big[L_x+L_y+A(x,y)\big]F(x,y)=0\qquad\text{in }K,\ \text{for a.e. }(x,y)\text{ with }0<|x|<r_0,\ 0<|y|<s_0 .$$

Consequently, for every $\Theta\in\mathcal Q_{\sigma'}$ ($\sigma'>0$) with $J_\sigma\Theta=\Theta$, and a.e. $(x,y)$ in the
chart of radius $<\sigma/2$,

$$\langle\Theta,A(x,y)F(x,y)\rangle=A(x,y)[\Theta,J_\sigma F(x,y)],\qquad A(x,y)[\Theta,J_\sigma F]=A(0,y)[\Theta,J_\sigma F]+\langle\Theta,B(x,y)F\rangle ,$$

where $A(x,y)[\cdot,\cdot]$ is the sesquilinear form $\frac12\langle\nabla_q\cdot,\nabla_q\cdot\rangle+\langle\cdot,
(\mathcal W_{\rm reg}-E_0)\cdot\rangle$.

*Proof.* The first statement is the eigenvalue equation $H_l\Psi_\alpha=E_0\Psi_\alpha$ in $H^2$, read in the variables
$(c+x,R+y,q)$ by Fubini, after moving the two bare poles from $\mathcal W$ to the tag operators. For the second, integrate by
parts in the spectators (there is no boundary on the torus): $\langle\Theta,-\frac12\Delta_qF\rangle=\frac12\langle
\nabla_q\Theta,\nabla_qF\rangle$. Since $J_\sigma\Theta=\Theta$, $\Theta$ vanishes a.e. where $J_\sigma\ne1$, hence so does
$\nabla_q\Theta$; where $J_\sigma=1$ we have $\nabla_qJ_\sigma=0$ because $J_\sigma\le1$ attains its maximum there. So
$\langle\nabla_q\Theta,\nabla_q(J_\sigma F)\rangle=\langle\nabla_q\Theta,\nabla_qF\rangle$, and the potential term does not see
$J_\sigma$ either. Every pairing is finite: on the support of $\Theta$ the tag-dependent part of the potential is bounded
(for fixed $l$), and the remaining Coulomb terms (spectator–spectator and spectator–nucleus) are form-bounded with respect
to $-\Delta_q$ by Hardy's inequality, while $\Theta$ and $F(x,y)$ are $H^1$ in the spectators. The
splitting $A(x,y)=A(0,y)+B(x,y)$ is the definition of $B$. $\square$

Lean: `ae_twoHoleGraph` (TwoHoleProductEquation), `ae_twoColumn_graph_regular` (TwoHoleFrozenChart), `twoColumn` (TwoColumn).

### 7.2 The exterior form

**Proposition 7.2 (exterior form).** Put $\sigma_0=\min(r_0,s_0,1)$. For every $\sigma\in(0,\sigma_0]$ there are a chart
radius $b\in(0,\sigma/64]$, a shift $C_\sigma\ge0$, constants $D\ge1$, $K_j$ ($j\ge0$) and $L_0$ with the following
properties. Let $l\ge L_0$, let the ensemble be arbitrary, let $|x|,|y|\le b$, and put $q_{x,y}=A(x,y)+C_\sigma$ on
$\mathcal Q_\sigma$ and $\|\xi\|_{\mathcal Q}^2=q_{0,0}[\xi]$. For $z\in\mathcal Q_\sigma$ and $u\in K$ that is $H^1$ in the spectators, $q_{x,y}[z,u]=A(x,y)[z,u]+C_\sigma\langle z,u\rangle$, with the sesquilinear form $A(x,y)[\cdot,\cdot]$ of Proposition 7.1; it is finite, as there. Items (5) and (7) use $q_{x,y}$ and $A(x,y)$ in this sense when the second entry is only $H^1$ in the spectators.

1. (Lower bound) $q_{x,y}[\xi]\ge\|\xi\|^2$ for $\xi\in\mathcal Q_\sigma$. In particular $\mathcal Q_\sigma$ with the norm
$\|\cdot\|_{\mathcal Q}$ is a Hilbert space and $\|\xi\|\le\|\xi\|_{\mathcal Q}$.
2. (Comparison) $D^{-1}\|\xi\|_{\mathcal Q}^2\le q_{x,y}[\xi]\le D\|\xi\|_{\mathcal Q}^2$.
3. (Uniform jets) $(x,y)\mapsto q_{x,y}[\xi,\eta]$ is smooth and
$|\partial_x^\alpha\partial_y^\beta q_{x,y}[\xi,\eta]|\le K_{|\alpha|+|\beta|}\|\xi\|_{\mathcal Q}\|\eta\|_{\mathcal Q}$.
4. (Multiplication structure) For $|\alpha|+|\beta|\ge1$, $\partial_x^\alpha\partial_y^\beta q_{x,y}[\xi,\eta]=\langle\xi,
(\partial_x^\alpha\partial_y^\beta\mathcal W_{\rm reg})\eta\rangle$ is the form of multiplication by a real function of
$(x,y,q)$; it commutes with real spectator functions; if $\alpha\ne0\ne\beta$ it is a function of $(x,y)$ alone. Hence the
Taylor remainder $R_p(x,y)=A(x,y)-\sum_{|\alpha|<p}\frac{x^\alpha}{\alpha!}\partial_x^\alpha A(0,y)$ satisfies
$|R_p(x,y)[\xi,\eta]|\le K_p\,r^p\|\xi\|_{\mathcal Q}\|\eta\|_{\mathcal Q}$, and the Taylor coefficients
$\partial_x^\alpha A(0,y)$, $|\alpha|\ge1$, are multiplications independent of $x$.
5. (IMS and weight identities) If $g$ is a real bounded Lipschitz symmetric spectator function and $\xi$ is $H^1$ in the spectators
with $g\xi\in\mathcal Q_\sigma$, then ${\rm Re}\,q_{x,y}[g^2\xi,\xi]=q_{x,y}[g\xi]-\frac12\||\nabla_qg|\xi\|^2$. If $\varphi$
is a real bounded Lipschitz symmetric spectator function, $\alpha\in\mathbb R$ and $\xi\in\mathcal Q_\sigma$, then
${\rm Re}\,q_{x,y}[e^{\alpha\varphi}\xi,e^{-\alpha\varphi}\xi]=q_{x,y}[\xi]-\frac{\alpha^2}2\||\nabla_q\varphi|\xi\|^2$.
6. (Second-tag form fields) For $|y|\le b$ and every multi-index $\beta$ there is a bounded operator $\mathfrak B_\beta(y)$
on $\mathcal Q_\sigma$ with $\langle\mathfrak B_\beta(y)\xi,\eta\rangle_{\mathcal Q}=\partial_y^\beta q_{0,y}[\xi,\eta]$,
$\|\mathfrak B_\beta(y)\|\le K_{|\beta|}$, $D^{-1}\le\mathfrak B_0(y)\le D$, and $y\mapsto\langle\mathfrak B_\beta(y)\xi,
\eta\rangle_{\mathcal Q}$ is differentiable with partial derivatives $\langle\mathfrak B_{\beta+e_j}(y)\xi,\eta\rangle_{\mathcal
Q}$. We write $\mathfrak B(y)=\mathfrak B_0(y)$ and $\partial^\beta_y\mathfrak B(y)=\mathfrak B_\beta(y)$. For $\beta\ne0$ the
operator $\partial^\beta_y\mathfrak B(y)$ on $\mathcal Q_\sigma$ is in general not a multiplication operator, but its form is
one: $\langle\partial^\beta_y\mathfrak B(y)\xi,\eta\rangle_{\mathcal Q}=\langle\xi,(\partial_y^\beta\mathcal W_{\rm reg}(c,R+y,\cdot))\eta\rangle_K$, with a real
function of $q$. Consequently a real symmetric multiplier $m$ that preserves $\mathcal Q_\sigma$ can be moved across it (transfer identity):
$\langle\partial^\beta_y\mathfrak B(y)(m\xi),\eta\rangle_{\mathcal Q}=\langle\partial^\beta_y\mathfrak B(y)\xi,m\eta\rangle_{\mathcal Q}$.
7. (Multipliers and locality) If $g$ is a real Lipschitz symmetric spectator function with $|g|\le G_0$ and $|\nabla_qg|\le G_1$, then
$g\mathcal Q_\sigma\subset\mathcal Q_\sigma$ and $q_{x,y}[g\xi]\le4G_0^2\,q_{x,y}[\xi]+G_1^2\|\xi\|^2$. If $z\in\mathcal
Q_\sigma$ satisfies $J_{\sigma'}z=z$ for some $\sigma'>0$, and $u\in K$ is $H^1$ in the spectators, then
$A(x,y)[z,J_{\sigma'}u]=A(x,y)[z,u]$ (both sides are finite, as in Proposition 7.1).
8. (Exterior operator) $q_{x,y}$ is a closed form on $\mathcal Q_\sigma$. Let $K_{\rm ext}$ be the closure of $\mathcal Q_\sigma$
in $K$ and $P_{\rm ext}$ the orthogonal projection onto it. For $N\ge3$, $K_{\rm ext}\ne K$: an antisymmetric vector supported
on configurations with a spectator in the $\sigma$-neighbourhood of $c$ is orthogonal to $\mathcal Q_\sigma$. The representation
theorem for closed forms [T. Kato, Perturbation Theory for Linear Operators, Springer 1966, Theorem VI.2.1] gives a
self-adjoint operator $\mathcal A_{x,y}\ge1$ in the Hilbert space $K_{\rm ext}$ (not in $K$), with domain dense in
$\mathcal Q_\sigma$ for the form norm and $q_{x,y}[\xi,\eta]=\langle\xi,\mathcal A_{x,y}\eta\rangle$ for $\xi\in\mathcal Q_\sigma$,
$\eta\in D(\mathcal A_{x,y})$. Resolvents and other functions of $\mathcal A_{x,y}$ act on $K_{\rm ext}$. On $K$ we use the
variational resolvent: for $\lambda\ge0$ and $k\in K$, $\mathsf G_\lambda k=(\mathcal A_{x,y}+\lambda)^{-1}P_{\rm ext}k$ is the
unique $z\in\mathcal Q_\sigma$ with $q_{x,y}[\xi,z]+\lambda\langle\xi,z\rangle=\langle\xi,k\rangle$ for all $\xi\in\mathcal Q_\sigma$.
The operator $\mathsf G_\lambda$ is bounded and self-adjoint on $K$, $0\le\mathsf G_\lambda\le(1+\lambda)^{-1}$,
$\mathsf G_\lambda=0$ on $K_{\rm ext}^\perp$, $q_{x,y}[\mathsf G_0k]=\langle k,\mathsf G_0k\rangle$, $\mathsf G_0=\iota\iota^*$
with $\iota$ the inclusion of $(\mathcal Q_\sigma,q_{x,y})$ into $K$, and $\mathsf G_\lambda=\mathsf G_0(1+\lambda\mathsf G_0)^{-1}$.

*Change of width.* If $\sigma'\le\sigma\le\sigma_0$ then $\mathcal Q_\sigma\subset\mathcal Q_{\sigma'}$ and, on
$\mathcal Q_\sigma$, the two norms differ only through the shift:
$\|\xi\|^2_{\mathcal Q_\sigma}\le(1+|C_\sigma-C_{\sigma'}|)\|\xi\|^2_{\mathcal Q_{\sigma'}}$ and conversely. So the inclusion
$\mathcal Q_\sigma\to\mathcal Q_{\sigma'}$ is bounded with bounded inverse on its range, and it commutes with the evaluation
in $K$; a function bounded in a mixed Sobolev space with values in $\mathcal Q_\sigma$ is bounded in the same space with
values in $\mathcal Q_{\sigma'}$, up to the factor $(1+|C_\sigma-C_{\sigma'}|)^{1/2}$. The same holds for two shifts at one
width: the form domain does not depend on the shift, and the norms with shifts $C_\sigma\le C\le C'$ (each shifted form then
dominates $\|\cdot\|^2$ by (1)) satisfy
$\|\xi\|^2_{C'}\le(1+C'-C)\|\xi\|^2_C$.

*Proof.* *Choice of $\sigma_0$.* Let $\sigma\le\sigma_0$. The balls $B(c,\sigma/2)$ and $B(R,\sigma/2)$ contain no nucleus other than $c$ and $R$, because $\sigma/2<4r_0$ and $\sigma/2<4s_0$; and the $2\sigma$-neighbourhoods of $c$ and $R$ are disjoint, because $4\sigma<4(r_0+s_0)\le|c-R|$ (the balls $B(c,4r_0)$ and $B(R,4s_0)$ are disjoint). The second fact makes $\theta_\sigma$ and $J_\sigma$ well defined (§7.1); the first is used in the harmonicity steps below. Finally $b\le\sigma/64\le1$.

*Lower bound.* Fix $\xi\in\mathcal Q_\sigma$ and labels $(\alpha,\tau_1,\tau_2)$, and let $\xi'=\xi(\alpha,\tau_1,
\tau_2,\cdot)$, an antisymmetric function of $N-2$ electrons. Let $\varphi\in C_c^\infty(B_{\sigma/8})$ be real, radial and
normalized, $\varphi_1(p)=\varphi(p-c-x)$ with spin $\tau_1$, $\varphi_2(p)=\varphi(p-R-y)$ with spin $\tau_2$. The
supports of $\varphi_1$, $\varphi_2$ and of the one-electron marginals of $\xi'$ are pairwise disjoint (for $|x|,|y|\le\sigma/8$),
so the antisymmetrized product $\Phi$ of $\varphi_1,\varphi_2,\xi'$ has $\|\Phi\|=\|\xi'\|$, and its energy is that of the
product:
$\langle\Phi,H_l\Phi\rangle=2T[\varphi]\|\xi'\|^2+\frac12\|\nabla_q\xi'\|^2+\int\!\!\int\!\!\int\varphi_1^2\varphi_2^2\,
\mathcal W\,|\xi'|^2$, with $T[\varphi]=\frac12\int|\nabla\varphi|^2$.
For fixed spectators outside the $\sigma$-neighbourhoods and a fixed second tag near $R$, the function
$p_1\mapsto\mathcal W_{\rm reg}+\frac{2\pi}{3|Q_l|}|p_1-c|^2$ is harmonic on $B(c,\sigma/2)$ (this ball contains no nucleus other than $c$ and, as $|c-R|>\sigma$, not the second tag, by the choice of $\sigma_0$): by neutrality the first tag
sees $N-1$ electrons and total nuclear charge $N$, so $\Delta_{p_1}\mathcal W_{\rm reg}=\frac{4\pi}{|Q_l|}(N-1-N)=
-\frac{4\pi}{|Q_l|}$ there (the regular part $Z(|p_1-c|^{-1}-G_l(p_1-c))$ of the own nucleus is included in this count). The
same holds in the second tag. By the mean value property for the radial weight $\varphi^2$, applied in each tag,

$$\iint\varphi_1^2\varphi_2^2\,\mathcal W=\mathcal W_{\rm reg}(c+x,R+y,q)-\frac{4\pi}{3|Q_l|}\int\varphi^2|t|^2\,dt
-Z\int\frac{\varphi(t)^2}{|x+t|}dt-\zeta\int\frac{\varphi(t)^2}{|y+t|}dt .$$

The last three terms are $\le0$. Since $H_l\ge E_0$ on antisymmetric states, $0\le\langle\Phi,(H_l-E_0)\Phi\rangle\le
A(x,y)[\xi']+2T[\varphi]\|\xi'\|^2$. Summing over the labels gives, with $C_\sigma=2T[\varphi]+1$,
$q_{x,y}[\xi]\ge\|\xi\|^2$ for all $|x|,|y|\le\sigma/8$; in particular (1).

*Harmonicity.* For $\xi\in\mathcal Q_\sigma$ put $\Phi_\xi(x,y)=q_{x,y}[\xi]+\frac{2\pi}{3|Q_l|}(|x|^2+|y|^2)\|\xi\|^2$
for $|x|,|y|<\sigma/2$. Only the tag-dependent part of $\mathcal W_{\rm reg}$ depends on $(x,y)$; for fixed $l$ it is smooth
with bounded derivatives on the support of $\xi$, so we may differentiate under the integral. By the computation above,
$\Delta_x\Phi_\xi=\Delta_y\Phi_\xi=0$; thus $\Phi_\xi$ is harmonic in $(x,y)\in\mathbb R^6$, and $\Phi_\xi\ge q_{x,y}[\xi]
\ge0$ for $|x|,|y|\le\sigma/8$, by the lower bound just proved.

*Positive harmonic functions.* Put $b'=\sigma/32$, so that the joint ball $B_{4b'}\subset\mathbb R^6$ lies in
$\{|x|,|y|\le\sigma/8\}$, and let $\Phi\ge0$ be harmonic on $B_{4b'}$.
For $|z|\le b'$ the mean value property gives $\Phi(z)=|B_{b'}|^{-1}\int_{B_{b'}(z)}\Phi\le|B_{b'}|^{-1}\int_{B_{2b'}(0)}\Phi=2^6\Phi(0)$ and
$\Phi(0)=|B_{b'}|^{-1}\int_{B_{b'}(0)}\Phi\le|B_{b'}|^{-1}\int_{B_{2b'}(z)}\Phi=2^6\Phi(z)$. With a radial mollifier $\vartheta_{b'}\in C_c^\infty(B_{b'})$ of
integral one, $\Phi=\Phi*\vartheta_{b'}$ on $B_{3b'}$, hence $|\partial^\gamma\Phi(z)|\le\|\partial^\gamma\vartheta_{b'}\|_\infty
\int_{B_{2b'}(0)}\Phi=\|\partial^\gamma\vartheta_{b'}\|_\infty|B_{2b'}|\,\Phi(0)$. Applied to $\Phi_\xi$, which is nonnegative and
harmonic on $B_{4b'}$, these three bounds give (2) (the quadratic correction is at most $\frac{2\pi b'^2}{3|Q|}\|\xi\|^2\le\frac{2\pi b'^2}{3|Q|}q_{x,y}[\xi]$) and the
diagonal case of (3) on the joint ball $|(x,y)|\le b'$. We take $b=\sigma/64$; then $|x|,|y|\le b$ implies $|(x,y)|\le\sqrt2b\le b'$.
Polarization gives (3) for $\xi\ne\eta$.

*The rest.* (4) is the differentiation under the integral just used; the mixed derivatives come only from the tag–tag term
$G_l(c+x-R-y)$. The Taylor bound follows from (3) and Taylor's formula in $x$ with integral remainder; multiplication by a
monomial $x^\alpha$ is the only $x$-dependence of the Taylor polynomial. (5) The first identity is
${\rm Re}\langle\nabla(g^2\xi),\nabla\xi\rangle=\|\nabla(g\xi)\|^2-\||\nabla g|\xi\|^2$ for real $g$, the potential term
commuting with $g$. For the second, $\nabla(e^{\pm\alpha\varphi}\xi)=e^{\pm\alpha\varphi}(\nabla\xi\pm\alpha\xi\nabla\varphi)$,
so the kinetic part of $q_{x,y}[e^{\alpha\varphi}\xi,e^{-\alpha\varphi}\xi]$ is
$\frac12\big(\|\nabla\xi\|^2-\alpha^2\||\nabla\varphi|\xi\|^2+\alpha(\bar z-z)\big)$ with $z=\langle\nabla\xi,\xi\nabla\varphi
\rangle$, and $\bar z-z$ is purely imaginary; the potential and shift terms are those of $q_{x,y}[\xi]$ because
$e^{\alpha\varphi}e^{-\alpha\varphi}=1$. (6) is (2)–(4) at $x=0$ together with the Riesz representation theorem on
$\mathcal Q_\sigma$; for $\beta\ne0$ the form of $\mathfrak B_\beta(y)$ is the multiplication of (4), and the transfer identity
follows because $m$ is real and commutes with that multiplication. (7) For bounded Lipschitz $g$, $g\xi$ is $H^1$ in the spectators and vanishes where $\xi$ does, so
$g\xi\in\mathcal Q_\sigma$. For the bound we may take $G_0=1$. Put $\eta_1=g/2$ and $\eta_2=(1-g^2/4)^{1/2}\ge\sqrt3/2$, so
$\eta_1^2+\eta_2^2=1$; adding (5) for $\eta_1$ and $\eta_2$ gives $q_{x,y}[\eta_1\xi]+q_{x,y}[\eta_2\xi]=q_{x,y}[\xi]+\frac12
\|(|\nabla\eta_1|^2+|\nabla\eta_2|^2)^{1/2}\xi\|^2$. Here $|\nabla\eta_1|=|\nabla g|/2$ and $|\nabla\eta_2|=|g||\nabla g|/
(4\eta_2)\le|\nabla g|/(2\sqrt3)$, so the last term is at most $\frac14\||\nabla g|\xi\|^2$; since $q_{x,y}[\eta_2\xi]\ge0$
by (1), $q_{x,y}[g\xi]=4q_{x,y}[\eta_1\xi]\le4q_{x,y}[\xi]+G_1^2\|\xi\|^2$. For locality, $z$ vanishes a.e. where
$J_{\sigma'}\ne1$, hence so does $\nabla_qz$; where $J_{\sigma'}=1$, $\nabla_qJ_{\sigma'}=0$ because $J_{\sigma'}\le1$ attains its
maximum there. So $\langle\nabla_qz,\nabla_q(J_{\sigma'}u)\rangle=\langle\nabla_qz,\nabla_qu\rangle$ and $\langle z,
\mathcal W_{\rm reg}J_{\sigma'}u\rangle=\langle z,\mathcal W_{\rm reg}u\rangle$, as in the proof of Proposition 7.1. The
comparison of norms for $\sigma'\le\sigma$ holds because $q_{0,0}[\xi]-C_\sigma\|\xi\|^2=A(0,0)[\xi]$ is the same expression on
both domains and both shifted forms dominate $\|\xi\|^2$ by (1). (8) For fixed $l$ the tag-dependent part of
$\mathcal W_{\rm reg}$ is bounded on configurations with no spectator in the $\sigma$-neighbourhoods, and the other Coulomb
terms are form-bounded with respect to $-\Delta_q$ with relative bound zero ((S1) of Section 2.7). So on $\mathcal Q_\sigma$ the
form norm is equivalent, with constants depending on $l$, to the norm of $H^1$ in the spectators, and the condition of
vanishing on the $\sigma$-neighbourhoods is preserved under $L^2$ limits; hence $\mathcal Q_\sigma$ is complete and $q_{x,y}$ is
closed. A vector $k\in K$ defines the bounded antilinear functional $\xi\mapsto\langle\xi,k\rangle$ on $\mathcal Q_\sigma$, and
$q_{x,y}+\lambda$ is an equivalent inner product there, so the Riesz theorem gives a unique $z=\mathsf G_\lambda k$. Since
$\mathcal Q_\sigma\subset K_{\rm ext}$, $z$ depends only on $P_{\rm ext}k$, and for $k\in K_{\rm ext}$ the representation theorem
identifies $z$ with $(\mathcal A_{x,y}+\lambda)^{-1}k$. Testing with $\xi=z$ gives $(1+\lambda)\|z\|^2\le\langle z,k\rangle\le\|z\|\|k\|$;
testing $z'=\mathsf G_\lambda k'$ against $z$ and conversely gives $\langle k',\mathsf G_\lambda k\rangle=q_{x,y}[z',z]+\lambda
\langle z',z\rangle$, which is Hermitian in $(k',k)$ and nonnegative on the diagonal. For $\lambda=0$ the defining relation reads
$q_{x,y}[\xi,\mathsf G_0k]=\langle\iota\xi,k\rangle$, that is, $\mathsf G_0k=\iota^*k$. The last identity holds on $K_{\rm ext}$ by the
spectral theorem for $\mathcal A_{x,y}$, and both sides vanish on $K_{\rm ext}^\perp$. $\square$

Lean: `exists_twoHole_coercive_chart` (TwoHoleFormLower), `exists_twoHole_form_comparison` (TwoHoleFormComparison),
`exists_twoHole_positive_form_derivatives` (TwoHoleFormDerivatives), `exists_twoHole_form_pair_derivatives`
(TwoHoleFormPairDerivatives), `exists_twoHole_form_chart` (TwoHoleFormChart), `exists_normingExteriorForm`
(NormingExteriorForm), `exists_physical_secondTagFields` (PhysicalSecondTagFields); item 5: `GroundCell.twoHoleRegularForm_ims`
(TwoHoleColumnIMS), with the weight identity used in `normingShiftedResolvent_weight` (NormingResolventWeight); item 7:
`normingExteriorForm_multiplier` (NormingFormMultiplier), `physicalMaskLocal` (ColdXPhysical); item 8:
`formResolvent`, `formResolvent_weak`, `isSelfAdjoint_formResolvent`, `formResolvent_nonneg` (FormResolvent).

### 7.3 Weights, the basic energy bound and moments

**The count majorant.** Let $\theta(z)\in(\mathbb R/\mathbb Z)^3$ be the lattice coordinates of $z\in Q_l=\mathbb R^3/l\Lambda$,
$z=l\sum_j\theta_j(z)a_j$, and

$$\kappa(z)=s_l(z)=\prod_{j=1}^3\Big(1+l^2\sin^2\pi\theta_j(z)\Big)^{-1},\qquad
\mathfrak S(q)=1+\sum_{i=1}^{N-2}\big(\kappa(q_i-c)+\kappa(q_i-R)\big).$$

This is the weight $s_l$ of Section 2.4. Elementary calculus gives, with constants depending only on $\Lambda$: (κ1) $0<\kappa\le1$ and $|\nabla\kappa|\le K\kappa$;
(κ2) $\kappa(z)\ge K^{-1}(1+|z|)^{-6}$, $|z|$ the distance to $0$ in $Q_l$; (κ3) if $Q_l$ is partitioned into the $l^3$
translates $U_\gamma$ of a primitive cell, then $\sum_\gamma\sup_{U_\gamma}\kappa(\cdot-c)\le K$.

**The field amplitude.** Let $P_c(p;q)=\sum_iG_l(p-q_i)-V(p)+Z|p-c|^{-1}$ be the potential energy at $p$ of an electron in the
field of the spectators and of all nuclei of $Q_l$ (by the folding identity of Section 2.1, $V(p)=\sum Z_{R'}G_l(p-R')$ summed over
the nuclei $R'$ of $Q_l$, whose total charge is $N$), with the bare pole of the own nucleus removed, and define $P_R$ in the same way with $\zeta$ and
$R$. Then the tag-dependent part of $\mathcal W_{\rm reg}$ is $P_c(c+x;q)+P_R(R+y;q)+G_l(c+x-R-y)$. Hence the first-tag
increment $B(x,y)=A(x,y)-A(0,y)$ and the second-tag increment $W_y=A(0,y)-A(0,0)$ are multiplications by the real functions

$$B(x,y)=P_c(c+x;q)-P_c(c;q)+G_l(c+x-R-y)-G_l(c-R-y),\qquad W_y=P_R(R+y;q)-P_R(R;q)+G_l(c-R-y)-G_l(c-R).$$

The pair terms are smooth in $(x,y)$ with derivatives bounded uniformly in $l$, because $|c-R|\ge4(r_0+s_0)$ and $|\nabla^jG_l(z)|
\le C_j|z|^{-j-1}$ (proof of Lemma 7.3 below). Fix a smear: a smooth
radial probability density $\eta_\rho$ supported in $B_\rho$. For an observation point $t$ near a site $o\in\{c,R\}$ the
regular field is $m^o(t;q)=\nabla(\eta_\rho*P_o(\cdot;q))(t)\in\mathbb R^3$, and with an observation radius $r_o$ the
field amplitude is

$$\mathfrak M(q)=\Big(1+\int_{B(c,r_o)}|m^c(t;q)|^2dt+\int_{B(R,r_o)}|m^R(t;q)|^2dt\Big)^{1/2}\ \ge1 .$$

$\mathfrak M$ increases with $r_o$. On the observation ball about $o$, $m^o=-\nabla\Phi+f$, where $\Phi$ is the smeared
potential of Section 2.4 and $f$ is the sum of the fields of three smeared point charges: the two tags (which enter $\Phi$ but
not $P_o$) and the bare pole of the own nucleus (charge $Z$ resp. $\zeta$ at $o$), which $P_o$ adds back. Since $|f|\le C_\rho$,
$\mathfrak M$ and the field amplitude of Section 2.4 on the same observation balls are each at most $C_\rho$ times the other. For fixed $l$, $\mathfrak S$, $\mathfrak M$ and every component $m^o_k(t)$ are bounded
smooth symmetric spectator functions with bounded gradients; only the bounds below are uniform in $l$.

**Lemma 7.3 (multiplier bounds and the weight rule).** Let $\sigma,b$ be as in Proposition 7.2 and $r_o+\rho\le b$. There
is $K$ (depending also on $\rho$) such that, with $|\nabla f|^2=\sum_i|\nabla_{q_i}f|^2$:
1. $|\nabla\mathfrak S|^2\le K\mathfrak S$, $\ |\nabla m^o_k(t)|^2\le K\mathfrak S$ for $|t-o|\le r_o$, and
$|\nabla\mathfrak M|^2\le K\mathfrak S$;
2. $|\langle\xi,m^o_k(t)\eta\rangle|\le K\|\xi\|_{\mathcal Q}\|\eta\|_{\mathcal Q}$ for $\xi,\eta\in\mathcal Q_\sigma$;
3. (weight rule) for $\mu,\nu\ge0$ and $W=\mathfrak M^\mu\mathfrak S^\nu$: $|\nabla W|^2\le2K(\mu^2+\nu^2)\,
(\mathfrak M^\mu\mathfrak S^{\nu+1/2})^2$, and for every width $\sigma'$,
$|\nabla(J_{\sigma'}W)|^2\le\big(4K(\mu^2+\nu^2)+2(\pi K_0/\sigma')^2\big)\,(J_{\sigma'/2}\,\mathfrak M^\mu\mathfrak S^{\nu+1/2})^2$.

4. (tag increments) Let $0<\sigma_1\le4\min(r_0,s_0)$ with $r_o+\rho\le\sigma_1/2$. On configurations with every spectator at
distance at least $\sigma_1$ from $c$ and from $R$, for $|x|,|y|\le r_o/2$ and every multi-index $\alpha\ne0$ (with $K$
depending also on $|\alpha|$ and $\sigma_1$):
$|\partial^\alpha_xP_c(c+x;q)|+|\partial^\alpha_yP_R(R+y;q)|\le K\mathfrak M(q)$ and
$\sum_i\big(|\nabla_{q_i}\partial^\alpha_xP_c(c+x;q)|^2+|\nabla_{q_i}\partial^\alpha_yP_R(R+y;q)|^2\big)\le K\mathfrak S(q)$.
Consequently $B$ is multiplication by a function with $|\partial_x^\alpha\partial_y^\beta B|\le K\mathfrak M$ for
$\alpha\ne0$, $|\partial_y^\beta B|\le Kr$ for $\beta\ne0$, $|B|\le Kr\mathfrak M$, and $|V^\varpi B|\le Kr\mathfrak M$ for every
word $\varpi$ in the conormal fields of §7.5 (with $K$ depending on $|\varpi|$); the Taylor coefficients
$\partial^\alpha_xA(0,y)$, $\alpha\ne0$, are multiplications bounded by $K\mathfrak M$.

Thus each use of a mask gradient costs one halving of the width and half a power of $\mathfrak S$, and never changes the
power of $\mathfrak M$.

*Proof.* (1) By (κ1), $|\nabla_{q_i}\mathfrak S|^2\le K^2(\kappa(q_i-c)+\kappa(q_i-R))^2\le2K^2(\kappa(q_i-c)+
\kappa(q_i-R))$; sum over $i$. By scaling, $G_l(z)=l^{-1}G_1(z/l)$ with $G_1$ the kernel of $\Lambda$, and
$|\nabla^jG_1(w)|\le C_j|w|^{-j-1}$ on the closed fundamental domain; hence $|\nabla^jG_l(z)|\le C_j|z|^{-j-1}$ uniformly in
$l$ ($j\ge1$). Smearing removes the singularity: $|\nabla^2(\eta_\rho*G_l)(z)|\le C_\rho(1+|z|)^{-3}$. Since
$\nabla_{q_i}m^o(t)=-\nabla^2(\eta_\rho*G_l)(t-q_i)$ and $|t-o|\le r_o\le1$, (κ2) gives
$\sum_i|\nabla_{q_i}m^o_k(t)|^2\le C\sum_i(1+|o-q_i|)^{-6}\le C\mathfrak S$. For $\mathfrak M$,
$\nabla_{q_i}\mathfrak M=\mathfrak M^{-1}\sum_o\int m^o\cdot\nabla_{q_i}m^o$, so by Cauchy–Schwarz
$|\nabla_{q_i}\mathfrak M|^2\le\sum_o\int_{B(o,r_o)}|\nabla_{q_i}m^o|^2$; sum over $i$.
(2) For $\xi\in\mathcal Q_\sigma$, $\langle\xi,m^c_k(t)\xi\rangle=\int\eta_\rho(t-p)\big(\partial_{x_k}q_{x,0}[\xi]
|_{x=p-c}-\partial_kG_l(p-R)\|\xi\|^2\big)dp$ by Proposition 7.2(4), and $|p-c|\le r_o+\rho\le b$; use 7.2(3), the bound
on $\nabla G_l$ away from $0$, and polarization. The site $R$ is the same with $y$-derivatives.
(3) $|\nabla\mathfrak M^\mu|^2=\mu^2\mathfrak M^{2\mu-2}|\nabla\mathfrak M|^2\le K\mu^2\mathfrak M^{2\mu}\mathfrak S$ because
$\mathfrak M\ge1$, and $|\nabla\mathfrak S^\nu|^2\le K\nu^2\mathfrak S^{2\nu-1}\le K\nu^2\mathfrak S^{2\nu+1}$ because
$\mathfrak S\ge1$; combine with $(a+b)^2\le2a^2+2b^2$. For the mask use (J2), (J3) and $W\le\mathfrak M^\mu
\mathfrak S^{\nu+1/2}$.
(4) Away from the spectators and the other nuclei, $\Delta P_c=4\pi(N-2-N)/|Q_l|=-8\pi/|Q_l|$ on $B(c,\sigma_1)$ ($N-2$
spectators and nuclei of total charge $N$; the own
pole is removed, and $B(c,\sigma_1)\subset B(c,4r_0)$ contains no other nucleus), so $H=P_c+\frac{4\pi}{3|Q_l|}|\cdot-c|^2$ is
harmonic there. Since $\eta_\rho$ is radial and $r_o+\rho\le\sigma_1/2$, the mean value property gives $\eta_\rho*H=H$ on $B(c,r_o)$, hence $m^c(t)=\nabla H(t)-
\frac{8\pi}{3|Q_l|}(t-c)$ there. Interior estimates for the harmonic functions $\partial_kH$ on balls of radius $r_o/2$
give $|\partial^\gamma\partial_kH(p)|\le C_\gamma r_o^{-|\gamma|-3/2}\|\partial_kH\|_{L^2(B(c,r_o))}\le C(\mathfrak M+1)$
for $|p-c|\le r_o/2$, and $|Q_l|^{-1}\le1$. For the spectator gradient, $\nabla_{q_i}\partial^\alpha_xP_c(c+x)=
-(\nabla\partial^\alpha G_l)(c+x-q_i)$ has size at most $C|c+x-q_i|^{-|\alpha|-2}\le C_{\sigma_1}(1+|c-q_i|)^{-3}$ because
$|\alpha|\ge1$ and $|c+x-q_i|\ge\max(\sigma_1/2,|c-q_i|/2)$; square, sum and use (κ2). The site $R$ is the same. The statements on $B$
follow from the display for $B$ before the lemma, whose pair part is smooth with bounded derivatives uniformly in $l$, and
from Taylor's formula in $x$. $\square$

Lean: `twoHoleCountMajorant` (TwoHoleCountMajorant), `twoHoleFrozenFieldAmplitude_gradient` (TwoHoleAmplitudeGradient),
`rpow_mul_first_sq_le`, `twoHoleWeight_first_sq_le`, `twoHoleGate_first_sq_le` (TwoHoleTailWeightSymbols),
`twoColumn_physical_field_step` (GenericMultiplierPhysicalStep, for item 2), `theoremJ_tagMultiplier_holds`
(TheoremJTagMultiplierHolds, for item 4), `theoremJ_pairDeriv_bounded_of_m6` (TheoremJPairDerivBridge, for
$|\nabla^jG_l(z)|\le C_j|z|^{-j-1}$).

**Localizations.** A localization of index $j$ is a function $\lambda_j(x,y,q)=J_{\sigma_j}(q)\chi_j(x)\eta_j(y)$ with
$\sigma_j=\sigma 2^{-j}$ and smooth cutoffs with values in $[0,1]$. A sequence $\lambda_0,\dots,\lambda_n$ is nested if
$\chi_{j+1}=1$ on ${\rm supp}\,\chi_j$ and $\eta_{j+1}=1$ on ${\rm supp}\,\eta_j$. Then $\lambda_j\le\lambda_{j+1}$,
$\lambda_{j+1}=1$ and $\nabla\lambda_{j+1}=0$ on ${\rm supp}\,\lambda_j$, and $|\nabla_{x,y,q}\lambda_j|\le K_\lambda
\lambda_{j+1}$.

**Lemma 7.4 (basic energy bound).** Let $\sigma\le\sigma_0$, let $b$ be the chart radius of Proposition 7.2 for the width
$\sigma_n=\sigma2^{-n}$, and let $\lambda_0,\dots,\lambda_n$ be nested with cutoffs supported in $|x|\le b_1$, $|y|\le b_1$,
where $b_1=\min(b,(16Z+1)^{-1},(16\zeta)^{-1})$. Let $\mathcal Q$ be the form domain at width $\sigma_n$ with its shift
$C_{\sigma_n}$. Then for $j<n$ and every bounded Lipschitz real symmetric spectator function $\psi$,

$$\iint\big(\|\nabla_{x,y}(\lambda_j\psi F)\|^2+\|\lambda_j\psi F\|_{\mathcal Q}^2\big)\,dx\,dy\le
C\iint\big(\|\psi\lambda_{j+1}F\|^2+\||\nabla_q\psi|\lambda_{j+1}F\|^2\big)\,dx\,dy .$$

*Proof.* Put $g=\lambda_j\psi$. The vector $g^2F(x,y)$ lies in $\mathcal Q_{\sigma_j}$ and is fixed by $J_{\sigma_{j+1}}$, so
Proposition 7.1 may be paired with it. Integrating over the chart, integrating by parts in $x$ and $y$, and using IMS in
$x$, $y$ and (Proposition 7.2(5)) in $q$,

$$0=\iint\Big(\tfrac12\|\nabla_{x,y}(gF)\|^2-\tfrac12\||\nabla_{x,y}g|F\|^2-\frac Zr\|gF\|^2-\frac\zeta s\|gF\|^2
+q_{x,y}[gF]-C_{\sigma_n}\|gF\|^2-\tfrac12\||\nabla_qg|F\|^2\Big).$$

By Hardy's inequality in $x$ (Lemma 7.8(1) below, with $K$-valued functions) and $r\le b_1$,
$Z\iint\|gF\|^2/r\le Zb_1\iint\|gF\|^2/r^2\le4Zb_1\iint\|\nabla_x(gF)\|^2\le\frac14\iint\|\nabla_x(gF)\|^2$; the same in $y$.
Proposition 7.2(2) gives $q_{x,y}[gF]\ge D^{-1}\|gF\|_{\mathcal Q}^2$, and $|\nabla_{x,y,q}g|^2\le C(\psi^2+
|\nabla_q\psi|^2)\lambda_{j+1}^2$ by the properties of nested localizations and (J3). $\square$

Lean: `twoColumn_shifted_gate_energy` (GenericMultiplierGroundEnergy).

**Proposition 7.5 (count and field moments).** Let $\sigma,n,\lambda_0,\dots,\lambda_n$ be as in Lemma 7.4, and let
$r_o+\rho\le b$. For every smear of radius $\rho$ and every $\nu\ge0$ there are $C$ and $L_0$ such that for $l\ge L_0$ and
every ground ensemble, writing $\langle m\rangle=(1+m^2)^{1/2}$:
1. (count) $\iint\mathfrak S^\nu\|\lambda_jF\|^2\le C$ for all $j\le n$;
2. (field) $\iint\langle m^o_k(t)\rangle^p\,\mathfrak S^\nu\|\lambda_jF\|^2\le C$ for every site $o$, every $|t-o|\le r_o$,
$k=1,2,3$, and all integers $p\ge0$ with $j+p\le n$;
3. (amplitude) $\iint\mathfrak M^4\mathfrak S^\nu\|\lambda_jF\|^2\le C$ whenever $j+4\le n$.

*Proof.* (1) By (κ3), $\mathfrak S\le1+\sum_\gamma w_\gamma N_\gamma$ with $N_\gamma$ the number of spectators in $U_\gamma$
and $\sum_\gamma w_\gamma\le2K$. Jensen's inequality for $t\mapsto t^\nu$ ($\nu\ge1$; for $\nu<1$ use $\mathfrak S^\nu\le
\mathfrak S$) gives $\mathfrak S^\nu\le(1+2K)^{\nu-1}(1+\sum_\gamma w_\gamma N_\gamma^\nu)$. The cutoffs are supported in
balls $B_c\ni c$, $B_R\ni R$ of radius at most $1$, so by the ordered-pair formula of §7.1 and Hölder's inequality,
$\iint\chi_j^2\eta_j^2N_\gamma^\nu\|F\|^2\le\omega(N_{B_c}N_{B_R}N_\gamma^\nu)\le\omega(N_{B_c}^3)^{1/3}\omega(N_{B_R}^3)^{1/3}
\omega(N_\gamma^{3\nu})^{1/3}$, where $\omega$ is the ensemble expectation and $N_B$ the number of electrons in $B$. Each of
the sets $B_c$, $B_R$, $U_\gamma$ is covered by at most $C$ balls $B(x_i,r)$ of the radius $r$ of Proposition 3.5, so
$N_B\le\sum_iN_{x_i}$ and $\omega(N_B^p)\le C^{p}\max_i\omega(N_{x_i}^p)$; the exponential moment
$\mathbb E\exp(\frac c2N_x^{5/4})\le C$ of Proposition 3.5(1) bounds every polynomial moment of $N_x$. So the three factors are
bounded uniformly in $\gamma$, $l$ and the ensemble.

(2) Fix $o,t,k$, write $m=m^o_k(t)$ and $M_j(p,\nu)=\iint\langle m\rangle^p\mathfrak S^\nu\|\lambda_jF\|^2$. Let
$\psi=\langle m\rangle^{p/2}\mathfrak S^{\nu/2}$ and $\psi_2=(m/\langle m\rangle)\psi$. By Lemma 7.3, $|\psi_2|\le\psi$ and
$|\nabla\psi|^2+|\nabla\psi_2|^2\le C(1+p^2+\nu^2)\langle m\rangle^p\mathfrak S^{\nu+1}$. By Lemma 7.3(2), Cauchy–Schwarz and
Lemma 7.4,

$$\iint\frac{m^2}{\langle m\rangle}\langle m\rangle^p\mathfrak S^\nu\|\lambda_jF\|^2=\iint\langle\lambda_j\psi F,\,m\,
\lambda_j\psi_2F\rangle\le K\Big(\iint\|\lambda_j\psi F\|_{\mathcal Q}^2\Big)^{\frac12}\Big(\iint\|\lambda_j\psi_2F\|_{\mathcal Q}^2
\Big)^{\frac12}\le C\,M_{j+1}(p,\nu+1).$$

Since $\langle m\rangle\le1+m^2/\langle m\rangle$ and $\lambda_j\le\lambda_{j+1}$, $M_j(p+1,\nu)\le M_j(p,\nu)+C
M_{j+1}(p,\nu+1)\le C'M_{j+1}(p,\nu+1)$. Induction on $p$, starting from (1), gives (2).

(3) By Cauchy–Schwarz on the observation balls $O_c=B(c,r_o)$, $O_R=B(R,r_o)$ and $|m|^4\le3\sum_km_k^4$,
$\mathfrak M^4\le2+12\sum_o|O_o|\sum_k\int_{O_o}\langle m^o_k(t)\rangle^4dt$. Integrate against $\mathfrak S^\nu\|\lambda_jF\|^2$,
use Tonelli and (1), (2) with $p=4$. $\square$

Since $\mathfrak M\ge1$, (3) bounds $\iint W^2\mathfrak S\,\|\lambda_jF\|^2$ for every weight $W=\mathfrak M^\mu\mathfrak S^\nu$
with $\mu\le2$.

Lean: `twoHoleCountMajorant_moment` (TwoHoleCountMoments), `twoColumnFieldMeasure_count` (GenericMultiplierCountChart),
`twoColumn_physical_field_step` (GenericMultiplierPhysicalStep), `multiplierMoments_of_boundedFieldPairing`
(GenericMultiplierTests), `twoColumn_physical_field_moments` (GenericMultiplierGroundMoments),
`twoColumn_fieldAmplitude_moments` (TwoHoleTailFieldWeight).

### 7.4 The tested lifted equation

**Angular coefficients and lifts.** For a degree $d$, a real orthonormal harmonic $Y_{d,a}$ and a function $G(x,y)$ with
values in $K$, write $[G]_d(r,y)=\int_{S^2}Y_{d,a}(\omega)G(r\omega,y)\,d\omega$ ($a$ is fixed and dropped from the
notation). The lift of $G$ to the chart $\mathbb R^{n_d}\times\mathbb R^3$, $n_d=2d+3$, is the function
$(X,y)\mapsto|X|^{-d}[G]_d(|X|,y)$; it is radial in $X$. We write $a_d(r,y)=r^{-d}[F]_d(r,y)$ for the lift of the column.
Balls $B_\rho$ in $\mathbb R^{n_d}\times\mathbb R^3$ and in $\mathbb R^3\times\mathbb R^3$ are joint balls
$|X|^2+|y|^2<\rho^2$, resp. $|x|^2+|y|^2<\rho^2$; $B^2_\rho$ is the product $\{|X|<\rho,\ |y|<\rho\}$, resp.
$\{|x|<\rho,\ |y|<\rho\}$. A *chart domain* $\Omega_\rho$ is either $B_\rho$ or $B^2_\rho$, the same choice in both spaces; it is
invariant under rotations of $X$ (resp. $x$) and corresponds to the same set of $(|X|,y)$ in both spaces.

Two elementary facts are used. First, if $P(x)=r^dY_{d,a}(x/r)$ is the harmonic polynomial of $Y_{d,a}$ and $\Phi(X,y)$
is smooth and radial in $X$, then $\Phi(|x|,y)$ is smooth on $\mathbb R^3\times\mathbb R^3$ (it is $\Phi$ composed with the
linear embedding $x\mapsto(x,0)$), and

$$\Delta_x\big(\Phi(|x|,y)P(x)\big)=P(x)\,(\Delta_X\Phi)(|x|,y),\tag{7.1}$$

because for radial $f$, $\Delta_3(fP)=P(f''+\frac2rf')+2\frac{f'}{r}\,x\cdot\nabla P+f\Delta P$, with $x\cdot\nabla P=dP$,
$\Delta P=0$, and $f''+\frac{2d+2}rf'=\Delta_{n_d}f$. Second, for $G$ locally integrable on $\mathbb R^3\times\mathbb R^3$ and
$\Phi$ bounded, radial in $X$ and vanishing outside a bounded set, polar coordinates in both factors give

$$\int_{\mathbb R^{n_d}\times\mathbb R^3}\Phi\;|X|^{-d}[G]_d(|X|,y)\,dX\,dy=|S^{n_d-1}|\int_{\mathbb R^3\times\mathbb R^3}
\Phi(|x|,y)\,P(x)\,G(x,y)\,dx\,dy ,\tag{7.2}$$

and $\int_{\Omega_\rho}\big||X|^{-d}[G]_d\big|\le C_d\,\rho^d\int_{\Omega_\rho}|G|$. In particular lifts of $L^1(\Omega_\rho)$ functions are
in $L^1(\Omega_\rho)$.

**Proposition 7.6 (tested lifted equation).** Let $\sigma\le\sigma_0$, let $b$ be the chart radius of Proposition 7.2 at
width $\sigma$ (taken $\le\min(r_0,s_0)$), $0<\rho\le b$, and let $\Omega_\rho$ be a chart domain (the joint ball $B_\rho$
or the product $B^2_\rho$). Let $\Theta\in K$ be $H^1$ in the spectators with
$J_\sigma\Theta=\Theta$. For a degree $d$ and a harmonic $Y_{d,a}$, put $u_\Theta(X,y)=\langle\Theta,a_d(|X|,y)\rangle$ on
$\Omega_\rho\subset\mathbb R^{n_d}\times\mathbb R^3$.

(a) $u_\Theta$ and

$$f_\Theta(X,y)=\Big(\frac Z{|X|}+\frac\zeta{|y|}\Big)u_\Theta-A(0,y)\big[\Theta,J_\sigma a_d(|X|,y)\big]-
\big\langle\Theta,|X|^{-d}[BF]_d(|X|,y)\big\rangle$$

lie in $L^1(\Omega_\rho)$, and $-\frac12(\Delta_X+\Delta_y)u_\Theta=f_\Theta$ in the sense of distributions on $\Omega_\rho$:
$\int u_\Theta\,\Delta\varphi=-2\int\varphi f_\Theta$ for all $\varphi\in C_c^\infty(\Omega_\rho)$.

(b) (Gauged form.) Let $\kappa=\kappa_d=Z/(d+1)$, let $h=e^{\zeta s}F$ be the gauged column, and put
$U_d(X,y)=e^{\kappa|X|+\zeta|y|}a_d(|X|,y)$, $g_d(X,y)=-e^{\kappa|X|}|X|^{-d}
[Bh]_d(|X|,y)$ and $u=\langle\Theta,U_d\rangle$. Let $\Omega_\rho^\circ=\Omega_\rho\setminus(\{X=0\}\cup\{y=0\})$, and let $C\in\mathbb R$.
Then $u\in H^1_{\rm loc}(\Omega_\rho^\circ)$ and, in the sense of distributions on $\Omega_\rho^\circ$,

$$-\tfrac12(\Delta_X+\Delta_y)u+\kappa\tfrac{X}{|X|}\cdot\nabla_Xu+\zeta\tfrac{y}{|y|}\cdot\nabla_yu-\big(\tfrac12\kappa^2+\tfrac12
\zeta^2+C\big)u=\langle\Theta,g_d\rangle-\big(A(0,y)+C\big)\big[\Theta,J_\sigma U_d\big].$$

Here $A(0,y)[\cdot,\cdot]$ is the unshifted form of Proposition 7.1; it is defined on pairs whose first entry is $\Theta$ and
whose second entry is $H^1$ in the spectators (as in Proposition 7.1). By Proposition 7.2(7), $J_\sigma$ may be replaced by
$J_{\sigma'}$ in (a) and (b) for every $\sigma'$ with $J_{\sigma'}\Theta=\Theta$. In (a) the equation holds equally with the
shifted form $q_{0,y}=A(0,y)+C_\sigma$ in place of $A(0,y)$ and the extra term $C_\sigma u_\Theta$ in $f_\Theta$.

*Proof.* *(a) The equation in $\mathbb R^6$.* Put $v(x,y)=\langle\Theta,F(x,y)\rangle$. Since $\Psi_\alpha\in H^2$, $F$ is
$H^2$ on $\Omega_\rho$ with values in $K$, so $v\in H^2(\Omega_\rho)$ and $\int v\,\Delta\psi=\int\psi\,\langle\Theta,\Delta F\rangle$
for $\psi\in C_c^\infty(\Omega_\rho)$. The planes $x=0$ and $y=0$ are null sets, so Proposition 7.1 gives, almost everywhere,

$$-\tfrac12\langle\Theta,\Delta F\rangle=\Big(\frac Zr+\frac\zeta s\Big)v-A(0,y)[\Theta,J_\sigma F]-\langle\Theta,BF\rangle=:g .$$

Each term of $g$ is in $L^1(\Omega_\rho)$: $\|F\|/r$ and $\|F\|/s$ because $F\in L^2$ and $1/r\in L^2_{\rm loc}(\mathbb R^3)$;
the form term because $F$ and $\nabla_qF$ are in $L^2$ (as $\Psi_\alpha\in H^1$) and the functional $\xi\mapsto A(0,y)
[\Theta,J_\sigma\xi]$ is bounded by $C_\Theta(\|\xi\|+\|\nabla_q\xi\|)$ (the tag-dependent potential is bounded on the support
of $\Theta$, the other Coulomb terms are form-bounded by Hardy's inequality); the last because $B$ is bounded on the support
of $\Theta$. Thus $\int v\,\Delta\psi=-2\int\psi\,g$.

*Radial tests suffice.* For $\varphi\in C_c^\infty(\Omega_\rho)$ let $\varphi^\sharp(X,y)=\int_{SO(n_d)}\varphi(gX,y)\,dg$ (Haar
probability measure). It is smooth, radial in $X$, supported in $\Omega_\rho$ (which is rotation invariant), and $\Delta\varphi^\sharp=(\Delta\varphi)^\sharp$.
Since $u_\Theta$ and $f_\Theta$ are radial in $X$, Fubini and the invariance of Lebesgue measure give $\int u_\Theta\Delta
\varphi=\int u_\Theta\Delta\varphi^\sharp$ and $\int\varphi f_\Theta=\int\varphi^\sharp f_\Theta$. So we may assume
$\varphi=\Phi$ radial in $X$.

*Lift.* Take $\psi(x,y)=\Phi(|x|,y)P(x)$, which lies in $C_c^\infty(\Omega_\rho)$. By (7.1), $\Delta\psi=P\,(\Delta\Phi)(|x|,y)$.
Apply (7.2) to $G=v$ with the radial function $\Delta\Phi$, and to $G=g$ with $\Phi$:

$$\int u_\Theta\,\Delta\Phi=|S^{n_d-1}|\int v\,\Delta\psi=-2|S^{n_d-1}|\int\psi\,g=-2\int\Phi\,|X|^{-d}[g]_d .$$

Here $u_\Theta=|X|^{-d}[v]_d$ because $\langle\Theta,\cdot\rangle$ commutes with the Bochner integral over the sphere. It
remains to identify the lift of $g$ with $f_\Theta$. The factor $Z/r+\zeta/s$ is radial in $x$, so it passes through the
angular integral and becomes $Z/|X|+\zeta/|y|$. The functional $\xi\mapsto A(0,y)[\Theta,J_\sigma\xi]$ is bounded on the
space of $\xi$ with $\|\xi\|+\|\nabla_q\xi\|<\infty$ and does not depend on $x$; for almost every $(r,y)$ the slice
$\omega\mapsto F(r\omega,y)$ is Bochner integrable in that space (Fubini), so the functional commutes with $[\cdot]_d$. The
last term is the lift of $\langle\Theta,BF\rangle$ by definition. The lift of an $L^1(\Omega_\rho)$ function is in $L^1(\Omega_\rho)$
by the bound after (7.2), which gives the integrability claims.

*(b)* For $\mu\ge0$ and a function $w$ on $\mathbb R^n\setminus\{0\}$ with $\mu(n-1)/2=\nu$, the product rule and
$\Delta e^{-\mu|X|}=(\mu^2-\mu(n-1)/|X|)e^{-\mu|X|}$ give the gauge identity

$$\Big(-\tfrac12\Delta_X-\frac{\nu}{|X|}\Big)\big(e^{-\mu|X|}w\big)=e^{-\mu|X|}\Big(-\tfrac12\Delta_X+\mu\tfrac{X}{|X|}\cdot
\nabla_X-\tfrac12\mu^2\Big)w\qquad(X\ne0),$$

in the sense of distributions on $\{X\ne0\}$. It applies in $X\in\mathbb R^{n_d}$ with $(\mu,\nu)=(\kappa,Z)$, because
$\kappa(n_d-1)/2=Z$, and in $y\in\mathbb R^3$ with $(\mu,\nu)=(\zeta,\zeta)$. Away from $X=0$ the lift is a smooth change of
variables, so $u_\Theta\in H^2_{\rm loc}(\Omega_\rho^\circ)$ and $u=e^{\kappa|X|+\zeta|y|}u_\Theta\in H^1_{\rm loc}(\Omega_\rho^\circ)$.
Apply both identities to $u_\Theta=e^{-\kappa|X|-\zeta|y|}u$ in (a), multiply by the smooth function $e^{\kappa|X|+\zeta|y|}$,
and use that $e^{\zeta s}$ passes through $[\cdot]_d$ and through the form ($e^{\zeta s}F=h$); finally subtract $Cu$ from
both sides, writing $Cu=C\langle\Theta,J_\sigma U_d\rangle$ on the right (as $J_\sigma\Theta=\Theta$). $\square$

Lean: `testedEquation_instance`, `testedEquation_instance_of_mask_width` (TheoremJTestedEquation), `degreeLift`
(TheoremJTestedEqLiftPolar).

### 7.5 The conormal tail: statement and the gauged chart problem

**Notation for the tail.** The conormal fields in $x$ are the dilation $\Lambda=x\cdot\nabla_x$ and the rotations
$\Omega_j=(x\times\nabla_x)_j$, $j=1,2,3$. A word is a finite sequence $\varpi$ of conormal fields, $V^\varpi$ the
corresponding composition, $|\varpi|$ its length; $D_y^\beta$ is a $y$-derivative of order $|\beta|$. Each conormal field commutes with $D_y^\beta$, with spectator
multipliers, with multiplication by functions of $y$, and with the angular projections $P_d$, $E_k$ (the rotations preserve
each degree, the dilation acts on $r$ only); $D_y^\beta$ commutes with spectator multipliers and with $P_d$, $E_k$. Conormal
fields do not commute with each other in general (rotations about different axes), nor with functions of $r$
($[\Lambda,f(r)]=rf'(r)$), so the letters of a word are applied in their order. For $0<\varepsilon<\frac12$ put $a_k=k+\frac12-\varepsilon$.
The gauged column is $h=e^{\zeta s}F$. For a width $\delta$ write $J_i=J_{8\delta 2^{-i}}$, so $J_0=J_{8\delta}$ and
$J_4=J_{\delta/2}$. Weights are $W=\mathfrak M^\mu\mathfrak S^\nu$ with $0\le\mu\le2$ and $0\le\nu\le\nu_{\max}$, where
$\mathfrak M$ is the field amplitude of §7.3 with smear $\eta_\rho$ and observation radius $r_o+\rho$. The shell of radius
$t$ is $A_t=\{t/2<r<2t\}\times B_{s_*}$.

**Theorem 7.7 (conormal tail).** Fix $m_0,j_0\in\mathbb N$, $\nu_{\max}\ge0$ and $0<\varepsilon<\frac12$. There is
$\delta_0>0$ such that for every $\delta\in(0,\delta_0]$ there are chart radii $r_*\le r_0$, $s_*\le s_0$, a smear bound
$\rho_0$ and an observation offset $r_o$ (the field amplitude is taken with observation radius $r_o+\rho$) with the following property. Let $\mathcal Q$ be the form domain of
Proposition 7.2 at width $\delta/2$. For every smear of radius $\rho\le\rho_0$ there are $C$ and $L_0$ such that for every
$l\ge L_0$, every ground ensemble, every $k\le m_0+1$, $i\le4$, every weight $W$, every $|\beta|\le2$ and every word with
$|\varpi|\le j_0$, the distributional derivatives $V^\varpi D_y^\beta(J_iWE_kh)$ on $(B_{r_*}\setminus\{0\})\times B_{s_*}$ are
functions with values in $\mathcal Q$ almost everywhere, and:

- **(T1)** $\displaystyle\iint_{B_{r_*}\times B_{s_*}}\Big(r^{-2a_k-2}\|D_y^\beta J_iWE_kh\|^2+r^{-2a_k}
\|D_y^\beta J_iWE_kh\|_{\mathcal Q}^2\Big)\,dx\,dy\le C^2$;
- **(T2)** for $0<t\le r_*/2$, $\displaystyle t^{-3}\iint_{A_t}\Big(\|V^\varpi D_y^\beta J_iWE_kh\|^2+t^2\|V^\varpi
D_y^\beta J_iWE_kh\|_{\mathcal Q}^2\Big)\,dx\,dy\le\big(C\,t^{k-\varepsilon}\big)^2$;
- **(T3)** for almost every $x\in B_{r_*}$, $J_0E_{m_0+1}F(x,\cdot)\in H^2(B_{s_*};K)$, and for almost every
$0<r'\le r_*/2$,
$\displaystyle\int_{S^2}\big\|J_0E_{m_0+1}F(r'\omega,\cdot)\big\|^2_{H^2(B_{s_*};K)}\,d\omega\le\big(C\,r'^{\,m_0+1-\varepsilon}
\big)^2$.

(T3) is stated for the ungauged column $F$. The proof occupies the rest of this section.

Lean: `twoHole_conormal_tail_2B_holds` (TwoHoleTailAssemblyFinal); the statement is
`twoHole_conormal_tail_2B_statement` (TwoHoleLiftStatements).

**Choice of scales.** Put $j_0'=\max(j_0,1)$ and $N_{\rm st}=(m_0+3)(3j_0'+3)+4$. The widths are $8\delta2^{-i}$,
$0\le i\le N_{\rm st}+6$, the smallest being $\sigma_{\min}=8\delta2^{-N_{\rm st}-6}$; take $\delta_0=\sigma_0/8$ with $\sigma_0$ the threshold of Proposition 7.2, so all widths are at most $8\delta\le\sigma_0$ and admissible there. We use
one form domain, $\mathcal Q=\mathcal Q_{\sigma_{\min}}$ with its norm; on vectors $J_i\xi$, $i\le4$ (which lie in $\mathcal Q_{\delta/2}$), this norm
is equivalent to the norm at width $\delta/2$ of the statement (change of width, Proposition 7.2), so the two choices give the
same theorem. Let $b_*$ be the smallest of the chart radii of Proposition 7.2 at the widths $8\delta2^{-i}$, $0\le i\le N_{\rm st}+6$; take $r_o=b_*/4$ and
$\rho_0=b_*/12$, so that Lemma 7.3 applies with observation radius $r_o+\rho$ and the observation radius is at least $4\rho$
(the patch convention of Section 2.4). The chart radii satisfy
$2r_*,2s_*\le\min(b_*,b_1,1)$ with $b_1$ as in Lemma 7.4, $2r_*\le r_0$, $2s_*\le s_0$ (so the chart $U$ below lies in the domain of the equation of Proposition 7.1; this also follows from $b_*\le\sigma_0/64$), and $2r_*\le r_E$, where $r_E$ is the
smallness radius of Lemma 7.9 below; all of these depend only on the data fixed before $\delta$ and on $\delta$.

For $0\le i\le N_{\rm st}+5$ fix radial cutoffs $\chi_i\in C_c^\infty(\mathbb R^3_x)$ and $\eta_i\in C_c^\infty(\mathbb R^3_y)$ with
values in $[0,1]$, $\chi_i=1$ on $B(r_*(1+\frac i{N_{\rm st}+6}))$, ${\rm supp}\,\chi_i\subset B(r_*(1+\frac{i+1}{N_{\rm st}+6}))$, and the same
for $\eta_i$ with $s_*$. Then $\chi_{i+1}=1$ on ${\rm supp}\,\chi_i$, $|\nabla\chi_i|\le C\chi_{i+1}$, and similarly for
$\eta_i$; every cutoff is supported in the chart $U=B_{2r_*}\times B_{2s_*}$, and $\chi_i\eta_i=1$ on $B_{r_*}\times B_{s_*}$.
A localization of index $i\le N_{\rm st}+4$ is

$$g=G\,\chi_i\eta_i\,w,\qquad G=J_iW,\qquad w=w_{a,\tau}(r)=(r^2+\tau^2)^{-a/2},$$

with a weight $W=\mathfrak M^\mu\mathfrak S^\nu$ ($0\le\mu\le2$, $0\le\nu\le\nu_{\max}+N_{\rm st}$), $0<\tau\le1$ and $0\le a\le a_{m_0+1}$. Its successor
is $g^+=G^+\chi_{i+1}\eta_{i+1}$ with $G^+=J_{i+1}W\mathfrak S^{1/2}$. By (J2), Lemma 7.3(3) and the choice of cutoffs,

$$|\nabla_qG|\le C\,G^+,\qquad |\nabla_x(\chi_i\eta_i)|+|\nabla_y(\chi_i\eta_i)|\le C\chi_{i+1}\eta_{i+1},\qquad
|\nabla_xw|\le\frac arw .\tag{7.3}$$

**The gauged equation.** Let $e=y/s$ and $\mathcal Y=-\frac12\Delta_y+\zeta e\cdot\nabla_y-\frac12\zeta^2$. A direct
computation gives $e^{\zeta s}L_y(e^{-\zeta s}\phi)=\mathcal Y\phi$, so by Proposition 7.1

$$\mathcal P h:=\big(L_x+\mathcal Y+A(x,y)\big)h=0\qquad\text{a.e. in }U .$$

Here $h\in H^2_{\rm loc}$, because $\nabla(e^{\zeta s})=\zeta e\,e^{\zeta s}$, $|\nabla e|\le 2/s$ and Hardy's inequality in $y$.

*Admissible columns and tests.* For fixed $l$ all masks, weights and tag-dependent potentials on the support of $J_{N_{\rm st}+6}$ are
bounded with bounded gradients, and the remaining Coulomb terms are form-bounded with respect to $-\Delta_q$; qualitative statements below use this, quantitative ones never do. A *column* is a $K$-valued distribution $u$ on $U$
(a continuous linear map from $C_c^\infty(U)$ to $K$); bounded symmetric spectator multipliers act on columns fibrewise, and
$\partial_x$, $\partial_y$ and the conormal fields act on them as on distributions. A column $u$ is admissible at index $i$ if
$J_iu$ is a function, $H^1$ in the spectators, with $J_iu\in L^2_{\rm loc}(U;\mathcal Q)$ and $J_iu\in H^1_{\rm loc}(U;K)$. No
regularity of $u$ itself is asserted where the mask vanishes.
A test of index $i$ is a function $\Phi=J_{i}\Psi$ with $\Psi\in H^1(U;K)$ having compact support in $U$ and $\Psi$ in $H^1$
in all variables (tags and spectators). For $u$ admissible at index $i+1$ and a test $\Phi$ of index $i$ put $\mathfrak b[\Phi,u]=\mathfrak b[\Phi,J_{i+1}u]$, where for a
function $u$

$$\mathfrak b[\Phi,u]=\iint_U\Big(\tfrac12\langle\nabla_x\Phi,\nabla_xu\rangle-\frac Zr\langle\Phi,u\rangle+\tfrac12
\langle\nabla_y\Phi,\nabla_yu\rangle+\zeta\langle\Phi,e\cdot\nabla_yu\rangle-\tfrac{\zeta^2}2\langle\Phi,u\rangle+A(x,y)[\Phi,u]
\Big)dx\,dy ,$$

where $A(x,y)[\Phi,u]=\frac12\langle\nabla_q\Phi,\nabla_qu\rangle+\langle\Phi,(\mathcal W_{\rm reg}-E_0)u\rangle$. All terms of
$\mathfrak b[\Phi,J_{i+1}u]$ are finite by the admissibility of $J_{i+1}u$ and Hardy's inequality for the pole. If $u$ is itself a
function, admissible at index $i+1$, the two expressions $\mathfrak b[\Phi,u]$ and $\mathfrak b[\Phi,J_{i+1}u]$ agree: $J_{i+1}=1$ and $\nabla_qJ_{i+1}=0$ on the support of $J_i$, which
contains the supports of $\Phi$ and $\nabla_q\Phi$, and $J_{i+1}$ commutes with $\nabla_x,\nabla_y$. In the same way the source
terms below, the energies and the costs of a column at index $i$ involve it only through $J_{i+1}u$. We say that $u$ solves $\mathcal Pu=\mathfrak f$
at index $i$ if $u$ is admissible at index $i+1$ and $\mathfrak b[\Phi,u]=\mathfrak f(\Phi)$ for all tests of index $i$, where
$\mathfrak f$ is an antilinear functional on these tests. Integration by parts in $x,y$ and Proposition 7.1 (with $J_i$ in
place of $J_\sigma$) show that $h$ is admissible at every index $\le N_{\rm st}+6$ and solves $\mathcal Ph=0$ at every index
$\le N_{\rm st}+5$.

If $g$ is a localization of index $i$ and $u$ is admissible at index $i+1$, then $g^2E_ku=J_i\cdot(J_iW^2\chi_i^2\eta_i^2w^2
E_ku)$ is a test of index $i$; this is the only kind of test used below.

**Energies.** For an admissible $u$, a localization $g$ of index $i$ (with its own $a$, $\tau$) and $k\ge0$, put

$$\mathfrak E_k[u;g]=\iint_U\Big(\|\nabla_x(gE_ku)\|^2+\frac{\|gE_ku\|^2}{r^2}+\|\nabla_y(gE_ku)\|^2+\|gE_ku\|_{\mathcal Q}^2\Big)
dx\,dy ,\qquad \mathfrak m[u;g]=\iint_U\|gu\|^2 ,$$

and the costs

$$\mathrm{Cost}_k[u;g]=\iint_Uw^2\Big(|\nabla_x\chi_i|^2\eta_i^2G^2+\chi_i^2|\nabla_y\eta_i|^2G^2+\chi_i^2\eta_i^2|\nabla_qG|^2
\Big)\|E_ku\|^2,\qquad \mathrm{Low}_k[u;g]=\sum_{d<k}\iint_U w_{a_d,\tau}^2\,\|G\chi_i\eta_iE_du\|^2_{\mathcal Q}.$$

The energy at level $0$ is $\mathfrak E_0[u;g]$ with $w=1$ (the base energy); the energy at level $k+1$ is $\mathfrak E_k[u;g]$
with $w=w_{a_k,\tau}$. The energies are numbers, possibly $+\infty$ a priori; for admissible $u$ and $\tau>0$ they are finite.

### 7.6 The angular energy inequality

**Lemma 7.8 (Hardy-type inequalities).** Let $H$ be a Hilbert space.
1. For $f\in H^1(\mathbb R^3;H)$ and $z_0\in\mathbb R^3$, $\int|f|^2|z-z_0|^{-2}\le4\int|\partial_\varrho f|^2\le4\int|\nabla f|^2$,
where $\partial_\varrho$ is the radial derivative about $z_0$.
2. (Angular Hardy) For $f,f'\in H^1(\mathbb R^3_x;H)$, $\int\langle\nabla f,\nabla f'\rangle=\sum_d\int\langle\nabla P_df,\nabla
P_df'\rangle$; in particular $\int|\nabla E_kf|^2\le\int|\nabla f|^2$. If $E_kf=f$, then $\int|\nabla f|^2\ge(k+\frac12)^2
\int|f|^2r^{-2}$.
3. (Shell trace) Let $f\in L^2(A;H)$ on $A=\{t/2<r<2t\}$ with $\Lambda f\in L^2(A;H)$. Then for almost every $r'\in(t/2,2t)$,
$\int_{S^2}|f(r'\omega)|^2d\omega\le C\,t^{-3}\int_A\big(|f|^2+|\Lambda f|^2\big)$, with $C$ absolute.
4. For $\phi\in H^1(B_s;H)$, $\int_{B_s}|\phi|^2|y|^{-2}\le C_s\|\phi\|^2_{H^1(B_s;H)}$. Consequently, for $|\mu|\le\mu_0$,
multiplication by $e^{\mu|y|}$ is bounded on $H^2(B_s;H)$, with norm depending only on $s$ and $\mu_0$.

*Proof.* (1) Take $z_0=0$ and $f$ smooth with compact support. Since ${\rm div}(z|z|^{-2})=|z|^{-2}$ in $\mathbb R^3$,
$\int|f|^2|z|^{-2}=-2{\rm Re}\int\langle f,|z|^{-1}\partial_\varrho f\rangle\le2(\int|f|^2|z|^{-2})^{1/2}(\int|\partial_\varrho
f|^2)^{1/2}$; conclude by density. (2) In polar coordinates $\int|\nabla f|^2=\int\!\!\int(|\partial_rf|^2+r^{-2}
|\nabla_\omega f|^2)r^2dr\,d\omega$. The projections $P_d$ commute with $\partial_r$, and the degree-$d$ harmonics are
eigenfunctions of the Laplace–Beltrami operator with eigenvalue $d(d+1)$, so both terms split orthogonally over $d$. For
$E_kf=f$, (1) gives $\int|\partial_rP_df|^2\ge\frac14\int|P_df|^2r^{-2}$, hence $\int|\nabla f|^2\ge\sum_{d\ge k}
(\frac14+d(d+1))\int|P_df|^2r^{-2}$, and $\frac14+d(d+1)=(d+\frac12)^2$. (3) In the variable $\varrho=\log r$ the dilation is
$\partial_\varrho$. For almost every $\omega$, $\varrho\mapsto f(e^\varrho\omega)$ is in $H^1(I;H)$ on $I=(\log\frac t2,\log2t)$
(Fubini for Sobolev functions on a product), so $\phi(\varrho)=\int_{S^2}|f(e^\varrho\omega)|^2d\omega$ is absolutely
continuous with $|\phi'|\le2\int_{S^2}|f||\Lambda f|$. The one-dimensional bound $\sup_I\phi\le|I|^{-1}\int_I\phi+\int_I|\phi'|$,
$|I|=\log4$, and $d\varrho\,d\omega=r^{-3}dx\le(t/2)^{-3}dx$ give the claim. (4) Extend $\phi$ to $\mathbb R^3$ with
$\|E\phi\|_{H^1}\le C_s\|\phi\|_{H^1(B_s)}$ and apply (1). For the multiplier, the first derivatives of $e^{\mu|y|}$ are
bounded by $|\mu|e^{|\mu|s}$ and the second by $C(1+|y|^{-1})$ on $B_s$; the product rule (valid across $y=0$, since the
products are in $L^2$) and the first part applied to $\phi$ bound the second derivatives of $e^{\mu|y|}\phi$. $\square$

Lean: `AngularEnergySection.hardy` (GenericAngularEnergy), `norm_drift_commutator_graph` (TwoHoleTailYShiftHardy),
`angular_shell_trace_of_dilation_on` (TwoHoleTailAssemblyLocalTrace), `logShellTrace_yCuspGauge_sobolevEquiv_holds`
(TwoHoleLogShellTrace).

**Lemma 7.9 (angular energy inequality).** There is $r_E>0$, depending only on $Z,\zeta,m_0,\varepsilon$ and the shift
$C_{\sigma_{\min}}$, with the following property (recall $2r_*\le r_E$). Let $k\le m_0+1$, let $g=G\chi_i\eta_iw_{a,\tau}$ be a
localization of index $i\le N_{\rm st}+4$ with $a\le a_k$, and let $u$ solve $\mathcal Pu=\mathfrak f$ at index $i$. Then

$$\mathfrak E_k[u;g]\le C\Big(\big|\mathfrak f(g^2E_ku)\big|+\mathrm{Cost}_k[u;g]+\mathrm{Low}_k[u;g]\Big),$$

with $C$ independent of $a$, $\tau$, $i$, $l$ and the ensemble.

*Proof.* Write $v=E_ku$ and $\chi=\chi_i$, $\eta=\eta_i$. The function $g$ is radial in $x$, so $gv=E_k(gu)$ has only
degrees $\ge k$. Let $c_k=\frac12\big((k+\frac12)^2-a_k^2\big)>0$ and $c=\min_{k\le m_0+1}c_k$.

*Step 1: only the increment couples degrees.* Split $u=v+\sum_{d<k}P_du$ in the second entry of
$\mathfrak b[g^2v,u]$. On each sphere $|x|=r$ the degree spaces are orthogonal in $K$ and in $\mathcal Q$; the operators
$\nabla_y$, $e\cdot\nabla_y$, $\nabla_q$, multiplication by $1/r$ and by $\mathcal W_{\rm reg}(c,R+y,q)-E_0$ preserve
degrees, and so, by Lemma 7.8(2), does the $x$-Dirichlet form. Hence every term of $\mathfrak b[g^2v,P_du]$ vanishes except
the part of $A(x,y)$ that depends on $x$:

$$\mathfrak b[g^2v,u]=\mathfrak b[g^2v,v]+\sum_{d<k}\iint\langle g^2v,B\,P_du\rangle .$$

*Step 2: the diagonal.* For real $g$, ${\rm Re}\langle\nabla(g^2v),\nabla v\rangle=|\nabla(gv)|^2-|\nabla g|^2|v|^2$ in
$x$ and in $y$, and Proposition 7.2(5) is the same identity in the spectators. So, with all integrals over $U$,

$$\begin{aligned}{\rm Re}\,\mathfrak b[g^2v,v]=&\ \tfrac12\textstyle\iint\|\nabla_x(gv)\|^2-\tfrac12\iint|\nabla_xg|^2\|v\|^2
-Z\iint\frac{\|gv\|^2}r+\tfrac12\iint\|\nabla_y(gv)\|^2-\tfrac12\iint|\nabla_yg|^2\|v\|^2\\
&+\zeta\,{\rm Re}\textstyle\iint\langle gv,e\cdot g\nabla_yv\rangle-\tfrac{\zeta^2}2\iint\|gv\|^2+\iint q_{x,y}[gv]-
C_{\sigma_{\min}}\iint\|gv\|^2-\tfrac12\iint|\nabla_qg|^2\|v\|^2 .\end{aligned}$$

*Step 3: the $x$-kinetic energy.* By (7.3), $|\nabla_xg|\le G\eta(w|\nabla\chi|+\chi\frac arw)$, so for $\theta\in(0,1]$,
$|\nabla_xg|^2\|v\|^2\le(1+\theta)a^2\frac{\|gv\|^2}{r^2}+(1+\theta^{-1})w^2|\nabla\chi|^2\eta^2G^2\|v\|^2$. By Lemma 7.8(2),
$\iint\|\nabla_x(gv)\|^2\ge(k+\frac12)^2\iint\|gv\|^2r^{-2}$. Hence, for $\lambda\in(0,1)$,

$$\tfrac12\iint\|\nabla_x(gv)\|^2-\tfrac12\iint|\nabla_xg|^2\|v\|^2\ge\tfrac\lambda2\iint\|\nabla_x(gv)\|^2+\tfrac12\big[(1-
\lambda)(k+\tfrac12)^2-(1+\theta)a_k^2\big]\iint\frac{\|gv\|^2}{r^2}-C_\theta\,\mathrm{Cost}_k[u;g].$$

Take $\theta=\lambda$ so small (depending on $k,\varepsilon$) that the bracket is at least $c_k$.

*Step 4: absorbed terms.* On $U$, $r\le2r_*\le r_E$. The pole gives $Z\iint\|gv\|^2/r\le Zr_E\iint\|gv\|^2/r^2$. For the drift,
$|\langle gv,e\cdot g\nabla_yv\rangle|\le\|gv\|(\|\nabla_y(gv)\|+|\nabla_yg|\|v\|)$, so
$\zeta|\iint\langle gv,e\cdot g\nabla_yv\rangle|\le\frac14\iint\|\nabla_y(gv)\|^2+\frac12\iint|\nabla_yg|^2\|v\|^2+
\frac32\zeta^2\iint\|gv\|^2$. Finally $\iint\|gv\|^2\le r_E^2\iint\|gv\|^2/r^2$. Choose $r_E$ with
$Zr_E+r_E^2(2\zeta^2+C_{\sigma_{\min}})\le c/4$. Proposition 7.2(2) gives $q_{x,y}[gv]\ge D^{-1}\|gv\|^2_{\mathcal Q}$.

*Step 5: lower degrees.* Fix $d<k$ and $p=k-d$. By Proposition 7.2(4), $B(x,y)=\sum_{1\le|\alpha|<p}\frac{x^\alpha}{\alpha!}
\partial_x^\alpha A(0,y)+R_p(x,y)$, where the $\partial_x^\alpha A(0,y)$ are multiplications independent of $x$. On each sphere,
$x^\alpha P_du$ has only degrees $\le d+|\alpha|<k$, so the polynomial part is orthogonal to $g^2v$. The remainder is a real
multiplication, so it commutes with $g$, and $|R_p[\xi,\xi']|\le K_pr^p\|\xi\|_{\mathcal Q}\|\xi'\|_{\mathcal Q}$:

$$\Big|\iint\langle g^2v,BP_du\rangle\Big|\le K_p\iint r^{k-d}\|gv\|_{\mathcal Q}\|gP_du\|_{\mathcal Q}\le\frac1{4Dk}\iint
\|gv\|_{\mathcal Q}^2+C\iint r^{2(k-d)}w^2\|G\chi\eta P_du\|^2_{\mathcal Q}.$$

On each sphere $\int\|P_d\xi\|^2_{\mathcal Q}d\omega\le\int\|E_d\xi\|^2_{\mathcal Q}d\omega$, and since $a\le a_k=a_d+k-d$ and
$r^2+\tau^2\le2$, $r^{2(k-d)}w_{a,\tau}^2\le(r^2+\tau^2)^{k-d-a}\le2^{a_k}w_{a_d,\tau}^2$. So the last integral is at most
$C\,\mathrm{Low}_k[u;g]$.

*Conclusion.* ${\rm Re}\,\mathfrak b[g^2v,u]={\rm Re}\,\mathfrak f(g^2v)$. Collecting Steps 1–5, with $|\nabla_yg|^2=
w^2\chi^2|\nabla\eta|^2G^2$ and $|\nabla_qg|^2=w^2\chi^2\eta^2|\nabla_qG|^2$,

$$\tfrac\lambda2\iint\|\nabla_x(gv)\|^2+\tfrac c4\iint\frac{\|gv\|^2}{r^2}+\tfrac14\iint\|\nabla_y(gv)\|^2+\tfrac1{2D}\iint
\|gv\|^2_{\mathcal Q}\le|\mathfrak f(g^2v)|+C\,\mathrm{Cost}_k[u;g]+C\,\mathrm{Low}_k[u;g].\qquad\square$$

Lean: `angular_energy_of_masked_equation` (GenericAngularMaskedPhysicalEstimate); the parts are in the GenericAngular
modules (`AngularEnergySection.hardy` in GenericAngularEnergy, and GenericAngularIMS, GenericAngularPhysicalDrift,
GenericAngularTaylorSelection, GenericAngularRadialCost).

**Lemma 7.10 (costs paid by the previous level).** Let $g=G\chi_i\eta_iw$ be a localization of index $i\le N_{\rm st}+3$, with
successor $g^+=G^+\chi_{i+1}\eta_{i+1}$, and let $u$ be admissible at index $i+2$. Then, with the same $\tau$:
1. if $k\ge1$ and $w=w_{a_k,\tau}$: $\mathrm{Cost}_k[u;g]\le C\,\mathfrak E_{k-1}[u;g^+w_{a_{k-1},\tau}]$;
2. if $w=w_{a_0,\tau}$: $\mathrm{Cost}_0[u;g]\le C\,\mathfrak E_0[u;g^+]$ (base energy);
3. if $w=1$: $\mathrm{Cost}_0[u;g]\le C\,\mathfrak m[u;g^+]$;
4. (mass of a derivative) if $u=Vu''$ with $V$ a conormal field or $V=\partial_{y_j}$, then $\mathfrak m[u;G\chi_i\eta_i]\le
C\,\mathfrak E_0[u'';J_{i+1}W\chi_{i+1}\eta_{i+1}]$ (same weight $W$).

*Proof.* By (7.3), $\mathrm{Cost}_k[u;g]\le C\iint w^2\|g^+E_ku\|^2$. (1) $w_{a_k,\tau}^2=(r^2+\tau^2)^{-1}w_{a_{k-1},\tau}^2\le
r^{-2}w^2_{a_{k-1},\tau}$, and on each sphere $\int\|E_k\xi\|^2d\omega\le\int\|E_{k-1}\xi\|^2d\omega$; the radial function
$w$ and the multiplier $g^+$ commute with $E_k$. So the cost is at most $C\iint\|g^+w_{a_{k-1},\tau}E_{k-1}u\|^2/r^2$. (2)
$w_{a_0,\tau}^2\le r^{-2a_0}\le1+r^{-2}$ and $\iint\|g^+u\|^2\le4r_*^2\iint\|g^+u\|^2/r^2$. (3) is (7.3). (4) $J_i\le J_{i+1}$,
$|Vf|\le r|\nabla_xf|$ for each single conormal field $V$ (and $|\partial_{y_j}f|\le|\nabla_yf|$), and on the support of $\chi_i\eta_i$ the functions $\chi_{i+1},\eta_{i+1}$ equal $1$
with vanishing gradients, so $J_{i+1}W\nabla u''=\nabla(J_{i+1}W\chi_{i+1}\eta_{i+1}u'')$ there. $\square$

Lean: `pays_previous_inv`, `pays_base`, `angular_energy_paid_source_centered` (TwoHoleTailStepCosts).

### 7.7 Sources and derivative columns

**Source terms.** Fix an index $i$ and constants $K=(K_n)_{n\ge0}$. A source term on a column $u'$ admissible at index $i+1$ is
an antilinear functional of tests $\Phi$ of index $i$ of one of the following forms (integrals over $U$; as for $\mathfrak b$,
$u'$ enters through $J_{i+1}u'$):

- (S1) $\mathfrak s_1[u'](\Phi)=\iint\big(\frac12\langle\nabla_x\Phi,\nabla_xu'\rangle-\frac Zr\langle\Phi,u'\rangle\big)$, the
weak form of $L_xu'$;
- (S2) $\mathfrak s_2[u'](\Phi)=\iint\frac Zr\langle\Phi,u'\rangle$;
- (S3) $\mathfrak s_3^c[u'](\Phi)=\iint\langle\Phi,c\,u'\rangle$, where $c(x,y,q)$ is a real symmetric spectator function
depending on $(x,y)$, vanishing at $x=0$, such that for all multi-indices $\alpha,\beta$ and all $(x,y)$ in $U$,
$|\partial_x^\alpha\partial_y^\beta c(x,y)[\xi,\xi']|\le K_{|\alpha|+|\beta|}\|\xi\|_{\mathcal Q}\|\xi'\|_{\mathcal Q}$ (as a form, on
vectors supported in the support of $J_i$);
- (S4) $\mathfrak s_4^a[u'](\Phi)=\iint\langle\Phi,a\,u'\rangle$, where $a(y,q)$ is a real symmetric spectator function,
independent of $x$, with $|\partial_y^\beta a(y)[\xi,\xi']|\le K_{|\beta|}\|\xi\|_{\mathcal Q}\|\xi'\|_{\mathcal Q}$ for all $\beta$ and
$y$ in $U$;
- (S5) $\mathfrak s_5^c[u'](\Phi)=\zeta\iint\langle\Phi,c(y)\cdot\nabla_yu'\rangle$ with $c(y)\in\mathbb R^3$ and either
$|c|\le K_0/s$ (first kind) or $|c(y)|\le K_0\big(s^{-2}+s^{-1}|y-y_0|^{-1}\big)$ for some $y_0$ (second kind); in the second
case the derivatives $\partial_{y_m}u'$ are assumed admissible at index $i+1$.

In (S3) and (S4) the coefficient is moreover smooth in $(x,y)$ for fixed $l$, with bounded derivatives on configurations in the
support of $J_{N_{\rm st}+6}$. The coefficients that occur below are generated from $B$ and from $A(0,y)$ by the operations of
(7.4)–(7.6): derivatives along conormal fields and in $y$, composition with the flows of these fields, and averages along the
flows. Proposition 7.2(3),(4),(6) bounds the jets of $B$ and of $\partial_y^\beta A(0,y)$, $\beta\ne0$, at every finite order, and
the classes (S3), (S4) are closed under these operations (with $|x|,|t|\le1$, each new constant depends only on finitely many of
the old ones), as long as the flowed points stay in $U$. Bounds on all jets are needed for this closure: a coefficient bounded only as a
form, such as one that jumps across a hyperplane in $y$, has no $y$-derivative of the same type. Only $K_0,\dots,K_{m_0+2}$ enter
Lemma 7.11.

In (S3)–(S5) the coefficient is a multiplication, so it commutes with real spectator multipliers. Every source term except
(S3) preserves $x$-degrees.

**Lemma 7.11 (pairing bounds).** Let $g=G\chi_i\eta_iw$ be a localization of index $i$ with $a\le a_k$, $u$ admissible at
index $i+1$, and $\mathfrak s$ a source term on $u'$ with constants $K$. Then

$$\big|\mathfrak s(g^2E_ku)\big|\le C\big(\mathfrak E_k[u;g]+\mathrm{Cost}_k[u;g]\big)^{1/2}\,\mathfrak N_k[u';g]^{1/2},$$

$$\mathfrak N_k[u';g]=\mathfrak E_k[u';g]+\mathrm{Cost}_k[u';g]+\sum_{d<k}\mathfrak E_d[u';G\chi_i\eta_iw_{a_d,\tau}]
+\sum_m\mathfrak E_k[\partial_{y_m}u';g],$$

where the last sum is present only for (S5) of the second kind. $C$ depends on $K_0,\dots,K_{m_0+2}$, $m_0$, $\varepsilon$, but not on $a$,
$\tau$, $l$ or the ensemble.

*Proof.* Write $v=E_ku$ and $v'=E_ku'$, and $K$ for the largest of $K_0,\dots,K_{m_0+2}$. As in Step 1 of Lemma 7.9, every
term except (S3) sees only $v'$. From (7.3),
$\||\nabla_xg|f\|^2\le2a^2\|gf/r\|^2+2\iint w^2|\nabla\chi_i|^2\eta_i^2G^2\|f\|^2$, so
$\||\nabla_{x}g|v\|+\||\nabla_{y}g|v\|\le C(\mathfrak E_k[u;g]+\mathrm{Cost}_k[u;g])^{1/2}$, and the same for $u'$.
(S1): $\nabla_x(g^2v)=g\nabla_x(gv)+(\nabla_xg)gv$ and $g\nabla_xv'=\nabla_x(gv')-(\nabla_xg)v'$, so the kinetic part is at most
$\frac12(\|\nabla_x(gv)\|+\||\nabla_xg|v\|)(\|\nabla_x(gv')\|+\||\nabla_xg|v'\|)$; the pole part is as in (S2).
(S2): $Z\iint\|gv\|\|gv'\|/r\le Zr_E\|gv/r\|\|gv'/r\|$.
(S3): The diagonal part $\langle gv,c\,gv'\rangle$ is at most $Kr_E\|gv\|_{\mathcal Q}\|gv'\|_{\mathcal Q}$, since $c$ vanishes at
$x=0$. For $d<k$, Taylor's formula for $c$ at $x=0$ to order $k-d$ and the orthogonality argument of Step 5 of Lemma 7.9
leave the remainder, at most $Kr^{k-d}\|gv\|_{\mathcal Q}\|gP_du'\|_{\mathcal Q}$; it is bounded as there by
$\mathfrak E_k[u;g]^{1/2}\mathfrak E_d[u';G\chi_i\eta_iw_{a_d,\tau}]^{1/2}$.
(S4): $|\langle g^2v,av'\rangle|=|a[gv,gv']|\le K\|gv\|_{\mathcal Q}\|gv'\|_{\mathcal Q}$.
(S5), first kind: $|\langle g^2v,c\cdot\nabla_yv'\rangle|\le K\|gv/s\|\,\|g\nabla_yv'\|\le2K\|\nabla_y(gv)\|(\|\nabla_y(gv')\|
+\||\nabla_yg|v'\|)$ by Lemma 7.8(1) in $y$ ($gv$ has compact support in $y$). Second kind: Lemma 7.8(1) with centres $0$
and $y_0$ gives $\|g\,\partial_mv'/s\|+\|g\,\partial_mv'/|y-y_0|\|\le4\|\nabla_y(g\partial_mv')\|$, and $\|gv/s\|\le
2\|\nabla_y(gv)\|$. $\square$

Lean: `word_source_bound` (TwoHoleTailWordSource), `angular_energy_word_step` (TwoHoleTailWordStep).

**The commutators.** For the operator $\mathcal P=L_x+\mathcal Y+A(x,y)$ and $V\in\{\Lambda,\Omega_1,\Omega_2,\Omega_3,
\partial_{y_1},\partial_{y_2},\partial_{y_3}\}$, formally,

$$[\mathcal P,\Lambda]=2L_x+\frac Zr-(\Lambda B),\qquad[\mathcal P,\Omega_j]=-(\Omega_jB),\qquad[\mathcal P,\partial_{y_j}]=
-\zeta(\partial_{y_j}e)\cdot\nabla_y-(\partial_{y_j}A(0,y))-(\partial_{y_j}B).\tag{7.4}$$

These follow from $[\Delta_x,\Lambda]=2\Delta_x$, $\Lambda r^{-1}=-r^{-1}$, $[\Delta_x,\Omega_j]=0=\Omega_jr^{-1}$, $\Lambda A(0,y)=
\Omega_jA(0,y)=0$, and $[\partial_{y_j},e\cdot\nabla_y]=(\partial_{y_j}e)\cdot\nabla_y$. Here $(\Lambda B)$, $(\Omega_jB)$ and
$(\partial_{y_j}B)$ are coefficients of type (S3) (they vanish at $x=0$, and Proposition 7.2(3)–(4) gives their jets),
$\partial_{y_j}A(0,y)$ is of type (S4) (Proposition 7.2(6)), and $|\partial_{y_j}e|\le1/s$, $|\partial_{y_j}\partial_{y_m}e|\le
3/s^2$. Applied to source terms, $V$ acts by the Leibniz rule:

$$\begin{aligned}
\Lambda:&\ \ \mathfrak s_1[u']\mapsto\mathfrak s_1[\Lambda u']-2\mathfrak s_1[u']-\mathfrak s_2[u'],\quad
\mathfrak s_2[u']\mapsto\mathfrak s_2[\Lambda u']-\mathfrak s_2[u'],\quad
\mathfrak s_3^c[u']\mapsto\mathfrak s_3^c[\Lambda u']+\mathfrak s_3^{\Lambda c}[u'],\\
&\ \ \mathfrak s_4^a[u']\mapsto\mathfrak s_4^a[\Lambda u'],\quad\mathfrak s_5^c[u']\mapsto\mathfrak s_5^c[\Lambda u'];\\
\Omega_j:&\ \ \mathfrak s[u']\mapsto\mathfrak s[\Omega_ju'],\ \text{plus}\ \mathfrak s_3^{\Omega_jc}[u']\ \text{for (S3)};\\
\partial_{y_j}:&\ \ \mathfrak s[u']\mapsto\mathfrak s[\partial_{y_j}u'],\ \text{plus}\ \mathfrak s_3^{\partial_{y_j}c}[u'],\
\mathfrak s_4^{\partial_{y_j}a}[u'],\ \mathfrak s_5^{\partial_{y_j}c}[u']\ \text{for (S3), (S4), (S5)}.
\end{aligned}\tag{7.5}$$

For a functional $\mathfrak f=\sum\mathfrak s$ write $V\mathfrak f$ for the image under (7.5) and put $\mathfrak f^V=V\mathfrak f+
[\mathcal P,V]u$, read through (7.4) as source terms on $u$.

**Lemma 7.12 (derivative columns).** Fix $l$ and the ensemble. Let $u$ solve $\mathcal Pu=\mathfrak f$ at index $i+2$, where
$\mathfrak f$ is a finite sum of source terms (with coefficients in the classes above) on columns $u'_1,\dots,u'_m$
admissible at index $i+3$. Let $V$ be a conormal
field or $\partial_{y_j}$, and assume that the $Vu'_l$ are admissible at index $i+2$, together with $V\partial_{y_m}u'_l$ for
(S5) terms of the second kind. If $V=\partial_{y_j}$, assume moreover that the (S5) terms of $\mathfrak f$ are of the first
kind with coefficients $\partial_{y_m}e$, and that the $\partial_{y_m}u'_l$ of these terms are admissible at index $i+2$. Then
the distributional derivative $Vu$ is admissible at index $i+1$, and $\mathcal P(Vu)=\mathfrak f^V$ at index $i$. In
particular $\mathfrak f^V$ is a finite sum of source terms on $u$, on the $u'_l$ and on the $Vu'_l$.

*Proof.* *Flows and quotients.* Let $\phi_t$ be the flow of $V$: $\phi_t(x,y)=(e^tx,y)$ for $\Lambda$, $(R_tx,y)$ with $R_t$
the rotation of angle $t$ about the $j$-th axis for $\Omega_j$, and $(x,y+te_j)$ for $\partial_{y_j}$. Put $u_t=u\circ\phi_t$ and
$D_tu=(u_t-u)/t$ for $0<|t|\le t_0$, where $t_0$ is so small that $\phi_{\pm t}$ maps the support of $\chi_{i'}\eta_{i'}$ into
$\{\chi_{i'+1}\eta_{i'+1}=1\}$ for all $i'$. The masks do not depend on $(x,y)$, so $u_t$ and $D_tu$ are admissible at index
$i+3$ on the smaller chart. Change variables $(x,y)\mapsto\phi_t(x,y)$ in the weak equation of $u$ (test $\Phi\circ\phi_t^{-1}$,
Jacobian $e^{3t}$ for the dilation, $1$ otherwise) and put $\mathfrak f\circ\phi_t(\Phi)=J_t^{-1}\mathfrak f(\Phi\circ
\phi_t^{-1})$. Since $\mathcal Y$ and $A(0,y)$ are invariant under the $x$-flows, $L_x$ is invariant under rotations and $y$-shifts, and
under $y$-shifts only the drift coefficient $e$ and $A(x,y)$ move, this gives, at index $i+2$ and with $B_t=B\circ\phi_t$, $A_t=A\circ\phi_t$, $e_t=e\circ
\phi_t$:

$$\begin{aligned}
\Lambda:&\quad\mathcal P D_tu=\frac{\mathfrak f\circ\phi_t-\mathfrak f}t+\frac{1-e^{-2t}}t\,L_xu_t+\frac{e^{-t}-e^{-2t}}t\,
\frac Zr\,u_t+\frac{B-B_t}t\,u_t ,\\
\Omega_j:&\quad\mathcal P D_tu=\frac{\mathfrak f\circ\phi_t-\mathfrak f}t+\frac{B-B_t}t\,u_t ,\\
\partial_{y_j}:&\quad\mathcal P D_tu=\frac{\mathfrak f\circ\phi_t-\mathfrak f}t-\zeta\,\frac{e_t-e}t\cdot\nabla_yu_t-\frac{A_t-A}t\,
u_t .
\end{aligned}\tag{7.6}$$

For the dilation the weak equation of $u_t$ reads $(e^{-2t}L_x+(e^{-2t}-e^{-t})\frac Zr+\mathcal Y+A(0,y)+B_t)u_t=
\mathfrak f\circ\phi_t$, because the $x$-Dirichlet form scales by $e^{-2t}$ and the pole by $e^{-t}$; subtracting
$\mathcal Pu=\mathfrak f$ and dividing by $t$ gives the first line. The other lines are obtained in the same way.

*The quotient sources are source terms.* $(B-B_t)/t=-\int_0^1(VB)\circ\phi_{\theta t}\,d\theta$ is of type (S3) (it vanishes at
$x=0$ and has uniform jets). $(A_t-A)/t$ is the average of $\partial_{y_j}A$ along the segment, so it splits into an (S4)
term (from $A(0,\cdot)$) and an (S3) term (from $B$). $|e(y+te_j)-e(y)|\le2|t|/s$, so $(e_t-e)/t$ is an (S5) coefficient of the
first kind. The bounded scalars $(1-e^{-2t})/t$ and $(e^{-t}-e^{-2t})/t$ multiply (S1) and (S2) terms on $u_t$. Finally,
$\mathfrak f\circ\phi_t$ is computed termwise by the same change of variables: (S1) on $u'$ becomes $e^{-2t}\mathfrak s_1
[u'_t]+(e^{-2t}-e^{-t})\mathfrak s_2[u'_t]$ for the dilation and $\mathfrak s_1[u'_t]$ otherwise; (S2) becomes $e^{-t}
\mathfrak s_2[u'_t]$ for the dilation; (S3)–(S5) become the same types with coefficients $c\circ\phi_t$, $a\circ\phi_t$ on
$u'_t$. The quotient of a product is $(\text{quotient of the coefficient})\cdot u'_t+(\text{coefficient})\cdot D_tu'$. The
quotient of an (S3) coefficient is of type (S3); of an (S4) coefficient, of type (S4); of an (S5) coefficient (this occurs only
under $y$-shifts, where by assumption $c=\partial_{y_m}e$), it satisfies
$|(c(y+te_j)-c(y))/t|\le s^{-1}|y+te_j|^{-1}+4s^{-2}$, an (S5) coefficient of the second kind with $y_0=-te_j$. (For
$c=\partial_{y_m}e=(e_m-e_me)/s$ this follows from $|1/|y+te_j|-1/s|\le|t|/(s|y+te_j|)$ and $|e(y+te_j)-e(y)|\le2|t|/s$.)

*Uniform bounds.* Let $\mathcal K\subset U$ be compact. Choose radial cutoffs $\chi',\chi''$ in $x$ and $\eta',\eta''$ in $y$, with
values in $[0,1]$ and supported in $U$, such that $\chi'\eta'=1$ on a neighbourhood of $\mathcal K$ and $\chi''\eta''=1$ on the
images of ${\rm supp}\,\chi'\eta'$ under $\phi_{\theta t}$, $|\theta t|\le t_0$ (shrinking $t_0$ according to $\mathcal K$).
Lemmas 7.9–7.11 hold with $\chi',\eta'$ in place of $\chi_{i+1},\eta_{i+1}$ and $\chi'',\eta''$ in place of $\chi_{i+2},\eta_{i+2}$,
with constants depending on these cutoffs: their proofs use only that the second pair equals $1$ on the support of the first
and the bounds on the gradients. In this proof all constants may depend on $\mathcal K$ and on $l$. Since
$D_t(J_{i'}u'_l)=\int_0^1(VJ_{i'}u'_l)\circ\phi_{\theta t}\,d\theta$, Minkowski's inequality and a change of variables bound the
energies of $D_tu'_l$ at index $i+1$ on ${\rm supp}\,\chi'\eta'$ by those of $Vu'_l$ at index $i+2$ on a compact subset of $U$,
uniformly in $t$; likewise for $u_t$, $u'_t$ and the $y$-derivatives in second-kind terms. Apply Lemma 7.9 at level $0$ ($k=0$,
$w=1$, $W=1$) to $D_tu$ with the localization $J_{i+1}\chi'\eta'$, and bound the right side of (7.6) by Lemma 7.11. The cost of
$D_tu$ is at most $C\,\mathfrak m[D_tu;J_{i+2}\mathfrak S^{1/2}\chi''\eta'']$ (Lemma 7.10(3)). For fixed $l$ the weight
$\mathfrak S\le2N-3$ is bounded, and $D_t(J_{i+2}u)$ is an average of $(VJ_{i+2}u)\circ\phi_{\theta t}$ with $|V f|\le C|\nabla f|$ on
$U$, so this mass is at most $C\iint_{\mathcal K''}\|\nabla_{x,y}(J_{i+2}u)\|^2$ for a compact $\mathcal K''\subset U$, which is
finite because $u$ is admissible at index $i+3$. After Young's inequality, $\mathfrak E_0[D_tu;J_{i+1}\chi'\eta']$ is bounded
uniformly in $t$.

*Existence.* Hence $J_{i+1}\chi'\eta'D_tu$ is bounded in $H^1(U;K)\cap L^2(U;\mathcal Q)$, and a subsequence converges weakly as
$t\to0$. Since $D_tu\to Vu$ in distributions, the limit is $J_{i+1}\chi'\eta'Vu$. As $\mathcal K$ is arbitrary and distributional
derivatives are unique (so the limits on overlapping compact sets agree), $J_{i+1}Vu\in H^1_{\rm loc}(U;K)\cap
L^2_{\rm loc}(U;\mathcal Q)$: the column $Vu$ is admissible at index $i+1$.

*The equation.* Let $\Phi=J_i\sum_n\varphi_n\xi_n$ (a finite sum) with $\varphi_n\in C_c^\infty(U)$ and $\xi_n\in K$ of
class $H^1$ in the spectators. Such tests are dense in the
tests of index $i$, and both sides of the claimed equation are continuous in $\Phi$ (for fixed $l$, by the admissibility of
$Vu$, $u$, $u'_l$, $Vu'_l$, Lemma 7.8(1) for the poles and drifts, and the form-boundedness of the potential on the support of
$J_i$). For such $\Phi$, apply the weak equation of $u$ to the test $V^*\Phi$, where $V^*=-\Lambda-3$, $-\Omega_j$, $-\partial_{y_j}$ is
the formal adjoint ($\iint\langle\Phi,Vf\rangle=\iint\langle V^*\Phi,f\rangle$),
and move $V$ onto $u$ and the $u'_l$ in every term by integration by parts; all integrands are integrable by the admissibility
just proved. For $V=\partial_{y_j}$ the integration by parts meets the singular coefficients $e$ and $\partial_{y_m}e$ at $y=0$.
Perform it first with $\Phi$ replaced by $(1-\vartheta(y/\epsilon))\Phi$, where $\vartheta$ is a fixed cutoff equal to $1$ near $0$,
and let $\epsilon\to0$. The extra terms live on the layer $\epsilon<|y|<2\epsilon$, where $|\nabla\vartheta(y/\epsilon)|\le C/s$; the
worst, from an (S5) coefficient $\partial_{y_m}e$, is at most $C\|\Phi/s\|_{L^2({\rm layer})}\|\nabla_y(J_{i+1}u'_l)/s\|_{L^2({\rm layer})}$.
Both norms are finite over a fixed neighbourhood of the plane $y=0$, by Lemma 7.8(1) and the admissibility of the
$\partial_{y_m}u'_l$, so the product tends to $0$. The terms where $V$ falls on a coefficient ($\Lambda$ on $|\nabla_x|^2$ and $r^{-1}$, $V$ on $B$, $\partial_{y_j}$ on
$e$ and on $A(0,y)$, and $V$ on the coefficients of $\mathfrak f$) are exactly (7.4) and (7.5). $\square$

The identities (7.4) are `dilation_laplacian_commutator`, `rotation_laplacian_commutator` (GenericConormalLaplacian) and
`ConormalGenerator.coulomb_source` (GenericConormalCoulombSource); the source lists and their ranks are
`conormalWordSources_shorter` (GenericConormalWordSources) and `original_word_equation`
(GenericConormalOriginalWordEquation).
Lean: `exists_word_graph_source` (GenericConormalGraphSources), `twoColumn_conormal_graphs_of_steps`
(PhysicalConormalGroundFinite), `norm_drift_commutator_graph` (TwoHoleTailYShiftHardy), `physical_double_limit`
(TwoHoleTailPhysicalDoubleLimit).

### 7.8 The induction and the proof of Theorem 7.7

**Columns, ranks and stages.** For $|\varpi|\le j_0'$ and $|\beta|\le2$ the column $u^{\varpi,\beta}=V^\varpi D^\beta_yh$, a
$K$-valued distribution on $U$, is built as follows: if $\varpi\ne\varnothing$ has first letter $V$, $\varpi=V\varpi''$, then $u^{\varpi,\beta}=Vu^{\varpi'',\beta}$; if
$\varpi=\varnothing\ne\beta$, then $u^{\varnothing,\beta}=\partial_{y_j}u^{\varnothing,\beta-e_j}$ with $j$ the first index such that
$\beta_j>0$. Since $y$-derivatives commute with each other and with the conormal fields, $u^{\varpi,\beta}=V^\varpi D^\beta_yh$,
with the letters of $\varpi$ applied in their order. Function regularity is asserted only for masked columns. The rank is
$\varrho(\varpi,\beta)=3|\varpi|+|\beta|$. A column has levels $\ell=0,1,\dots,m_0+2$; its energy at level $\ell$, index $i$,
weight $W$ and regularization $\tau$ is

$$\mathcal E_\ell^i[u;W]=\mathfrak E_0[u;J_iW\chi_i\eta_i]\ (\ell=0),\qquad\mathcal E_\ell^i[u;W]=\mathfrak E_{\ell-1}
[u;J_iW\chi_i\eta_i\,w_{a_{\ell-1},\tau}]\ (\ell\ge1).$$

The stage of $(\varpi,\beta,\ell)$ is $\nu=(m_0+3)\varrho(\varpi,\beta)+\ell+1$. Stages run from $1$ to
$(m_0+3)(3j_0'+2)+m_0+3=N_{\rm st}-4$. A column of smaller rank has all its stages below every stage of a column of larger rank.
Solving at index $i$ implies solving at every smaller index, and the same for admissibility, because $J_iJ_{i'}=J_{i'}$ for
$i'<i$.

**Proposition 7.13 (induction).** Let $l\ge L_0$ and let the ensemble be arbitrary. For every column with $|\varpi|\le j_0'$,
$|\beta|\le2$, and every level $\ell$, with $\nu=\nu(\varpi,\beta,\ell)$ and $\nu_0=\nu(\varpi,\beta,0)$:

- (E) $u^{\varpi,\beta}$ is admissible at index $N_{\rm st}-\nu_0+2$ and solves $\mathcal Pu^{\varpi,\beta}=\mathfrak f^{\varpi,\beta}$ at index
$N_{\rm st}-\nu_0+1$, where $\mathfrak f^{\varpi,\beta}$ is a finite sum of source terms, with constants $K$ independent of $l$ and the
ensemble, on columns of rank smaller than $\varrho(\varpi,\beta)$ (for (S5) terms of the second kind, the $\partial_{y_m}$
of those columns are columns of rank smaller than $\varrho(\varpi,\beta)$);
- (B) for every $i\le N_{\rm st}-\nu$, every weight $W=\mathfrak M^\mu\mathfrak S^{\nu'}$ with $\mu\le2$ and $\nu'\le\nu_{\max}+(N_{\rm st}-\nu)/2$,
and every $\tau\in(0,1]$: $\mathcal E^i_\ell[u^{\varpi,\beta};W]\le C$.

*Proof.* Stage $0$ is the mass of the root: for $i\le N_{\rm st}+1$ and every weight with $\mu\le2$ and any $\nu'$,
$\mathfrak m[h;J_iW\chi_i\eta_i]\le e^{2\zeta}\iint\mathfrak M^4\mathfrak S^{2\nu'}\|J_i\chi_i\eta_iF\|^2\le C$ by
Proposition 7.5(3), applied with $\sigma=8\delta$ and the nested localizations $J_i\chi_i\eta_i$, $i\le N_{\rm st}+5$. We prove (E) and
(B) by induction on the stage.

*(E).* For the root, $\mathfrak f=0$ (§7.5). Otherwise $u^{\varpi,\beta}=Vu$ with $u$ a column of rank $\varrho-3$ or
$\varrho-1$, whose initial stage $\nu(\cdot,\cdot,0)$ is at most $\nu_0-(m_0+3)$. By (E) for $u$ and for the columns of its sources, $u$ solves its
equation at index $N_{\rm st}-\nu_0+m_0+4$, its source columns $u'_l$ are admissible there, and the columns $Vu'_l$ (and
$V\partial_{y_m}u'_l$) have rank smaller than $\varrho$, so they are admissible at index $N_{\rm st}-\nu_0+m_0+5$. The assumptions of
Lemma 7.12 on (S5) terms hold. They concern only $V=\partial_{y_j}$, which is applied when $\varpi=\varnothing$; then the predecessor
is $u^{\varnothing,\beta'}$ with $|\beta'|\le1$, and its only (S5) terms come from (7.4), with coefficients $\partial_{y_m}e$ (first
kind). The column $u^{\varnothing,\beta}$ with $|\beta|=2$ acquires an (S5) term of the second kind, with coefficient
$\partial_{y_j}\partial_{y_m}e$ acting on $\nabla_yh$. Under the later conormal letters this term stays on a column $V^{\varpi'}h$
without $y$-letters, whose $y$-derivatives $\partial_{y_m}V^{\varpi'}h$ have rank $3|\varpi'|+1$, smaller than the rank
$3|\varpi|+2$ of the column $u^{\varpi,\beta}$ being built, since $|\varpi'|\le|\varpi|$. Lemma 7.12 with $i=N_{\rm st}-\nu_0+1$ gives (E); the ranks of the
source columns of $u^{\varpi,\beta}$ are those of $u$, $u'_l$ and $Vu'_l$, all smaller than $\varrho$. The constants $K=(K_n)$ of the source terms are
bounds for jets of $B$ (Proposition 7.2(3),(4)), of $A(0,y)$ (Proposition 7.2(6)) and of $e$.

*(B).* Fix $(\varpi,\beta,\ell)$, $i\le N_{\rm st}-\nu$, $W$ and $\tau$, and write $u=u^{\varpi,\beta}$, $k=\max(\ell-1,0)$, and $g$ for the
localization of $\mathcal E^i_\ell$. By (E), Lemma 7.9 applies. By Lemma 7.11 and Young's inequality,
$|\mathfrak f^{\varpi,\beta}(g^2E_ku)|\le\frac1{2C}(\mathfrak E_k[u;g]+\mathrm{Cost}_k[u;g])+C'\sum_{u'}\mathfrak N_k[u';g]$,
so

$$\mathfrak E_k[u;g]\le C\Big(\mathrm{Cost}_k[u;g]+\mathrm{Low}_k[u;g]+\sum_{u'}\mathfrak N_k[u';g]\Big).$$

Every term on the right is paid by an energy of smaller stage, as follows (Lemma 7.10 converts each cost into an energy):

| term | paid by | stage | index | weight |
|---|---|---|---|---|
| $\mathrm{Cost}$, $\ell=0$, root | mass of $h$ (Proposition 7.5) | $0$ | $i+1$ | $W\mathfrak S^{1/2}$ |
| $\mathrm{Cost}$, $\ell=0$, $u=Vu''$ | level $0$ of $u''$ (Lemma 7.10(3),(4)) | $\le\nu-3$ | $i+2$ | $W\mathfrak S^{1/2}$ |
| $\mathrm{Cost}$, $\ell=1$ | level $0$ of $u$ (Lemma 7.10(2)) | $\nu-1$ | $i+1$ | $W\mathfrak S^{1/2}$ |
| $\mathrm{Cost}$, $\ell\ge2$ | level $\ell-1$ of $u$ (Lemma 7.10(1)) | $\nu-1$ | $i+1$ | $W\mathfrak S^{1/2}$ |
| $\mathrm{Low}$, $\ell\ge2$ | levels $1,\dots,\ell-1$ of $u$ | $<\nu$ | $i$ | $W$ |
| $\mathfrak N_k[u';g]$ | levels $\le\ell$ of $u'$ (and of $\partial_{y_m}u'$); their costs as in the first four lines | $<\nu$ | $\le i+2$ | $\le W\mathfrak S^{1/2}$ |

In the last line the columns have rank smaller than $\varrho$, so all their stages are below $\nu$. If an energy of stage
$\nu^\flat<\nu$ is used at index $i^\flat\le i+2$ with weight exponent $\nu'^\flat\le\nu'+\frac12$, then $i^\flat\le N_{\rm st}-\nu^\flat$
(for $i^\flat=i+2$ the stage drops by at least $3$) and $\nu'^\flat\le\nu_{\max}+(N_{\rm st}-\nu^\flat)/2$; so the induction hypothesis
covers it. Hence $\mathcal E^i_\ell[u;W]\le C$. The constants do not depend on $\tau$, $l$ or the ensemble, since those of
Lemmas 7.9–7.11 and Proposition 7.5 do not. $\square$

Lean: `max_pad_induction_ok` (TwoHoleTailAssemblyMaxPad), `word_pad_engine` (TwoHoleTailAssemblyXLayer),
`yword_pad_assembly` (TwoHoleTailAssemblyYLayer).

*Proof of Theorem 7.7.* Take the scales of §7.5, $L_0$ from Propositions 7.2 and 7.5, and apply Proposition 7.13. The top
stage is $N_{\rm st}-4$, so every column with $|\varpi|\le j_0'$, $|\beta|\le2$ has, at every level, index $i\le4$ and weight exponent
$\nu\le\nu_{\max}+2$, energy at most $C$. Symmetric multipliers in $q$ and the projections $E_k$ commute with
$V^\varpi D^\beta_y$, so $V^\varpi D^\beta_y(J_iWE_kh)=J_iWE_ku^{\varpi,\beta}$ in distributions on $(B_{r_*}\setminus\{0\})\times
B_{s_*}$, and this is in $L^2_{\rm loc}(\mathcal Q)$ by admissibility. On $B_{r_*}\times B_{s_*}$, $\chi_i\eta_i=1$. Norms in
$\mathcal Q$ at width $\delta/2$ are bounded by $C$ times those at width $\sigma_{\min}$ on these vectors.

(T1) The energy at level $k+1$ of $u^{\varnothing,\beta}$ dominates $\iint_{B_{r_*}\times B_{s_*}}(r^2+\tau^2)^{-a_k}
(r^{-2}\|J_iWE_ku^{\varnothing,\beta}\|^2+\|J_iWE_ku^{\varnothing,\beta}\|^2_{\mathcal Q})$. Let $\tau\downarrow0$ (monotone
convergence).

(T2) The same bound holds for $u^{\varpi,\beta}$ with $|\varpi|\le j_0$. On $A_t$ with $2t\le r_*$, $r^{-2a_k-2}\ge(2t)^{-2a_k-2}$
and $r^{-2a_k}\ge(2t)^{-2a_k}$, so $\iint_{A_t}\|\cdot\|^2\le Ct^{2a_k+2}$ and $t^2\iint_{A_t}\|\cdot\|_{\mathcal Q}^2\le
Ct^{2a_k+2}$. Since $2a_k+2-3=2(k-\varepsilon)$, this is (T2).

(T3) Take $k=m_0+1$, $i=0$, $W=1$ and $|\beta|\le2$. For almost every $x$, the slices $D^\beta_y(J_0E_{m_0+1}h)(x,\cdot)$ are the
$y$-derivatives of $J_0E_{m_0+1}h(x,\cdot)$ (Fubini for distributional derivatives), and they are in $L^2(B_{s_*};K)$ by
(T1); so $J_0E_{m_0+1}h(x,\cdot)\in H^2(B_{s_*};K)$. Apply Lemma 7.8(3) with $H=L^2(B_{s_*};K)$ to $f=J_0E_{m_0+1}u^{\varnothing,
\beta}$, whose dilation is $J_0E_{m_0+1}u^{\Lambda,\beta}$ (here $j_0'\ge1$ is used), on the shells $A_t$ with $t=r_*2^{-n}$,
$n\ge1$. For almost every $r'\in(0,r_*/2]$ choose $n$ with $t\le r'<2t$; Lemma 7.8(3) and (T2) give
$\int_{S^2}\|f(r'\omega)\|^2_{L^2(B_{s_*};K)}d\omega\le Ct^{-3}\iint_{A_t}(\|f\|^2+\|\Lambda f\|^2)\le Ct^{2(m_0+1-\varepsilon)}
\le Cr'^{\,2(m_0+1-\varepsilon)}$. Summing over $|\beta|\le2$ bounds $\int_{S^2}\|J_0E_{m_0+1}h(r'\omega,\cdot)\|^2_{H^2(B_{s_*};K)}
d\omega$. Finally $F=e^{-\zeta s}h$, and multiplication by $e^{-\zeta s}$ is bounded on $H^2(B_{s_*};K)$ by Lemma 7.8(4); it
commutes with $J_0$ and $E_{m_0+1}$. $\square$

Lean: `T3_ungauge_of_shells` (TwoHoleTailAssemblyT3), `angular_shell_trace_of_dilation_on`
(TwoHoleTailAssemblyLocalTrace), `twoHole_conormal_tail_2B_holds` (TwoHoleTailAssemblyFinal).

## 8. The first lift and the gain lemma

This section proves that the weighted lifted mode has two $X$-derivatives more than the conormal tail gives it directly (order $d+3$ instead of $d+1$), at every degree $d\le m_0$, uniformly in the supercell and the ensemble. The engine is one lemma, the gain lemma: from a lifted mode with $p+1$ derivatives in $X$ and a source with $p$ derivatives, it produces $p+2$ derivatives in $X$. The first lift is two applications of it, at $p=d$ and $p=d+1$. Section 9 applies it a third time, at $p=d+2$, for the third derivative gained; there the drift coefficient is critical and is paid by the evenness of the mode. The lemma is stated here once, in the generality that both sections need.

**Results of this section.**

- [GAIN] Theorem 8.8 (gain lemma). Subcritical case $2p<n_d$ and endpoint case $p=d+2$. Outputs: $H_X^{p+2}H_y^2(K)$, $H_X^{p+1}H_y^3(K)$ and $H_X^{p+1}H_y^2(\mathcal Q)$.
- [LIFT] Theorem 8.9 (first lift).
- Lemma 8.3 (the first level from the tail). Its part (b), the source at $X$-order $d+1$ for all weights, is also the first source level used in Section 9. Lemma 8.1 (Hardy inequalities and dyadic assembly) and Lemma 8.2 (the $X$-drift) are used there as well.

**Results used.** [TAIL]: the bounds (T1) and (T2) of Theorem 7.7. [TWOCOL]: the mask properties (J1)–(J3) of §7.1; Proposition 7.2 (the exterior form, its IMS identity (5), second-tag fields (6), multipliers and locality (7), and the change of width); Lemma 7.3(1) and (4) (weight gradients and tag increments); Proposition 7.6(b) (the tested lifted equation in gauged form). Section 8.1 lists the precise forms used.

### 8.1 Setting

**Variables.** Fix the centre $c$ (charge $Z\ge0$), the nucleus $R$ (charge $\zeta>0$), chart radii $r_0,s_0$ as in [TAIL], a top degree $m_0$ and $\varepsilon\in(0,\tfrac12)$. For a degree $d\le m_0$ write $n=n_d=2d+3$ and $\kappa=\kappa_d=Z/(d+1)$; $X\in\mathbb R^n$, $y\in\mathbb R^3$. $B_r$ is the open ball of radius $r$ about the origin in whichever of $\mathbb R^n$, $\mathbb R^3$ is meant, and $B_r^2=B_r\times B_r$. Every function below takes values in $K$ (or in $\mathcal Q$, or in $L^2(\mathbb R^3;K)$), and $K$, $\mathcal Q$ and every operator on them depend on $l$ and on the ensemble. For a harmonic component $Y_{d,a}$ the lifted mode $U_d$ is radial in $X$ and solves, away from $X=0$, $y=0$,
$$
\bigl[-\tfrac12\Delta_X+\kappa\,\tfrac{X}{|X|}\cdot\nabla_X-\tfrac12\Delta_y+\zeta\,\tfrac{y}{|y|}\cdot\nabla_y+A(0,y)-\tfrac{\kappa^2}{2}-\tfrac{\zeta^2}{2}\bigr]U_d=g_d,\qquad g_d=-e^{\kappa|X|}|X|^{-d}[Bh]_d, \tag{8.1}
$$
with $B=A(x,y)-A(0,y)$ the first-tag increment of the spectator operator and $h=e^{\zeta s}F$. When a hole width $\sigma$ must be specified, $g_d$ is formed with the increment on the exterior set of width $\sigma$; under $J_{\sigma'}$ with $\sigma'\ge 2\sigma$ it does not depend on $\sigma$.

**Mixed regularity on balls.** $H_X^aH_y^b=H_X^aH_y^b(\mathbb R^n\times\mathbb R^3;K)$ is the space of $K$-valued functions whose weak derivatives $D_X^\alpha D_y^\beta$ with $|\alpha|\le a$, $|\beta|\le b$ lie in $L^2$, with the norm $\|F\|_{a,b}^2=\sum_{|\alpha|\le a,\,|\beta|\le b}\|D_X^\alpha D_y^\beta F\|_{L^2}^2$; $H_X^aH_y^b(\mathcal Q)$ is the same with values in $\mathcal Q$. By Fubini, $H_X^aH_y^b=H^a(\mathbb R^n;H^b(\mathbb R^3;K))$. A function $f$ is *bounded by $C$ in $H_X^aH_y^b$ on $B_r\times B_s$* if $f=F$ almost everywhere on $B_r\times B_s$ for some $F\in H_X^aH_y^b$, radial in $X$, with $\|F\|_{a,b}\le C$; it *lies in $H_X^aH_y^b$ on $B_r\times B_s$* if this holds for some $C$. This is the only notion of mixed regularity used in Sections 8–10. A function on $\mathbb R^n\times\mathbb R^3$ with values in $K$ is the same as a function on $\mathbb R^n$ with values in $L^2(\mathbb R^3;K)$, or on $\mathbb R^3$ with values in $L^2(\mathbb R^n;K)$ (Fubini). Bounded operators on $K$ act fibrewise, commute with weak $X$- and $y$-derivatives, and weak derivatives are unique. $K$ is separable, so these identifications are measurable. We use them without further comment.

**Masks.** $J_\sigma$ is the smooth two-hole spectator mask of width $\sigma$. It is multiplication by a smooth function of the spectator positions with values in $[0,1]$, so it is symmetric, commutes with the other masks and with the weights, and commutes with derivatives in $X$ and $y$. Moreover
$$
J_{\sigma'}J_\sigma=J_{\sigma'}\quad(\sigma'\ge2\sigma),\qquad |\nabla_{\rm spec}J_\sigma|^2\le C_\sigma J_{\sigma/2}^2, \tag{8.2}
$$
where $\nabla_{\rm spec}$ is the gradient in all spectator positions and $C_\sigma$ does not depend on $l$ ((J2) and (J3) of §7.1). A smooth mask is not idempotent: $J_\sigma^2\ne J_\sigma$.

**Weights.** Fix a smear $\mu$ of width $\rho$ (as in [TAIL]) and an observation offset $o>0$. $\mathfrak S$ is the count majorant and $\mathfrak M_o\ge1$ the field amplitude of §7.3 with observation radius $o+\rho$, and $\mathcal W(o)=\{1,\mathfrak S^{1/2},\mathfrak S,\mathfrak M_o\}$. Each weight is multiplication by a positive function of the spectators, bounded for fixed $l$. By Lemma 7.3(1) (applicable since $o+2\rho$ is below the chart radius of Proposition 7.2 for the offsets and smears used below), $|\nabla_{\rm spec}\mathfrak S|^2\le C\mathfrak S$ and $|\nabla_{\rm spec}\mathfrak M_o|^2\le C\mathfrak S$; since $\mathfrak S\ge1$,
$$
|\nabla_{\rm spec}w|^2\le C\,\mathfrak S^2\qquad(w\in\mathcal W(o)). \tag{8.3}
$$
*Offset contraction.* If $o'\le o$ then $\mathfrak M_{o'}\le\mathfrak M_o$, because the observation balls grow with the offset. So multiplication by $\mathfrak M_{o'}/\mathfrak M_o$ is a contraction on $K$ that commutes with masks and derivatives and maps $J_\sigma\mathfrak M_oG$ to $J_\sigma\mathfrak M_{o'}G$. It therefore maps a regularity statement for $J_\sigma\mathfrak M_o f$ to the same statement, with the same bound, for $J_\sigma\mathfrak M_{o'}f$; a representative radial in $X$ is mapped to one radial in $X$ (its profile is multiplied by the same contraction). The other three weights do not depend on $o$.
Lean: `weightRadiusContraction`, `fieldRadiusContraction` (ColdWideChart).

**The form.** For a hole width $\sigma_h$ and a shift $C_0$, $\mathcal Q$ is the form domain $\mathcal Q_{\sigma_h}$ of Proposition 7.2 with the form $q_{0,y}=A(0,y)+C_0$ (frozen tags), and $\iota:\mathcal Q\to K$ is the injective bounded evaluation (the inclusion). We use from Proposition 7.2:

- (*multipliers*, 7.2(7)) a real smooth bounded symmetric function $m$ of the spectators with bounded gradient maps $\mathcal Q$ to itself; we write $\Phi_m$ for the operator on $\mathcal Q$ with $\iota\Phi_m=m\,\iota$. In particular $A_\sigma:=\Phi_{J_\sigma}$;
- (*IMS*, 7.2(5)) $q_{0,y}[\Phi_m v]=\operatorname{Re}q_{0,y}[v,\Phi_m^2v]+\tfrac12\|\,|\nabla_{\rm spec}m|\,\iota v\|^2$ for real $m$;
- (*locality*, 7.2(7)) if $J_\sigma\iota z=\iota z$ then $q_{0,y}[A_\sigma u,z]=q_{0,y}[u,z]$;
- (*second-tag fields*, 7.2(6)) for $|y|\le a$ there are bounded operators $\mathfrak B(y)$ on $\mathcal Q$ with $\langle\mathfrak B(y)u,v\rangle_{\mathcal Q}=q_{0,y}[u,v]$, $D_0^{-1}\|u\|_{\mathcal Q}^2\le\langle\mathfrak B(y)u,u\rangle_{\mathcal Q}\le D_0\|u\|_{\mathcal Q}^2$ with $D_0\ge1$, and $\|\partial_y^\beta\mathfrak B(y)\|\le K_{|\beta|}$ for $|\beta|=1,2$. For $|\beta|\ge1$ the form of $\partial_y^\beta\mathfrak B(y)$ is multiplication by the corresponding derivative of the second-tag potential, a real function: $\langle\partial^\beta_y\mathfrak B(y)u,v\rangle_{\mathcal Q}=\langle\iota u,(\partial^\beta_y\mathcal W_{\rm reg})\iota v\rangle$. This gives the transfer identity $\langle\partial^\beta_y\mathfrak B(y)u,\Phi_mv\rangle_{\mathcal Q}=\langle\partial^\beta_y\mathfrak B(y)\Phi_mu,v\rangle_{\mathcal Q}$, which is all that is used; $\partial^\beta_y\mathfrak B(y)$ itself need not be a multiplication operator on $\mathcal Q$. Outside $|y|\le a$ put $\mathfrak B(y)=\mathfrak B(ay/|y|)$. This extension is bounded and Lipschitz in $y$ (the radial retraction onto the closed ball is $1$-Lipschitz), but not smooth across $|y|=a$; derivatives of $\mathfrak B$ are used below only on $|y|<a$, where all $y$-cutoffs and their small translates are supported.

**Tools.** The Hardy inequalities below are for functions with values in a Hilbert space $H$; scalar proofs apply verbatim. For two $H$-valued vectors (such as gradients) $a\cdot b=\sum_i\langle a_i,b_i\rangle$, the inner product being conjugate-linear in the first slot; a real vector field dotted with an $H$-valued vector is the ordinary contraction. Products of cutoffs with functions defined on the support of the cutoff are extended by zero.

**Lemma 8.1.** Let $n\ge3$.

(a) *(weighted Hardy)* Let $s$ satisfy $n-2s>0$ and $n-2-2s\ne0$, and let $g\in C_c^\infty(\mathbb R^n;H)$, with $g(0)=0$ if $n-2-2s<0$. Then
$$\int|g|^2|X|^{-2-2s}\le\Bigl(\frac{2}{|n-2-2s|}\Bigr)^2\int|\nabla g|^2|X|^{-2s}.$$
(b) *(iterated Hardy)* If $2i<n$ and $g\in H^i(\mathbb R^n;H)$, then $\|g/|X|^i\|\le C_{n,i}\|D^ig\|$.
(c) *(even endpoint)* If $n=2k+3$ and $U\in H^{k+3}(\mathbb R^n;H)$ is even, $U(-X)=U(X)$, then $\|\nabla U/|X|^{k+2}\|^2\le4C_{n,k+1}^2\|D^{k+3}U\|^2$.
(d) *(dyadic assembly)* Let $f$ be radial on $B_{2t_0}\setminus\{0\}$ with weak derivatives $\Lambda^jf\in L^2_{\rm loc}(B_{2t_0}\setminus\{0\};H)$, $\Lambda=X\cdot\nabla$, $j\le q$. Put $N_t[g]^2=t^{-n}\int_{t/2<|X|<2t}|g|^2$. If $N_t[\Lambda^jf]\le Mt^\gamma$ for $0<t\le t_0$ and $j\le q$, and $n-2q+2\gamma>0$, then $f\in H^q(B_{t_0};H)$ with $\|f\|_{H^q(B_{t_0})}\le C_{n,q,\gamma,t_0}M$.

*Proof.* (a) On $\mathbb R^n\setminus\{0\}$, $\operatorname{div}(X|X|^{-2-2s})=(n-2-2s)|X|^{-2-2s}$. Integrate $|g|^2$ against this over $|X|>\epsilon$. The boundary term is $O(\epsilon^{n-2-2s})$ if $n-2-2s>0$, and $O(\epsilon^{n-2s})$ if $g(0)=0$; in both cases it tends to $0$, and the left side is finite. So $|n-2-2s|\int|g|^2|X|^{-2-2s}=2\bigl|\int\operatorname{Re}\langle g,X\cdot\nabla g\rangle|X|^{-2-2s}\bigr|$, and Cauchy–Schwarz gives the claim. (b) Apply (a) successively with $s=i-1,\dots,0$ to derivatives of $g$; every step has $n-2-2s\ge n-2i>0$. Smooth compactly supported functions are dense in $H^i$, and Fatou's lemma passes the bound to the limit. (c) For smooth compactly supported even $U$, $\partial_jU$ is odd, so $\partial_jU(0)=0$. Apply (a) with $s=k+1$ (so $n-2-2s=-1$ and $n-2s=1$) to $g=\partial_jU$, then (b) with $i=k+1$ (allowed, since $2(k+1)<n$) to $\nabla\partial_jU$. For general even $U$, multiply by $\chi(X/\varrho)$ with $\chi$ radial, compactly supported and equal to $1$ near $0$, and mollify by a radial kernel; both operations preserve evenness, and the approximants converge to $U$ in $H^{k+3}$ as $\varrho\to\infty$ and the mollification radius tends to $0$. Fatou's lemma on the left gives the general case. (d) For radial $f$ each Cartesian derivative has the form $D^\alpha f=\sum_{j\le|\alpha|}|X|^{-|\alpha|}P_{\alpha,j}(X/|X|)\Lambda^jf$ with bounded $P_{\alpha,j}$. Hence on the shell $t/2<|X|<2t$, $\|D^\alpha f\|^2\le CM^2t^{n-2|\alpha|+2\gamma}$, and the sum over $t=2^{-k}t_0$ converges for $|\alpha|\le q$. These are weak derivatives across the origin. Indeed, for $|\alpha|\le q-1$, cutting out $B_\epsilon$ produces an error $\epsilon^{-1}\int_{\epsilon<|X|<2\epsilon}|D^\alpha f|\le C\epsilon^{n-1-|\alpha|+\gamma}$, and $n-1-|\alpha|+\gamma\ge n-q+\gamma>0$. $\square$

For $n=3$ and $s=0$, (a) is Lemma 7.8(1). Lemma 8.1(b)–(d) are the Hardy inequalities and the dyadic assembly used in Section 9 as well.

Lean: `hilbert_hardy_iterate`, `hilbert_hardy_gradient_top_even` (HilbertHardyWeak); `hardy_hilbert` (ColumnHardy) in $\mathbb R^3$; `radial_sobolev_jet`, `sobolev_jet_of_punctured` (DyadicAssembly).

In $\mathbb R^3$, (a) with $s=0$ is $\|f/|y|\|\le2\|\nabla_yf\|$. Write $e(y)=y/|y|$. Since $|\partial_ke_t|\le1/|y|$, for $f$ with two $y$-derivatives
$$
d_k[f]:=\sum_t\partial_k\bigl(e_t\,\partial_tf\bigr),\qquad \|d_k[f]\|\le\sum_t\bigl(2\|\nabla_y\partial_tf\|+\|\partial_k\partial_tf\|\bigr). \tag{8.4}
$$
Here $d_k[f]$ is the distributional derivative, and $d_k[f]=\sum_t\big((\partial_ke_t)\partial_tf+e_t\partial_k\partial_tf\big)$. For $f$ smooth with compact support this product rule holds across $y=0$: cutting out $B_\epsilon$ costs a flux through $|y|=\epsilon$ of size $O(\epsilon^2)$, since $e_t\partial_tf$ is bounded. Both sides of the product rule and of the estimate in (8.4) are continuous in the norm of two $y$-derivatives in $L^2$ (by Hardy's inequality for the term $(\partial_ke_t)\partial_tf$), and smooth compactly supported functions are dense there, so (8.4) holds in general. This is the only place the singular $y$-coefficient enters, and it needs no restriction on $p$.
Lean: `m1_drift_test` (TwoHoleTheoremMReceiverW1Drift).

**Lemma 8.2 (the $X$-drift).** Let $b(X)=X/|X|$ and $g\in H^{p+1}(\mathbb R^n;H)$. Suppose either $2p<n$, or $p=d+2$ and $g$ is even. Then $b\cdot\nabla g$ has weak derivatives of order $\le p$ on $\mathbb R^n$, and $\|D^\alpha(b\cdot\nabla g)\|\le C_{n,p}\|g\|_{H^{p+1}}$ for $|\alpha|\le p$.

*Proof.* On $\mathbb R^n\setminus\{0\}$, $D^\alpha(b\cdot\nabla g)=\sum_{\beta\le\alpha}\binom\alpha\beta D^\beta b\cdot D^{\alpha-\beta}\nabla g$ and $|D^\beta b|\le C|X|^{-|\beta|}$. For $2|\beta|<n$ the term is bounded by Lemma 8.1(b) applied to $D^{\alpha-\beta}\nabla g\in H^{|\beta|}$. The only other case is $|\beta|=p=d+2$, where the term is bounded by $C|\nabla g|/|X|^{d+2}$ and Lemma 8.1(c) applies. Every product is in $L^2$ and $n\ge3$, so the identity holds on $\mathbb R^n$: cutting out $B_\epsilon$ costs $\epsilon^{-1}\int_{B_{2\epsilon}}|\,\cdot\,|\le C\epsilon^{n/2-1}\|\cdot\|_{L^2(B_{2\epsilon})}\to0$. $\square$

Lean: `physicalDriftSource_subcritical`, `physicalDriftSource_critical` (LiftPhysicalDriftSource); `orderedDriftRows` (ColdOrderedDrift).

### 8.2 What the tail gives at $X$-order $d+1$

The conormal tail controls the angular components of $h$ on dyadic shells in $x$. Lifting one component to $\mathbb R^n$ turns these shell bounds into $X$-regularity of order $d+1$ by dyadic assembly. The same holds for the source $g_d$. With values in the form domain the tail gives less: the mode and its $y$-derivatives through order $2$ lie in $L^2$ with values in $\mathcal Q$, without $X$-derivatives (part (c) below).

**Lemma 8.3 (the first level from the tail).** There is $\delta_0>0$ such that for every $\delta\in(0,\delta_0]$ there are radii $0<r_1\le r_0$, $0<s_1\le s_0$, a smear bound $\rho_1>0$ and an offset $o_1>0$ with $o_1+2\rho_1\le\delta/64$, with the following property. For every smear $\mu$ of width $\rho\le\rho_1$ there are $L_0$ and $C$ such that for all $l\ge L_0$, all ground ensembles, all $d\le m_0$, all harmonic components, all $w\in\mathcal W(o_1)$ and all $\sigma\in\{\delta/2,\delta,2\delta\}$:

(a) $J_\sigma wU_d$ is bounded by $C$ in $H_X^{d+1}H_y^2$ on $B_{r_1}\times B_{s_1}$;

(b) $J_\sigma w\,g_d$, with $g_d$ formed at hole width $\delta/2$, is bounded by $C$ in $H_X^{d+1}H_y^2$ on $B_{r_1}\times B_{s_1}$;

(c) let $\mathcal Q$ be the form domain of the exterior form at hole width $\delta/2$, normed with any shift for which the shifted form dominates $\|\cdot\|^2$ (for instance the shift of Proposition 7.2). Then for $|\beta|\le2$, $D_y^\beta J_\sigma U_d=\iota V_\beta$ on $B_{r_1}\times B_{s_1}$ for some $V_\beta\in L^2(B_{r_1}\times B_{s_1};\mathcal Q)$ (depending on $\sigma$), and $V_{\beta+e_k}=\partial_{y_k}V_\beta$ weakly for $|\beta|\le1$.

*Proof.* Apply [TAIL] at mask scale $\delta/4$, with the given $m_0$ and $\varepsilon$, $j_0=m_0+1$ and $\nu_{\max}=1$; its masks then have widths $2\delta,\delta,\delta/2,\delta/4,\delta/8$. The weights needed are $w$ and $w\mathfrak M$ for $w\in\mathcal W(o_1)$, the largest being $\mathfrak M^2$ and $\mathfrak M\mathfrak S$, so they are weights of [TAIL]. For (c) apply [TAIL] also at mask scale $\delta$; its exterior form then has hole width $\delta/2$ and its masks include $J_{\delta/2}$. Take $\delta_0$ and $\rho_1$ as the minima and $o_1$ as the observation offset of the first application, and $L_0,C$ as the maxima. With $r_*,s_*$ the smaller of the chart radii of the two applications, put $r_1=s_1=\frac14\min(r_*,s_*,o_1)$. Then the shells of (T2) with $t\le2r_1$ lie in the chart, $B_{2s_1}\subset B_{s_*}$, so the cutoffs below fit, and Lemma 7.3(4) applies on $B_{2r_1}\times B_{2s_1}$ with $\sigma_1=\delta/2$ and observation radius $o_1+\rho$. Its hypotheses hold: $\sigma_1=\delta/2\le\sigma_0/16\le4\min(r_0,s_0)$, because $\delta\le\delta_0\le\sigma_0/8$ (§7.5, choice of scales, for the application at mask scale $\delta$); with $b_*$ the scale of §7.5 for the first application, $o_1=b_*/4$ and $\rho\le\rho_1\le b_*/12$, and $b_*$ is at most the chart radius of Proposition 7.2 at the largest width $2\delta$ of that application, so $b_*\le\delta/32$ and $(o_1+\rho)+\rho\le o_1+2\rho_1\le5b_*/12<\delta/64<\sigma_1/2$; and $|x|,|y|\le2r_1\le o_1/2$ on $B_{2r_1}\times B_{2s_1}$. This also proves $o_1+2\rho_1\le\delta/64$.

*Partial-wave lift.* For a function $v(x)$ on $\mathbb R^3$, let $[v]_d(r)=\int_{S^2}Y_{d,a}(\omega)v(r\omega)\,d\omega$ and $\mathcal Lv(X)=|X|^{-d}[v]_d(|X|)$, a radial function on $\mathbb R^n$. Because $|X|^{n-1}=r^{2d+2}$, the normalized shell norms satisfy $N^{(n)}_t[\mathcal Lv]\le Ct^{-d}N^{(3)}_t[P_dv]$, and $\|\mathcal Lv\|^2_{L^2(\mathbb R^n)}=|S^{n-1}|\int_0^\infty r^2\|[v]_d(r)\|^2dr\le|S^{n-1}|\,\|v\|^2_{L^2(\mathbb R^3)}$, with no residual weight. The dilation passes through the lift as $\Lambda_X\mathcal L=\mathcal L(\Lambda_x-d)$. The gauge factor $e^{\kappa|X|}$ is radial and smooth away from $X=0$ (for $\kappa>0$ it is not smooth at $0$); $\Lambda^je^{\kappa|X|}$ is a polynomial in $\kappa|X|$ times $e^{\kappa|X|}$, bounded on the chart, and only these dilation derivatives on punctured shells are used. $P_d=P_dE_d$, and $P_d$ commutes with $\Lambda_x$, with $y$-derivatives and with spectator multipliers.

(a) By (T2) at $k=d$, with mask $J_\sigma$ and weight $w$, for $j\le d+1$ and $|\beta|\le2$: $N^{(3)}_t[\Lambda^jD^\beta_yJ_\sigma wP_dh]\le Ct^{d-\varepsilon}$. Lifting gives $N^{(n)}_t[\Lambda^jD^\beta_yJ_\sigma wU_d]\le Ct^{-\varepsilon}$. Lemma 8.1(d) with $q=d+1$, $\gamma=-\varepsilon$ and $t_0=2r_1$ applies, since $n-2(d+1)-2\varepsilon=1-2\varepsilon>0$. It gives $D_y^\beta J_\sigma wU_d\in H^{d+1}(B_{2r_1})$ in $X$, with values in $L^2(B_{2s_1};K)$, for every $|\beta|\le2$. Multiplying by a radial cutoff in $X$ equal to $1$ on $B_{r_1}$ and supported in $B_{2r_1}$, and by a cutoff in $y$ equal to $1$ on $B_{s_1}$ and supported in $B_{2s_1}$, gives a radial function on $\mathbb R^n\times\mathbb R^3$ with the required bound that equals $J_\sigma wU_d$ on $B_{r_1}\times B_{s_1}$.

(b) Split $h=E_dh+\sum_{e<d}P_eh$. By Lemma 7.3(4), on the support of $J_\sigma$ and on the chart, $B$ is a multiplication operator with $|\Lambda_x^iB|\le Cr\,\mathfrak M$; its Taylor coefficients in $x$ at $x=0$ are bounded by $C\mathfrak M$; and $y$-derivatives of $B$ fall only on its pair part, which is smooth. On $E_dh$, (T2) with weight $w\mathfrak M$ gives $N_t[\Lambda^jD^\beta_yJ_\sigma w[BE_dh]_d]\le Ct\cdot t^{d-\varepsilon}$. On $P_eh$ with $e<d$, the Taylor polynomial of $B$ of degree $<d-e$ maps degree $e$ into degrees $<d$, so it does not contribute to $[\,\cdot\,]_d$. The remainder is $O(r^{d-e})\mathfrak M$ with all its $\Lambda$-derivatives, and (T2) at degree $e$ gives $t^{d-e}\cdot t^{e-\varepsilon}$. The $y$-derivatives are treated in the same way: by the Leibniz rule $D^\beta_y(BP_eh)$ is a sum of terms $(\partial^{\beta'}_yB)\,D^{\beta-\beta'}_yP_eh$, and Taylor's formula in $x$ is applied to each $\partial^{\beta'}_yB$; for $\beta'\ne0$ this is a smooth function of $(x,y)$ alone (the pair term), vanishing at $x=0$, whose Taylor remainder of order $d-e$ is $O(r^{d-e})$ with all its $\Lambda$-derivatives. In both cases $N^{(n)}_t[\Lambda^jD^\beta_yJ_\sigma wg_d]\le Ct^{-\varepsilon}$, and Lemma 8.1(d) applies as in (a). Under $J_\sigma$ with $\sigma\ge\delta$ the increment does not depend on the hole width used to define it.

(c) (T1) at $k=0$ and mask scale $\delta$, with $i=4,3,2$, gives $\int\!\!\int\|D^\beta_yJ_\sigma h\|_{\mathcal Q}^2\le C$ for $\sigma=\delta/2,\delta,2\delta$, since $r^{-2a_0}\ge c$ on the chart. The lift $\mathcal L$ preserves $L^2$ up to the factor $r^{-2d}\cdot r^{2d+2}=r^2$, the volume factor of $\mathbb R^3$. So $V_\beta:=e^{\kappa|X|}\mathcal L(D^\beta_yJ_\sigma h)$ lies in $L^2(\mathcal Q)$ with $\iota V_\beta=D^\beta_yJ_\sigma U_d$. The derivative relation follows from the corresponding relation of the values, because $\iota$ is injective and commutes with integrals against test functions. Exterior forms with different shifts have the same form domain and equivalent norms. $\square$

Lean: (a) `g1_retained_mode_rows_at` (G1RetainedModeRows), `incomingAt` (ColdIncomingMode); (b) `twoHole_lifted_sources_G1_retained_of_2B` (G1RetainedTail); (c) `firstLift_ordered_mode_form` (FirstLiftModeColumn), `sharpSeed` (ColdPhysicalSeed).

### 8.3 The energy space and the equations on a window

**Data at width $\delta$.** Fix $\delta>0$ and a window radius $L>0$. The following data are fixed for one $l$, one ground ensemble and one harmonic component; Lemma 8.3 and [TWOCOL] supply them for all three, with the constants independent of $l$.

- (D1) $\mathcal Q$ is the form domain of the exterior form at a hole width $\sigma_h\in(0,\delta/2]$ with shift $C_0$, and $\mathfrak B(y)$ are second-tag fields on $|y|\le a$ with constants $D_0,K_1,K_2$, where $a\ge L$.
- (D2) $u^\flat:=J_{\delta/2}U_d$ lies in $H_X^1H_y^2$ on $B_L^2$, $J_\delta g_d$ (hole width $\delta/2$) has weak $y$-derivatives of order at most $2$ in $L^2(B_L^2)$, and for $|\beta|\le2$ there are $V_\beta\in L^2(B_L^2;\mathcal Q)$ with $\iota V_\beta=D^\beta_yu^\flat$, and $V_{\beta+e_k}=\partial_{y_k}V_\beta$ for $|\beta|\le1$. We write $V^\flat=V_0$, $V_k=V_{e_k}$, $V_{jk}=V_{e_j+e_k}$. No bound on these objects enters any estimate below.
- (D3) the tested lifted equation, Proposition 7.6(b) at width $\sigma_h$ on the product chart domain $B_L^2$ (Lemma 8.4(a) below); this needs $L$ at most the chart radius of Proposition 7.2 at width $\sigma_h$, which holds when $a$ is that radius.

The first lift (Theorem 8.9) uses $\sigma_h=\delta/2$. The third application, in Section 9, uses the width $4\delta$ with the hole width $\delta/2$; this is why $\sigma_h$ is left free. Only the constants $C_0,D_0,K_1,K_2$ of the form enter the estimates.

By Lemma 8.3, (D2) holds on $B_{r_1}\times B_{s_1}$ for every $\delta\le\delta_0$, so on $B_L^2$ whenever $L\le\min(r_1,s_1)$.

**The energy space.** Extend $\mathfrak B$ to all $y$ by $\mathfrak B(y)=\mathfrak B(ay/|y|)$ for $|y|>a$. Let $\mathfrak E$ be the space of $v\in L^2(\mathbb R^n\times\mathbb R^3;\mathcal Q)$ with $\nabla_X\iota v,\nabla_y\iota v\in L^2$, with the inner product
$$
\langle v,t\rangle_{\mathfrak E}=\iint\langle\mathfrak B(y)v,t\rangle_{\mathcal Q}+\tfrac12\iint\bigl(\nabla_X\iota v\cdot\nabla_X\iota t+\nabla_y\iota v\cdot\nabla_y\iota t\bigr). \tag{8.5}
$$
It is the form of $-\tfrac12\Delta_X-\tfrac12\Delta_y+A(0,y)+C_0$. Its norm is equivalent to $\|v\|_{L^2(\mathcal Q)}+\|\nabla\iota v\|$, so $\mathfrak E$ is a Hilbert space, and $\|v\|_{L^2(\mathcal Q)}\le\sqrt{D_0}\|v\|_{\mathfrak E}$, $\|\nabla_X\iota v\|,\|\nabla_y\iota v\|\le\sqrt2\|v\|_{\mathfrak E}$. A $\mathcal Q$-valued $v$ on $B_L^2$ is *locally in $\mathfrak E$* if $\psi v\in\mathfrak E$ for every $\psi\in C_c^\infty(B_L^2)$; a *window test* is a $t\in\mathfrak E$ whose value vanishes outside a compact subset of $B_L^2$. For $v$ locally in $\mathfrak E$ and a window test $t$, $\langle v,t\rangle_{\mathfrak E}$ is defined by (8.5).

For a real spectator function $m$ as in the multiplier property, $\Phi_m$ acts fibrewise on $\mathfrak E$. Since $\nabla_X$ and $\nabla_y$ commute with $m$, the IMS identity of [TWOCOL] integrates to
$$
\|\Phi_mv\|_{\mathfrak E}^2=\operatorname{Re}\langle v,\Phi_m^2v\rangle_{\mathfrak E}+\tfrac12\bigl\|\,|\nabla_{\rm spec}m|\,\iota v\bigr\|^2. \tag{8.6}
$$
Two consequences of locality are used repeatedly. If $J_\delta m=m$ then $J_\delta\,\iota\Phi_mt=\iota\Phi_mt$, hence $A_\delta\Phi_mt=\Phi_mt$ by injectivity of $\iota$, and for every $v$ locally in $\mathfrak E$ and window test $t$,
$$
\langle A_\delta v,\Phi_mt\rangle_{\mathfrak E}=\langle v,\Phi_mt\rangle_{\mathfrak E},\qquad \iint\langle\mathfrak B(y)w,\Phi_mt\rangle_{\mathcal Q}=\iint\langle\mathfrak B(y)A_\delta w,\Phi_mt\rangle_{\mathcal Q}\quad(w\in L^2_{\rm loc}(\mathcal Q)). \tag{8.7}
$$
The gradient parts of the first identity agree because $J_\delta=1$ on the support of $m$ and $\nabla_{\rm spec}J_\delta=0$ there.

**The observation.** Fix a weight $\tau\in\mathcal W(o)$ and put
$$
O=J_{2\delta}\tau,\quad\Phi=\Phi_O,\quad T=J_{2\delta}\tau U_d,\quad Y=J_{2\delta}\tau g_d,\quad \mathfrak F=Y+c_{\rm sh}T-\kappa\,\tfrac{X}{|X|}\cdot\nabla_XT-\zeta\,e\cdot\nabla_yT,
$$
with $c_{\rm sh}=\tfrac12\kappa^2+\tfrac12\zeta^2+C_0$ and $e=y/|y|$. Since $J_{2\delta}J_\sigma=J_{2\delta}$ for $\sigma\le\delta$, $O=J_{2\delta}J_\delta\tau$, $J_\delta O=O$, $O\,\iota V^\flat=T$ and $O\,\iota V_\beta=D^\beta_yT$ on $B_L^2$.

**Equations of the form used.** A state $w\in\mathfrak E$ satisfies the *equation with source $G$ and flux $S$ on $\Omega$* ($\Omega\subset\mathbb R^n$ open) if $G\in L^2(K)$, $S=(S_0,S_1,S_2,S_3)$ with $S_0\in L^2(\mathcal Q)$ and $S_i\in L^2(K)$, and
$$
\langle w,\Phi^2t\rangle_{\mathfrak E}=\langle G,\iota\Phi t\rangle+\langle S,\Phi t\rangle_\star,\qquad \langle S,v\rangle_\star:=\iint\langle S_0,v\rangle_{\mathcal Q}+\sum_{i=1}^3\iint\langle S_i,\partial_{y_i}\iota v\rangle, \tag{8.8}
$$
for every $t\in\mathfrak E$ whose value vanishes outside $\Omega'\times\mathbb R^3$ for a compact $\Omega'\subset\Omega$. The flux is bounded by $|\langle S,v\rangle_\star|\le|||S|||\,\|v\|_{\mathfrak E}$, with $|||S|||^2=D_0\|S_0\|^2_{L^2(\mathcal Q)}+2\sum_i\|S_i\|^2$. Sources and fluxes given below by local formulas (products with cutoffs) are extended by zero outside the cutoff supports, and the derivatives of $\mathfrak B$ in them are evaluated only on $|y|<a$.

*Cutting.* Let $\chi\in C_c^\infty(\Omega)$ be real and depend on $X$ only. If $w$ satisfies (8.8) on $\Omega$, then $\chi w$ satisfies it for every $t\in\mathfrak E$, with flux $\chi S$ and source
$$
G_\chi=\chi G-\nabla\chi\cdot\nabla_X(O\iota w)-\tfrac12(\Delta\chi)\,O\iota w. \tag{8.9}
$$
Indeed, $\mathfrak B(y)$ and $\nabla_y$ commute with $\chi$, and in the $X$-gradient part $\tfrac12\int\nabla(\chi\iota w)\cdot\nabla(O^2\iota t)-\tfrac12\int\nabla\iota w\cdot\nabla(\chi O^2\iota t)$ equals $-\int\langle\nabla\chi\cdot\nabla\iota w+\tfrac12(\Delta\chi)\iota w,O^2\iota t\rangle$ after one integration by parts; $O$ is real and symmetric and commutes with $\nabla_X$. In the same way, if $v$ is locally in $\mathfrak E$ and $\langle v,\Phi^2t\rangle_{\mathfrak E}=\langle G,\iota\Phi t\rangle+\langle S,\Phi t\rangle_\star$ for all window tests, then for real $\eta\in C_c^\infty(B_L)$ on $\mathbb R^3$ and every $t$ whose value vanishes outside $\Omega'\times\mathbb R^3$ with $\Omega'\subset B_L$ compact (the left side is defined by (8.5), since its integrand vanishes outside a compact subset of $B_L^2$),
$$
\langle\eta v,\Phi^2t\rangle_{\mathfrak E}=\bigl\langle\eta G+\textstyle\sum_i(\partial_i\eta)S_i+\tfrac12(\Delta\eta)O\iota v,\ \iota\Phi t\bigr\rangle+\langle\eta S_0,\Phi t\rangle_{\mathcal Q}+\textstyle\sum_i\bigl\langle\eta S_i+(\partial_i\eta)O\iota v,\ \partial_{y_i}\iota\Phi t\bigr\rangle. \tag{8.10}
$$
Here the $y$-cut error is written as a flux, so that no $y$-derivative of the state enters the source.

**Lemma 8.4 (the root and letter equations).** Assume (D1)–(D3). Put $G^\flat=g_d+c_{\rm sh}u^\flat-\kappa\frac{X}{|X|}\cdot\nabla_Xu^\flat-\zeta e\cdot\nabla_yu^\flat$. Then $V^\flat$ and $V_k$ are locally in $\mathfrak E$, and for every window test $s$ and $k=1,2,3$:

(a) $\langle V^\flat,A_\delta s\rangle_{\mathfrak E}=\langle J_\delta G^\flat,\iota s\rangle$;

(b) $\langle V_k,A_\delta s\rangle_{\mathfrak E}=\langle\partial_k(J_\delta G^\flat),\iota s\rangle-\iint\langle(\partial_k\mathfrak B)V^\flat,A_\delta s\rangle_{\mathcal Q}$;

(c) for every window test $t$, $\langle V^\flat,\Phi^2t\rangle_{\mathfrak E}=\langle \mathfrak F,\iota\Phi t\rangle$ and $\langle V_k,\Phi^2t\rangle_{\mathfrak E}=\langle\partial_k\mathfrak F,\iota\Phi t\rangle-\langle(\partial_k\mathfrak B)\Phi V^\flat,\Phi t\rangle_{\mathcal Q}$.

All terms are in $L^2_{\rm loc}(B_L^2)$: $e\cdot\nabla_yu^\flat$ and its $y$-derivative $d_k[u^\flat]$ by (8.4), and $\frac{X}{|X|}\cdot\nabla_Xu^\flat$ because $u^\flat$ has one $X$-derivative.

*Proof.* (a) Proposition 7.6(b), at width $\sigma_h$ with the shift $C_0$ and the spectator vector $J_\delta\iota\Theta$ ($\Theta\in\mathcal Q$; it satisfies $J_{\sigma_h}J_\delta\iota\Theta=J_\delta\iota\Theta$ because $\sigma_h\le\delta/2$), gives the tested lifted equation for tests $\psi(X)\varphi(y)A_\delta\Theta$ with $\psi\in C_c^\infty(B_L\setminus\{0\})$, $\varphi\in C_c^\infty(B_L\setminus\{0\})$. Its form term $(A(0,y)+C_0)[J_\delta\iota\Theta,J_{\sigma_h}U_d]$ equals $q_{0,y}[A_\delta\Theta,V^\flat]$ by locality (Proposition 7.2(7), applied with $\sigma'=\sigma_h$ and with $\sigma'=\delta/2$; $J_{\delta/2}J_\delta=J_\delta$); the remaining terms of (8.1), moved to the right side, are $J_\delta G^\flat$ after the mask is moved onto the source. Since $A_\delta(\psi\varphi\Theta)=\psi\varphi A_\delta\Theta$, this is (a) for $s=\psi\varphi\Theta$, and by linearity for finite sums $s=\sum_n\psi_n\varphi_n\Theta_n$ of such tensors. Both sides of (a) are continuous in $s\in\mathfrak E$ among $s$ vanishing outside a fixed compact subset of $B_L^2$: the left side because $V^\flat$ is locally in $\mathfrak E$ and $A_\delta$ is bounded on $\mathfrak E$ (the multiplier bound of Proposition 7.2(7), applied fibrewise, and $\nabla\iota A_\delta s=J_\delta\nabla\iota s$), the right side because $J_\delta G^\flat\in L^2_{\rm loc}$ and $\|\iota s\|\le\sqrt{D_0}\|s\|_{\mathfrak E}$. These finite sums approximate in $\mathfrak E$ every window test $s$ that vanishes outside a compact set $\mathcal K\subset(B_L\setminus\{0\})\times(B_L\setminus\{0\})$. Indeed, mollify $s$ in $(X,y)$ with a product kernel $\alpha_\epsilon(X)\beta_\epsilon(y)$: for small $\epsilon$ the result vanishes outside a slightly larger compact subset of the same set and converges to $s$ in $L^2(\mathcal Q)$ and, after evaluation in $K$, in its gradients, hence in $\mathfrak E$. For fixed $\epsilon$ mollification is bounded from $L^2(\mathcal Q)$ to $\mathfrak E$; approximate $s$ in $L^2(\mathcal Q)$ by finite sums $\sum_nf_n(X)g_n(y)\Theta_n$, with $f_n,g_n$ indicator functions of small cubes near $\mathcal K$ and $\Theta_n\in\mathcal Q$, whose mollifications are finite sums of tensors $(\alpha_\epsilon*f_n)(\beta_\epsilon*g_n)\Theta_n$ of the required kind. It remains to remove the restriction to tests vanishing near the axes $X=0$ and $y=0$. By the Hardy inequality (Lemma 8.1(a) with $s=0$, in $\mathbb R^n$ and in $\mathbb R^3$), multiplying a window test by $1-\vartheta(X/\epsilon)$ or $1-\vartheta(y/\epsilon)$, with $\vartheta$ a cutoff equal to $1$ near $0$, changes it by $o(1)$ in $\mathfrak E$ as $\epsilon\to0$: the extra gradient term is bounded by $C\|\iota t/|X|\|_{L^2(|X|<2\epsilon)}$, which tends to $0$. (b) Apply (a) to $-\partial_ks$ for $s$ smooth in $y$ (such $s$ are dense, and both sides of (b) are continuous in $s$). In the gradient part integrate by parts in $y_k$; in the $\mathfrak B$ part use the product rule $\partial_k(\mathfrak BV^\flat)=\mathfrak BV_k+(\partial_k\mathfrak B)V^\flat$ in $L^2(\mathcal Q)$. (c) By (8.7) with $m=O^2$, $\Phi^2t=A_\delta\Phi^2t$. Apply (a) and (b) with $s=\Phi^2t$. Then $\langle J_\delta G^\flat,O^2\iota t\rangle=\langle OG^\flat,\iota\Phi t\rangle$, and $OG^\flat=\mathfrak F$ because $O\iota V^\flat=T$, $Og_d=Y$ and $O$ commutes with $X$- and $y$-derivatives. Finally the transfer identity of §8.1 (the form of $\partial_k\mathfrak B$ is a multiplication) gives $\langle(\partial_k\mathfrak B)V^\flat,\Phi^2t\rangle_{\mathcal Q}=\langle(\partial_k\mathfrak B)\Phi V^\flat,\Phi t\rangle_{\mathcal Q}$. $\square$

Lean: `m1_adjoint_energy_sharp` (TwoHoleTheoremMReceiverW1AdjointEnergy); `physicalRootTensorWith` (ColdPhysicalLaw); `physicalRootXTensorOfFixed` (ColdRootXTensor); `physicalMaskLocal` (ColdXPhysical); `m1_receiver_x_extend` (LiftSignedTensor).

The pair states need one more $y$-derivative than (D2) provides. The next lemma supplies it, under the mask $J_\delta$ and without a bound uniform in $l$; only its qualitative content is used.

**Lemma 8.5 (second $y$-derivatives are energy states).** Assume (D1)–(D3). For $j,k=1,2,3$, $A_\delta V_{jk}$ is locally in $\mathfrak E$, that is, $\nabla_y(J_\delta\partial_j\partial_ku^\flat)\in L^2_{\rm loc}(B_L^2)$. For every window test $t$,
$$
\langle A_\delta V_{jk},\Phi^2t\rangle_{\mathfrak E}=\bigl\langle\partial_j\partial_k\bigl(Y+c_{\rm sh}T-\kappa\tfrac{X}{|X|}\cdot\nabla_XT\bigr),\iota\Phi t\bigr\rangle+\langle S^{jk},\Phi t\rangle_\star, \tag{8.11}
$$
with $S^{jk}_0=-\bigl[(\partial_j\partial_k\mathfrak B)\Phi V^\flat+(\partial_k\mathfrak B)\Phi V_j+(\partial_j\mathfrak B)\Phi V_k\bigr]$ and $S^{jk}_i=\delta_{ij}\,\zeta\,d_k[T]$. For $j=k$ both first-order terms are present.

*Proof.* *Energy states.* Fix $\psi\in C_c^\infty(B_L^2)$ and put $u=\psi V_k\in\mathfrak E$. Cutting Lemma 8.4(b) by $\psi$ as in (8.9), with the full gradient in $(X,y)$ and the multiplier $J_\delta$ in place of $O^2$, gives for window tests $s$
$$
\langle u,A_\delta s\rangle_{\mathfrak E}=\langle H,\iota s\rangle+\iint\langle P,A_\delta s\rangle_{\mathcal Q},
$$
with $H=J_\delta\bigl[\psi\,\partial_kG^\flat-\nabla\psi\cdot\nabla\partial_ku^\flat-\tfrac12(\Delta\psi)\partial_ku^\flat\bigr]\in L^2$ and $P=-\psi(\partial_k\mathfrak B)V^\flat$. Since $V^\flat$ has the $y$-derivatives $V_j$ in $L^2(\mathcal Q)$ and $\|\partial^\beta\mathfrak B\|\le K_{|\beta|}$, the difference quotients $\Delta_hP$ in $y_j$ are bounded in $L^2(\mathcal Q)$ uniformly in $h$. For small $h$ the translation of a window test is a window test, and
$$
\langle\Delta_hu,A_\delta s\rangle_{\mathfrak E}=-\langle H,\Delta_{-h}\iota s\rangle+\iint\langle\Delta_hP,A_\delta s\rangle_{\mathcal Q}-\iint\langle(\Delta_{-h}\mathfrak B)u,(A_\delta s)(\cdot-he_j)\rangle_{\mathcal Q},
$$
where $\|\Delta_{-h}\mathfrak B\|\le K_1$ on the $y$-support of $u$, which together with its translates by $|h|$ small lies in $|y|<a$. Take $s=A_\delta\Delta_hu$ and $E_h=\|A_\delta\Delta_hu\|_{\mathfrak E}$. By (8.6) with $m=J_\delta$ and (8.2), $E_h^2\le\operatorname{Re}\langle\Delta_hu,A_\delta s\rangle_{\mathfrak E}+C_\delta\|\iota\Delta_hu\|^2$, and $\|\iota\Delta_hu\|\le\|\partial_j(\psi\partial_ku^\flat)\|$. Since $A_\delta$ is bounded on $\mathcal Q$, the right side is at most $C(1+E_h)$ with $C$ independent of $h$. So $\Delta_hA_\delta u$ is bounded in $\mathfrak E$. A weak limit point exists; in $L^2(\mathcal Q)$ it is the weak derivative $\partial_jA_\delta u$, so $\partial_j A_\delta u\in\mathfrak E$. Since $\partial_j(A_\delta\psi V_k)=A_\delta(\psi V_{jk})+A_\delta((\partial_j\psi)V_k)$ and the last term is in $\mathfrak E$, $A_\delta\psi V_{jk}\in\mathfrak E$.

*Equation.* Apply Lemma 8.4(c) for $V_k$ to $-\partial_jt$, with $t$ smooth in $y$ (dense; both sides of (8.11) are continuous in $t$). On the left, by $O^2=J_\delta O^2$, the gradient part equals $\tfrac12\iint\nabla\iota V_k\cdot\nabla(-\partial_jJ_\delta O^2\iota t)=\tfrac12\iint\nabla\partial_j(J_\delta\iota V_k)\cdot\nabla(O^2\iota t)$, and $\partial_j(J_\delta\iota V_k)=\iota A_\delta V_{jk}$ has a gradient in $L^2_{\rm loc}$ by the first part. The $\mathfrak B$ part is $\iint\langle\mathfrak BV_{jk}+(\partial_j\mathfrak B)V_k,\Phi^2t\rangle_{\mathcal Q}$, and $\mathfrak BV_{jk}$ may be replaced by $\mathfrak BA_\delta V_{jk}$ by (8.7). So the left side is $\langle A_\delta V_{jk},\Phi^2t\rangle_{\mathfrak E}+\langle(\partial_j\mathfrak B)\Phi V_k,\Phi t\rangle_{\mathcal Q}$. On the right, $\partial_k\mathfrak F=\partial_k(Y+c_{\rm sh}T-\kappa\frac{X}{|X|}\cdot\nabla_XT)-\zeta d_k[T]$. The first group has a further $y$-derivative in $L^2_{\rm loc}$ and is integrated by parts; the term $\zeta d_k[T]$ is kept as the flux component $S_j$, so the singular coefficient $e$ is differentiated once only. The flux term gives $\langle(\partial_k\mathfrak B)\Phi V^\flat,\partial_j\Phi t\rangle_{\mathcal Q}=-\langle(\partial_j\partial_k\mathfrak B)\Phi V^\flat+(\partial_k\mathfrak B)\Phi V_j,\Phi t\rangle_{\mathcal Q}$. $\square$

Lean: `physicalYRows` (ColdPhysicalYRows); `yEnergyRows` (ColdSeedEnergy); `physicalModeYRows` (ColdRootRows); `pairOfSigned` (ColdYPair); `PhysicalSecondTagFields.m1_empty_x_graph_on` (TwoHoleTheoremMReceiverW1StepPhysical).

### 8.4 The one-derivative estimate

The estimate is the difference-quotient argument for the equation (8.8), with the IMS identity (8.6) in place of coercivity. Its losses are paid by a multiplier $\Upsilon$ that dominates the spectator gradient of $O$.

**Lemma 8.6 (one-derivative estimate).** Let $O$ be a real bounded symmetric spectator function with bounded gradient, $\Phi=\Phi_O$, and $\Upsilon\ge0$ a symmetric spectator function with $\tfrac12|\nabla_{\rm spec}O|^2\le\Upsilon^2$. Let $q\ge0$, let $w\in\mathfrak E$ satisfy (8.8) on $\Omega$ with source $G$ and flux $S$, and let $\chi\in C_c^\infty(\Omega)$ be real and depend on $X$ only. Put $u=\chi w$ and define $G_\chi$ by (8.9). Suppose that $D^\alpha_XG_\chi\in L^2$ for $|\alpha|\le q$, and that $D^\alpha_X(\chi S)$ (componentwise, $\chi S_0$ in $L^2(\mathcal Q)$) and $D^\alpha_X(\Upsilon\iota u)$ are in $L^2$ for $|\alpha|\le q+1$. Put
$$
c_0=|||\chi S|||+\bigl(\|G_\chi\|\,\|O\iota u\|+\|\Upsilon\iota u\|^2\bigr)^{1/2},\qquad c_\alpha=\sqrt2\,\|D^{\alpha-e_i}G_\chi\|+|||D^\alpha(\chi S)|||+\|D^\alpha(\Upsilon\iota u)\|,
$$
for $1\le|\alpha|\le q+1$, where $i$ is any index with $\alpha_i\ge1$. Then for $|\alpha|\le q+1$ the $\mathcal Q$-valued function $\Phi u$ has the weak $X$-derivative $D^\alpha_X\Phi u\in\mathfrak E$, with $\|D^\alpha_X\Phi u\|_{\mathfrak E}\le c_\alpha$. Consequently
$$
\|D^\alpha_X\Phi u\|_{L^2(\mathcal Q)}\le\sqrt{D_0}\,c_\alpha,\qquad\|\nabla_XD^\alpha_X(O\iota u)\|\le\sqrt2\,c_\alpha,\qquad\|\nabla_yD^\alpha_X(O\iota u)\|\le\sqrt2\,c_\alpha .
$$
In particular $O\iota u$ has weak $X$-derivatives through order $q+2$ in $L^2$.

*Proof.* By the cutting identity, $u$ satisfies (8.8) for all $t\in\mathfrak E$ with source $G_\chi$ and flux $\chi S$. *Order $0$.* Take $t=u$. By (8.6), $\|\Phi u\|_{\mathfrak E}^2\le\operatorname{Re}\langle u,\Phi^2u\rangle_{\mathfrak E}+\|\Upsilon\iota u\|^2\le\|G_\chi\|\|O\iota u\|+|||\chi S|||\,\|\Phi u\|_{\mathfrak E}+\|\Upsilon\iota u\|^2$. From $E^2\le a+bE$ follows $E\le b+\sqrt a$. *Order $\alpha\ne0$.* Let $\Delta^\alpha_h=\prod_m\Delta_h^{(i_m)}$ be the product of forward difference quotients in $X$ with step $h$, one for each letter $i_1,\dots,i_{|\alpha|}$ of $\alpha$, the first being $i$. The inner product (8.5), $\Phi$ and $\Upsilon$ commute with translations in $X$, because $\mathfrak B$ depends on $y$ only. So $\Delta^\alpha_hu\in\mathfrak E$ satisfies (8.8) for all $t$, with source $\Delta^\alpha_hG_\chi$ and flux $\Delta^\alpha_h(\chi S)$. Take $t=\Delta^\alpha_hu$ and $E_h=\|\Phi\Delta^\alpha_hu\|_{\mathfrak E}$. Summation by parts in the first letter gives
$$
|\langle\Delta^\alpha_hG_\chi,O\iota\Delta^\alpha_hu\rangle|\le\|\Delta^{\alpha-e_i}_hG_\chi\|\,\|\Delta^{(i)}_{-h}O\iota\Delta^\alpha_hu\|\le\|D^{\alpha-e_i}G_\chi\|\cdot\sqrt2E_h,
$$
since $\|\Delta^{(i)}_{-h}f\|\le\|\partial_if\|$ and $\|\nabla_X\iota\Phi v\|\le\sqrt2\|\Phi v\|_{\mathfrak E}$. Also $\|\Delta^\alpha_hf\|\le\|D^\alpha f\|$ for $f$ with weak derivative $D^\alpha f\in L^2$. With (8.6), $E_h^2\le(\sqrt2\|D^{\alpha-e_i}G_\chi\|+|||D^\alpha(\chi S)|||)E_h+\|D^\alpha(\Upsilon\iota u)\|^2$, so $E_h\le c_\alpha$ for every $h$. The functions $\Phi\Delta^\alpha_hu=\Delta^\alpha_h\Phi u$ are bounded in $\mathfrak E$, hence in $L^2(\mathcal Q)$. Every weak limit point as $h\to0$ is, tested against $\varphi\in C_c^\infty$, equal to $(-1)^{|\alpha|}\iint\Phi u\,D^\alpha\varphi$, so it is the weak derivative $D^\alpha_X\Phi u$; it lies in $\mathfrak E$ with norm at most $c_\alpha$. Its value is $D^\alpha_X(O\iota u)$, because $\iota$ is bounded and commutes with integrals against test functions. The three displayed bounds are the norm comparisons after (8.5). $\square$

Lean: the formal counterpart is `m1_receiver_ordered_gain` (TwoHoleTheoremMReceiverW1Gain), which takes the weak gradients of the observed values as given data, whereas the proof above constructs them from the difference-quotient bounds; `signedEnergyRows` (LiftSignedRows); `orderedGateRows` (ColdLowerForm).

**Lemma 8.7 (weighted localization).** Fix a smear $\mu$ of width $\rho$, an offset $o$ and $\delta>0$. There are $r_{\rm loc}\ge0$ and $L_0$ such that for every $l\ge L_0$, every ground ensemble and every $\tau\in\mathcal W(o)$,
$$
\tfrac12\bigl|\nabla_{\rm spec}(J_{2\delta}\tau)\bigr|^2\le r_{\rm loc}\,\bigl(J_\delta(\tau+\mathfrak S)\bigr)^2 .
$$
So Lemma 8.6 applies to $O=J_{2\delta}\tau$ with $\Upsilon=\sqrt{r_{\rm loc}}\,J_\delta(\tau+\mathfrak S)$.

*Proof.* $|\nabla(J_{2\delta}\tau)|\le|\nabla J_{2\delta}|\tau+J_{2\delta}|\nabla\tau|$. By (8.2), $|\nabla J_{2\delta}|\le C_{2\delta}^{1/2}J_\delta$. By (8.3), $|\nabla\tau|\le C\mathfrak S$, and $J_{2\delta}\le J_\delta$ because $J_\delta=1$ on the support of $J_{2\delta}$. Take $r_{\rm loc}=(C_{2\delta}^{1/2}+C)^2$, and $L_0$ the size beyond which (8.2) and (8.3) hold. $\square$

Lean: `m1_gate_first_sq_le` (TwoHoleTheoremMReceiverW1Symbol); `PhysicalSecondTagFields.m1_weighted_gate` (TwoHoleTheoremMReceiverW1Gate); `physicalWeightGate` (ColdSignedCountGate).

The loss multiplier contains $\mathfrak S$ whatever $\tau$ is. This is why the gain lemma below needs the incoming mode under the weight $\mathfrak S$ as well as under $\tau$, with one bound.

### 8.5 The gain lemma

**Theorem 8.8 (gain lemma) [GAIN].** Let $d\le m_0$, $n=2d+3$, and let $p\ge0$ be an integer with either $2p<n$ (subcritical case) or $p=d+2$ (endpoint case). Let $\delta>0$, $L>0$ and constants $C_0$, $D_0\ge1$, $K_1,K_2,C_G,D',r_{\rm loc}\ge0$ be given. There is $\pi$, depending only on $p,d,Z,\zeta,L,C_0,D_0,K_1,K_2,C_G,D',r_{\rm loc}$, with the following property. Let data (D1)–(D3) at width $\delta$ be given, with some hole width $\sigma_h\in(0,\delta/2]$ and these constants, for some $l$, ground ensemble and harmonic component, and let $\tau\in\mathcal W(o)$ for some offset $o$. Suppose that

- (i) $J_{2\delta}\tau g_d$ ($g_d$ at hole width $\delta/2$) is bounded by $C_G$ in $H_X^pH_y^2$ on $B_L^2$;
- (ii) $J_\delta wU_d$ is bounded by $D'$ in $H_X^{p+1}H_y^2$ on $B_L^2$, for $w=\tau$ and for $w=\mathfrak S$;
- (iii) $\tfrac12|\nabla_{\rm spec}(J_{2\delta}\tau)|^2\le r_{\rm loc}\,(J_\delta(\tau+\mathfrak S))^2$.

Then $J_{2\delta}\tau U_d$ coincides almost everywhere on $B_{L/8}^2$ with a function $V$, radial in $X$, and there is $V_{\mathcal Q}\in H_X^{p+1}H_y^2(\mathcal Q)$ with $\iota V_{\mathcal Q}=V$, such that
$$
\|V\|_{p+2,2}+\|V\|_{p+1,3}+\|V_{\mathcal Q}\|_{H_X^{p+1}H_y^2(\mathcal Q)}\le\pi .
$$

The constant $\pi$ does not depend on $l$, the ensemble, the component, $\tau$, $o$ or $\delta$ except through the listed constants; in particular no bound for the objects in (D2) enters it. Hypothesis (iii) holds by Lemma 8.7. In the endpoint case nothing beyond (i)–(iii) is assumed: the incoming function in (ii) is radial, hence even in $X$, and that is what Lemma 8.2 needs.

*Proof.* In this proof $C$ denotes constants depending only on the parameters listed for $\pi$.

*Global representatives and cutoffs.* By (ii) there are radial $W_\tau,W_{\mathfrak S}\in H_X^{p+1}H_y^2$ of norm at most $D'$ equal to $J_\delta\tau U_d$ and $J_\delta\mathfrak SU_d$ on $B_L^2$; by (i) there is $\tilde Y\in H_X^pH_y^2$ of norm at most $C_G$ equal to $Y$ on $B_L^2$. On $B_L^2$, $T=J_{2\delta}W_\tau$, and $J_{2\delta}W_\tau$ is radial with $\|J_{2\delta}W_\tau\|_{p+1,2}\le D'$. Below, $T$ and $Y$ denote these global functions. Fix radial cutoffs $\omega,\theta,\xi,\chi\in C_c^\infty(B_L)$ on $\mathbb R^n$ and $\eta\in C_c^\infty(B_L)$ on $\mathbb R^3$, with values in $[0,1]$, each of $\omega,\theta,\xi$ equal to $1$ on a neighbourhood of the support of the next, and $\chi=\eta=1$ on $B_{L/4}$; they are rescalings of one fixed choice, so their derivatives are bounded in terms of $L$. Let $\Omega_\omega,\Omega_\theta,\Omega_\xi$ be the interiors of the sets where $\omega,\theta,\xi$ equal $1$. Let $O=J_{2\delta}\tau$, $\Phi=\Phi_O$ and $\Upsilon=\sqrt{r_{\rm loc}}\,J_\delta(\tau+\mathfrak S)$, as in Lemma 8.7.

*Source bounds.* For $|\alpha|\le p$ and $|v|\le2$,
$$
\bigl\|D^\alpha_XD^v_y\bigl(\tfrac{X}{|X|}\cdot\nabla_XT\bigr)\bigr\|\le CD',
$$
by Lemma 8.2 with $H=L^2(\mathbb R^3;K)$ applied to $D^v_yT\in H^{p+1}(\mathbb R^n;H)$; in the endpoint case $D^v_yT$ is even in $X$ because $T$ is radial. By (8.4) applied to $D^\alpha_XT$, $\|D^\alpha_Xd_k[T]\|\le CD'$ for $|\alpha|\le p+1$, and $\|D^\alpha_X(e\cdot\nabla_yT)\|\le\|D^\alpha_X\nabla_yT\|$. Hence $\mathfrak F$, $\partial_k\mathfrak F$ and the source in (8.11) have $X$-derivatives through order $p$ bounded by $C(C_G+D')$. The singular $y$-coefficient needs no condition on $p$.

*Stage 1: the root.* $w_\emptyset:=\omega\eta V^\flat\in\mathfrak E$ by (D2). By Lemma 8.4(c) and (8.10), $w_\emptyset$ satisfies (8.8) on $\Omega_\omega$ with source $\eta \mathfrak F+\tfrac12(\Delta\eta)T$ and flux $S_0=0$, $S_i=(\partial_i\eta)T$. Apply Lemma 8.6 with the cutoff $\theta$ and $q=p$. Here $O\iota w_\emptyset=\omega\eta T$, so
$$
G_\theta=\theta\eta \mathfrak F+\tfrac12\theta(\Delta\eta)T-\eta\nabla\theta\cdot\nabla_XT-\tfrac12\eta(\Delta\theta)T
$$
has $X$-derivatives through order $p$ bounded by $C(C_G+D')$; $\theta S$ has $X$-derivatives through order $p+1$ bounded by $CD'$; and $\Upsilon\iota(\theta w_\emptyset)=\sqrt{r_{\rm loc}}\,\theta\eta(W_\tau+W_{\mathfrak S})$, because $J_\delta J_{\delta/2}=J_\delta$, has $X$-derivatives through order $p+1$ bounded by $C\sqrt rD'$. So $\|D^\alpha_X\Phi(\theta w_\emptyset)\|_{\mathfrak E}\le C$ for $|\alpha|\le p+1$.

*Stage 2: the letters.* $w_k:=\theta\eta V_k\in\mathfrak E$ by (D2). By Lemma 8.4(c) and (8.10), $w_k$ satisfies (8.8) on $\Omega_\theta$ with source $\eta\,\partial_k\mathfrak F+\tfrac12(\Delta\eta)\partial_kT$, flux components $S_i=(\partial_i\eta)\partial_kT$, and form component $S_0=-\eta(\partial_k\mathfrak B)\Phi V^\flat=-(\partial_k\mathfrak B)\Phi(\theta w_\emptyset)$ on $\Omega_\theta\times\mathbb R^3$. Apply Lemma 8.6 with the cutoff $\xi$ and $q=p$. The source and $S_i$ are bounded as in Stage 1, with $\partial_kT$ in place of $T$. Since $\partial_k\mathfrak B$ depends on $y$ only and has norm at most $K_1$, $\|D^\alpha_X(\xi S_0)\|_{L^2(\mathcal Q)}\le CK_1\sum_{\alpha'\le\alpha}\|D^{\alpha'}_X\Phi(\theta w_\emptyset)\|_{L^2(\mathcal Q)}\le C$ for $|\alpha|\le p+1$, by Stage 1 and $\|\cdot\|_{L^2(\mathcal Q)}\le\sqrt{D_0}\|\cdot\|_{\mathfrak E}$. The loss is $\sqrt{r_{\rm loc}}\,\xi\eta\,\partial_k(W_\tau+W_{\mathfrak S})$. So $\|D^\alpha_X\Phi(\xi w_k)\|_{\mathfrak E}\le C$ for $|\alpha|\le p+1$.

*Stage 3: the pairs.* $w_{jk}:=\xi\eta A_\delta V_{jk}\in\mathfrak E$ by Lemma 8.5. By (8.11) and (8.10), using $O\iota A_\delta V_{jk}=\partial_j\partial_kT$, $w_{jk}$ satisfies (8.8) on $\Omega_\xi$ with
$$
G=\eta\,\partial_j\partial_k\bigl(Y+c_{\rm sh}T-\kappa\tfrac{X}{|X|}\cdot\nabla_XT\bigr)+\zeta(\partial_j\eta)\,d_k[T]+\tfrac12(\Delta\eta)\,\partial_j\partial_kT,
$$
$$
S_0=-\bigl[(\partial_j\partial_k\mathfrak B)\Phi(\theta w_\emptyset)+(\partial_k\mathfrak B)\Phi(\xi w_j)+(\partial_j\mathfrak B)\Phi(\xi w_k)\bigr],\qquad S_i=\delta_{ij}\,\zeta\eta\,d_k[T]+(\partial_i\eta)\,\partial_j\partial_kT,
$$
where on $\Omega_\xi\times\mathbb R^3$ we used $\eta\Phi V^\flat=\Phi(\theta w_\emptyset)$ and $\eta\Phi V_j=\Phi(\xi w_j)$. Apply Lemma 8.6 with the cutoff $\chi$ and $q=p$. The source is bounded through order $p$ by the source bounds; $\chi S_0$ through order $p+1$ by $K_1,K_2$ and Stages 1 and 2; $\chi S_i$ through order $p+1$ by $\|D^\alpha_Xd_k[T]\|\le CD'$; and the loss is $\sqrt{r_{\rm loc}}\,\chi\eta J_\delta\partial_j\partial_k(W_\tau+W_{\mathfrak S})$, where $J_\delta$ is a contraction commuting with derivatives. So $\|D^\alpha_X\Phi(\chi w_{jk})\|_{\mathfrak E}\le C$ for $|\alpha|\le p+1$. Since $OJ_\delta=O$, $\Phi A_\delta=\Phi$, so $\Phi(\chi w_{jk})=\chi\eta\,\Phi V_{jk}$.

*The chart.* Let $\psi$ (radial, on $\mathbb R^n$) and $\varphi$ (on $\mathbb R^3$) be cutoffs equal to $1$ on $B_{L/8}$ and supported in $B_{L/4}$, and put
$$
V=\psi\varphi\,T,\qquad V_{\mathcal Q}=\psi\varphi\,\Phi V^\flat .
$$
On $B_{L/4}^2$ all of $\theta,\xi,\chi,\eta$ equal $1$, so there $T=O\iota(\theta w_\emptyset)$, $\partial_kT=O\iota(\xi w_k)$, $\partial_j\partial_kT=O\iota(\chi w_{jk})$, and, as $\mathcal Q$-valued functions, $\Phi V^\flat=\Phi(\theta w_\emptyset)$, $\partial_k\Phi V^\flat=\Phi V_k=\Phi(\xi w_k)$, $\partial_j\partial_k\Phi V^\flat=\Phi V_{jk}=\Phi(\chi w_{jk})$; the $\mathcal Q$-valued $y$-derivatives commute with $\Phi$ because $\Phi$ is bounded on $\mathcal Q$ and $V_{\beta+e_k}=\partial_kV_\beta$. By the Leibniz rule, $D^\alpha_XD^v_yV$ with $|\alpha|\le p+2$, $|v|\le2$, or $|\alpha|\le p+1$, $|v|=3$, is a sum of derivatives of $\psi\varphi$ times $D^{\alpha'}_XD^{v'}_yT$ on $B_{L/4}^2$ with $\alpha'\le\alpha$, $v'\le v$. There are three cases. If $|v'|\le2$ and $\alpha'\ne0$, the term is an $X$-gradient of an $X$-derivative of order at most $p+1$ of one of the three observed values $O\iota(\theta w_\emptyset)$, $O\iota(\xi w_k)$, $O\iota(\chi w_{jk})$, bounded by Lemma 8.6. If $|v'|=3$ (then $|\alpha'|\le p+1$, and $\alpha'$ may be $0$ or not), it is a $y$-gradient of an $X$-derivative of order at most $p+1$ of $O\iota(\chi w_{jk})$, again bounded by Lemma 8.6. If $\alpha'=0$ and $|v'|\le2$, use (ii). The same argument with the bound $\sqrt{D_0}\,c_\alpha$ of Lemma 8.6 bounds $V_{\mathcal Q}$ in $H_X^{p+1}H_y^2(\mathcal Q)$. $V$ is radial in $X$ because $U_d$ and $\psi$ are, and $\iota V_{\mathcal Q}=\psi\varphi\,O\iota V^\flat=V$. On $B_{L/8}^2$, $V=T=J_{2\delta}\tau U_d$. $\square$

Lean: `physicalWeightOrderedSeed` (ColdOrderedSeed); `physicalOrderedRoot`, `physicalOrderedLetters` (ColdOrderedLetters); `physicalPairRows` (ColdPairPhysical); `orderedPairRows` (ColdOrderedPair); `orderedChart` (ColdOrderedChart); `retainedChart` (ColdFieldChart). These are formal counterparts of the applications of Theorem 8.8 in Theorem 8.9, not of its abstract form with arbitrary admissible weight, width and constants. The endpoint application of Section 9, with the outputs in $\mathcal Q$ and $H_y^3$, is `m2_receiver_physical_mode` (TwoHoleTheoremMReceiverJ0PhysicalMode); it is stated for unit weight with output mask $J_{8\delta}$ and chart radius $L/16$, and the written proof above covers the general case.

The proof uses the lifted equation only at first order, for the unweighted state $V^\flat$ and its $y$-derivatives; the pair equation (8.11) carries the second $y$-derivative in flux form. The incoming bound (ii) gives derivatives of $T$ only through $X$-order $p+1$; it enters through the sources and the losses. The earlier stages control the form-valued fluxes of the later ones, and Lemma 8.6 supplies the new $X$-derivative of order $p+2$ of the observed values $O\iota(\cdot)$.

### 8.6 The first lift

**Theorem 8.9 (first lift) [LIFT].** Fix the centre data, the chart radii $r_0,s_0$ of [TAIL], a degree bound $m_0$ and $\varepsilon\in(0,\tfrac12)$. There is $\delta_0>0$ such that for every $\delta\in(0,\delta_0]$ there are a radius $R>0$ with $R\le\min(r_0,s_0)$, a smear bound $\rho_0>0$ and an offset $o>0$ with
$$
o+2\rho_0\le\delta/64, \tag{8.12}
$$
and with the following property. For every smear $\mu$ of width $\rho\le\rho_0$ there are $L_0$ and $C$ such that for all $l\ge L_0$, all ground ensembles, all $d\le m_0$, all harmonic components $Y_{d,a}$ and all $w\in\mathcal W(o)$,
$$
J_{2\delta}wU_d\ \text{ is bounded by }C\text{ in }H_X^{d+3}H_y^2\text{ on }B_R\times B_R .
$$
By offset contraction the same holds for every offset $o'\le o$ in place of $o$, with the same $R$, $\rho_0$, $L_0$ and $C$.

The proof is two applications of Theorem 8.8: at $p=d$, where the incoming order $d+1$ is what the tail gives (Lemma 8.3), and at $p=d+1$. Both are subcritical, $2p\le 2d+2<n$. Section 9 makes the third application, at $p=d+2$, in the endpoint case.

*Proof.* Let $\delta_0$ be the $\delta_0$ of Lemma 8.3. For a width $\sigma\le\delta_0$, Lemma 8.3 gives radii $r_1(\sigma),s_1(\sigma)$, a smear bound $\rho_1(\sigma)$ and an offset $o_1(\sigma)$, and Proposition 7.2 gives, at hole width $\sigma/2$, a shift $C_0(\sigma)$, a field radius $a(\sigma)$ and constants $D_0(\sigma),K_1(\sigma),K_2(\sigma)$, valid for $l$ beyond a threshold depending on $\sigma$ only. None of these depends on $d$.

*Step 1: the first application ($p=d$).* Let $\sigma\le\delta_0$. Put $L_1(\sigma)=\min(r_1(\sigma),s_1(\sigma),a(\sigma))$ and $R_1(\sigma)=L_1(\sigma)/8$. We claim: for every smear of width $\rho\le\rho_1(\sigma)$ there are $L_0,C_1$ such that $J_{2\sigma}wU_d$ is bounded by $C_1$ in $H_X^{d+2}H_y^2$ on $B_{R_1(\sigma)}^2$, for all $l\ge L_0$, ensembles, $d\le m_0$, components and $w\in\mathcal W(o_1(\sigma))$. Given the smear, take $L_0,C$ from Lemma 8.3 at width $\sigma$, and $r_{\rm loc}$ and a threshold from Lemma 8.7 at offset $o_1(\sigma)$ and width $\sigma$. Apply Theorem 8.8 at width $\sigma$, hole width $\sigma_h=\sigma/2$, with window radius $L_1(\sigma)$, $p=d$ and $\tau=w$. (D1) is Proposition 7.2 at width $\sigma/2$ and (D3) is Proposition 7.6(b). (D2) is Lemma 8.3(a) at mask width $\sigma/2$, Lemma 8.3(b) at mask width $\sigma$ with weight $1$, and Lemma 8.3(c) at mask width $\sigma/2$. Hypothesis (i), with $C_G=C$, is Lemma 8.3(b) at mask width $2\sigma$ and weight $\tau$, restricted to $X$-order $d$. Hypothesis (ii), with $D'=C$, is Lemma 8.3(a) at mask width $\sigma$ for the weights $\tau$ and $\mathfrak S$. Hypothesis (iii) is Lemma 8.7. Take $C_1$ the largest of the constants $\pi$ for $d\le m_0$, and $L_0$ the largest threshold.

*Step 2: the second application ($p=d+1$).* Let $\delta\le\delta_0$. Step 1 at width $\sigma=\delta/2$ concerns $J_{2\sigma}=J_\delta$: it gives $J_\delta wU_d$ bounded in $H_X^{d+2}H_y^2$ on $B_{R_1(\delta/2)}^2$ for $w\in\mathcal W(o_1(\delta/2))$. Put
$$
o=\min\bigl(o_1(\delta),o_1(\delta/2)\bigr),\quad L=\min\bigl(r_1(\delta),s_1(\delta),a(\delta),R_1(\delta/2)\bigr),\quad R=L/8,\quad\rho_0=\min\bigl(\rho_1(\delta),\rho_1(\delta/2)\bigr).
$$
These are fixed before the smear, and (8.12) holds because $o\le o_1(\delta)$, $\rho_0\le\rho_1(\delta)$ and $o_1(\delta)+2\rho_1(\delta)\le\delta/64$ (Lemma 8.3). Given a smear of width $\rho\le\rho_0$, take $C_1,L_0$ from Step 1 at width $\delta/2$; $C,L_0$ from Lemma 8.3 at width $\delta$; and $r_{\rm loc}$ and a threshold from Lemma 8.7 at offset $o$ and width $\delta$. Apply Theorem 8.8 at width $\delta$ with window radius $L$, $p=d+1$ and $\tau\in\mathcal W(o)$. (D1)–(D3) are as in Step 1, at width $\delta$. Hypothesis (i), with $C_G=C$, is Lemma 8.3(b) at mask width $2\delta$ and weight $\tau$, at its full order $d+1$, transferred from the offset $o_1(\delta)$ to $o$ by offset contraction. Hypothesis (ii), with $D'=C_1$, is Step 1 at width $\delta/2$ for the weights $\tau$ and $\mathfrak S$, restricted from $B_{R_1(\delta/2)}^2$ to $B_L^2$ and transferred from the offset $o_1(\delta/2)$ to $o$ by offset contraction. Hypothesis (iii) is Lemma 8.7. Theorem 8.8 gives $J_{2\delta}\tau U_d$ bounded by $\pi$ in $H_X^{d+3}H_y^2$ on $B_R^2$. Take $C$ the largest $\pi$ over $d\le m_0$ and $L_0$ the largest threshold. $\square$

*Order of the choices.* $\delta_0$ depends only on the centre data, $m_0$ and $\varepsilon$. Given $\delta$: the radii, field constants, smear bounds and offsets at widths $\delta$ and $\delta/2$; then the window $L$, the chart radius $R$, $\rho_0$ and $o$, all before the smear. Given the smear: the bounds $C_G$, $D'$ and the constant $r_{\rm loc}$; then $\pi$, $C$ and $L_0$, as maxima over $d\le m_0$. Then $l$, the ensemble, the component and the weight. Each application doubles the outer mask width once: the second reads the incoming mode under $J_\delta$ and delivers it under $J_{2\delta}$, and its fine state is the mode under $J_{\delta/2}$.

Lean: `twoHole_firstLiftLevel_statement` (TwoHoleFirstLiftStatements), proved by `firstLiftFromTail` and `firstLiftOfDegrees` (ColdDegreeCharts); `cellData`, `uniformWeightGain`, `uniformDegreeLift` (ColdCountEndpoint); `wideWeightChart` (ColdWideChart).

## 9. The receiver estimates

The first lift (Section 8) places the masked weighted lifted modes $J_{2\delta}wU_d$ in $H_X^{d+3}H_y^2(K)$. Section 10 needs one more $X$ derivative of the unweighted mode, the equation satisfied by the second trace $V_d$ on the axis $X=0$, and a sphere bound for the high angular tail. This section proves them. The extra derivative comes from a third application of the gain lemma [GAIN], at $p=d+2$. Two things differ from the first two applications. First, the source $g_d$ must lie in $H_X^{d+2}$; this needs the first lift at the lower degrees $e<d$ (§9.3). Second, the drift coefficient $X/|X|$ is differentiated $d+2$ times, one more than the iterated Hardy inequality allows in dimension $2d+3$; the evenness of the lifted mode pays for this term (§9.2, (HE)). The equation for $V_d$ (§9.5) is the lifted equation evaluated at $X=0$, which the extra regularity of (R1) makes legitimate. The sphere bound is the one of [TAIL].

### 9.1 Results of this section

**Setting.** We use the notation of Section 7: the centre $c$ with charge $Z\ge 0$, the nucleus $R\ne c$ with charge $\zeta>0$, the local variables $x,y$ with $r=|x|$, $s=|y|$, the two-tag column $F(x,y)\in K$, its $y$-gauged form $h=e^{\zeta s}F$, the increment $B=A(x,y)-A(0,y)$, and the gauged second-tag operator $\mathcal Y_y=-\tfrac12\Delta_y+\zeta\partial_s-\tfrac12\zeta^2$. For a degree $d$ and a real unit harmonic $Y_{d,a}$ put $n=n_d=2d+3$ and $\kappa=\kappa_d=Z/(d+1)$. The lifted mode and its source are the functions on $\mathbb R^{n}\times\mathbb R^3$, radial in $X$,
$$
U_d(X,y)=e^{\kappa|X|+\zeta|y|}\,|X|^{-d}[F]_{d,a}(|X|,y),\qquad
g_d(X,y)=-e^{\kappa|X|}\,|X|^{-d}[Bh]_{d,a}(|X|,y),
$$
where $[f]_{d,a}(r)=\int_{S^2}Y_{d,a}(\omega)f(r\omega)\,d\omega$. They are related by the lifted equation
$$
\Big[-\tfrac12\Delta_X+\kappa\,\tfrac{X}{|X|}\cdot\nabla_X+\mathcal Y_y+A(0,y)-\tfrac12\kappa^2\Big]U_d=g_d, \tag{9.1}
$$
in the tested sense of Proposition 7.6(b); the constant $\kappa$ is chosen so that the $X$ gauge removes the pole, $\kappa(n-1)/2=Z$.

Masks. $J_\sigma$ is the smooth two-hole spectator mask of width $\sigma$. We use $\|J_\sigma\|\le 1$, $J_{\sigma'}J_\sigma=J_{\sigma'}$ for $\sigma'\ge 2\sigma$, and that masks commute with each other, with spectator multipliers and with derivatives in $X$ and $y$. For a width $\delta$ fixed below, $J_0:=J_{8\delta}$. The exterior form at width $\delta/2$ with a shift $C_*\ge0$ has form domain $\mathcal Q$ and injective evaluation $\iota:\mathcal Q\to K$; for $\Theta\in\mathcal Q$ we write $\langle\Theta,v\rangle$ for $\langle\iota\Theta,v\rangle_K$, and $\mathfrak a_y[\Theta,\xi]=A(0,y)[\Theta,\xi]$ for the unshifted form of $A(0,y)$ on $\mathcal Q\times\mathcal Q$, as in Proposition 7.6(a) (it does not contain the shift $C_*$); by Proposition 7.2(1) and (3), $|\mathfrak a_y[\Theta,\xi]|\le C\|\Theta\|_{\mathcal Q}\|\xi\|_{\mathcal Q}$ for $|y|$ below the chart radius. Inner products are antilinear in the first entry. $\Theta$ is an *interior test* if $J_0\iota\Theta=\iota\Theta$.

Mixed spaces. $H_X^aH_y^b(\mathcal H)$, and "$f$ is bounded by $C$ in $H_X^aH_y^b$ on $B_r\times B_s$", are as in Section 8.1, with values in a Hilbert space $\mathcal H$ ($K$ or $\mathcal Q$) and $X\in\mathbb R^N$ for the dimension $N$ at hand.

**Theorem 9.1 (receiver estimates) [RECV].** Fix the motif, the centres $c$, $R$ and their chart radii, a degree bound $m_0$ and $0<\varepsilon<\tfrac12$. There is $\delta_0>0$ such that for every $\delta\in(0,\delta_0]$ there are radii $r_c,s_c>0$, a shift $C_*\ge0$, a size $L_0$ and a constant $C$ with the following property. For every $l\ge L_0$ and every ground ensemble, with $\mathcal Q$ the realization of the exterior form at width $\delta/2$ and shift $C_*$, and for every $d\le m_0$ and every harmonic $Y_{d,a}$:

- **(R1)** $J_0U_d$ coincides on $B_{r_c}\times B_{s_c}$ with a function $U^\sharp$, radial in $X$, and there is a $\mathcal Q$-valued $V^\sharp$ with $\iota V^\sharp=U^\sharp$, such that
$$
\|U^\sharp\|_{H_X^{d+4}H_y^2(K)}+\|U^\sharp\|_{H_X^{d+3}H_y^3(K)}+\|V^\sharp\|_{H_X^{d+3}H_y^2(\mathcal Q)}\le C .
$$
- **(R2)** The second trace $V_d$ (Definition 9.6) satisfies $J_0V_d(y)\in\iota\mathcal Q$ for $|y|<s_c$, and for every interior test $\Theta$ and every real $\varphi\in C_c^\infty(B_{s_c})$
$$
\int\Big(-\tfrac12\Delta\varphi-\frac{\zeta}{|y|}\varphi\Big)\langle\Theta,V_d\rangle\,dy
=\int\varphi\Big(\langle\Theta,k_d\rangle-\mathfrak a_y[\Theta,J_0V_d]+\tfrac12\kappa^2\langle\Theta,V_d\rangle\Big)dy, \tag{9.2}
$$
that is, $L_yV_d=k_d-[A(0,y)-\tfrac12\kappa^2]V_d$ with $L_y=-\tfrac12\Delta_y-\zeta/|y|$, where
$$
k_d(y)=e^{-\zeta|y|}\Big[(J_0g_d)(0,y)+\tfrac12(\Delta_XJ_0U_d)(0,y)\Big],
$$
and $J_0k_d$ is bounded by $C$ in $H^2_y(K)$ on $B_{s_c}$.
- **(R3)** For almost every $r\in(0,r_c/2]$,
$$
\int_{S^2}\big\|J_0E_{m_0+1}F(r\omega,\cdot)\big\|^2_{H^2(B_{s_c};K)}\,d\omega\le\big(C\,r^{m_0+1-\varepsilon}\big)^2 .
$$

All of $\delta_0$, $r_c$, $s_c$, $C_*$, $L_0$, $C$ are chosen before $l$ and the ensemble; they do not depend on $d$ or the harmonic. In (R2) the traces at $X=0$ are those of the continuous representatives given by (R1) and Proposition 9.4. The first-tag source $g_d$ uses the increment $B$ cut off to the two-hole exterior at width $\delta/2$; on interior tests every cut-off width at most $4\delta$ gives the same pairing (Section 8.1: under $J_{\sigma'}$ with $\sigma'\ge2\sigma$ the source does not depend on $\sigma$).

Lean: `twoHole_contact_inputs` (TwoHoleContactInputs), proving `twoHole_receiver_statement` (TwoHoleReceiverStatement).

**How Section 10 uses Theorem 9.1.** All three spaces of (R1) are used. The $\mathcal Q$-valued column in $H_X^{d+3}H_y^2(\mathcal Q)$ controls the form term $\mathfrak a[\Theta,a_d]$ for the multiplier tests of the axis lemma, at every degree $d$ below the vanishing order $m$. The space $H_X^{m+3}H_y^3(K)$, at the degree $m$ itself, gives the $H^3_y$ regularity of the gauged second trace that the leading cusp expansion needs. The space $H_X^{d+4}H_y^2(K)$ carries the identification of the axis value of the column with $e^{\zeta|y|}J_0V_d$ and the trace bounds. The trace equation (R2) is used at the degrees $d\le m-1$ to show that form traces vanish, and at degree $m$ for the Hölder Coulomb source of the leading cusp. The sphere bound (R3) is used with $m_0=m$ and $\varepsilon=\tfrac14$, to bound the high angular part $E_{m+1}F$ in the source of the tested equation.

**Results used.**
- [TWOCOL]: Proposition 7.2 (the exterior form at width $\delta/2$, its shifts, the bounds of $\mathfrak a_y$, the second-tag fields, locality, the change of width); Lemma 7.3(4) (the tag increments, in the form (9.5) below); Proposition 7.6 (the tested lifted equation); Lemma 7.8(4) (the multiplier $e^{\pm\zeta|y|}$ on $H^2_y$).
- [TAIL] at width $\delta$ with $j_0=2m_0+2$: (T2) with words $\Lambda^j$, $0\le j\le 2m_0+2$, $y$-derivatives of order at most $2$, the weights $1$ and $\mathfrak M$ and the masks $J_{8\delta}=J_0$ and $J_{2\delta}$; and (T3).
- [LIFT] at width $\delta/2$ with the weights $1$ and $\mathfrak S$, and at width $\delta$ with the weight $\mathfrak M$.
- [GAIN] at width $4\delta$, hole width $\delta/2$ and $p=d+2$, in its endpoint case.
- From Section 8: Lemma 8.1(b)–(d) (iterated Hardy, even endpoint, dyadic assembly), Lemma 8.2 (the $X$-drift, including $p=d+2$), Lemma 8.3 (the first level from the tail, at width $\delta$) and Lemma 8.7 (weighted localization).

### 9.2 Shell rates and the lower modes

**Shell norms and rates.** Fix $s>0$ and put $\mathcal H=H^2(B_s;K)$. For a function $F$ on $(B_R\setminus\{0\})\times B_s\subset\mathbb R^N\times\mathbb R^3$ with values in $K$, and $0<t\le R/2$, put
$$
\mathcal N_t[F]=\Big(t^{-N}\int_{t/2<|X|<2t}\|F(X,\cdot)\|_{\mathcal H}^2\,dX\Big)^{1/2},\qquad \Lambda=X\cdot\nabla_X .
$$
$F$ has *rate $\gamma$ through order $p$, with constant $A$*, if $\Lambda^jF$ exists as a weak derivative on the punctured ball and $\mathcal N_t[\Lambda^jF]\le A\,t^{\gamma}$ for $j\le p$ and $0<t\le R/2$. If $F(X,y)=\phi(|X|,y)$ is radial, then $\Lambda^jF=((r\partial_r)^j\phi)(|X|,\cdot)$, and the substitution $r=e^{\sigma}$ gives
$$
c_N\,\mathcal N_t[F]^2\le\int_{|\sigma-\log t|<\log 2}\|\phi(e^{\sigma},\cdot)\|^2_{\mathcal H}\,d\sigma\le C_N\,\mathcal N_t[F]^2 . \tag{9.3}
$$
So for radial functions a rate does not depend on the dimension: it bounds the $\sigma$-derivatives of $\sigma\mapsto\phi(e^\sigma,\cdot)$ on windows of fixed length. For a function $f$ of $(x,y)\in\mathbb R^3\times\mathbb R^3$ write $\mathcal N^{(3)}_t$ for the same norm in dimension $3$, with $\Lambda=x\cdot\nabla_x$. Since $\Lambda$ commutes with $[\cdot]_{d,a}$, $\Lambda(r^{-d}\phi)=r^{-d}(\Lambda-d)\phi$, $\|[f]_{d,a}(r)\|\le\|f(r\,\cdot)\|_{L^2(S^2)}$ and $r\in(t/2,2t)$ on the shell,
$$
\mathcal N_t\big[\Lambda^j\big(|X|^{-d}[f]_{d,a}\big)\big]\le C\,t^{-d}\sum_{i\le j}\mathcal N^{(3)}_t[\Lambda^if]. \tag{9.4}
$$
Multiplication by $e^{\mu|X|}$ with $|\mu|$ bounded preserves rates for $t\le1$, because every $\Lambda^je^{\mu|X|}$ is bounded there.

**Tools from Section 8.** We use, with values in a Hilbert space $\mathcal H$ and $N\ge3$:

- (H1) the iterated Hardy inequality, Lemma 8.1(b): if $2i<N$ and $f\in H^i(\mathbb R^N;\mathcal H)$, then $\|f/|X|^i\|\le C_{N,i}\|D^if\|$;
- (HE) the even endpoint inequality, Lemma 8.1(c): if $N=2k+3$ and $U\in H^{k+3}(\mathbb R^N;\mathcal H)$ is even, then $\|\nabla U/|X|^{k+2}\|\le 2C_{N,k+1}\|D^{k+3}U\|$, with $C_{N,k+1}$ the constant of (H1). Evenness cannot be dropped: for $U=X_1\chi(X)$ with $\chi$ a cutoff the left side diverges;
- (DA) dyadic assembly, Lemma 8.1(d), in the following form. If $F$ is radial in $X$ with rate $\gamma$ through order $p$ and constant $A$ on $(B_R\setminus\{0\})\times B_s$, $R\le1$ and $N-2p+2\gamma>0$, then $F$ is bounded by $CA$ in $H_X^pH_y^2$ on $B_{R/2}\times B_s$, with $C=C(N,p,\gamma,R,s)$. This is Lemma 8.1(d) with values in $\mathcal H=H^2(B_s;K)$, followed by a radial cutoff in $X$ and a bounded extension operator $H^2(B_s)\to H^2(\mathbb R^3)$ in $y$, whose norms depend on $R$ and $s$; all radii are fixed before $l$;
- the drift bound, Lemma 8.2, which in the endpoint case $p=d+2$ rests on (HE).

We also use the Sobolev embedding:

(ST) If $a>N/2$, then $H^a(\mathbb R^N;\mathcal H)\subset C_b(\mathbb R^N;\mathcal H)$ with $\sup\|f\|\le C\|f\|_{H^a}$: by Fourier inversion and Cauchy–Schwarz, $\sup\|f\|\le(2\pi)^{-N}\int\|\hat f\|\le C\big(\int(1+|\xi|^2)^{a}\|\hat f\|^2\big)^{1/2}$, and $f$ is a uniform limit of Schwartz functions. With $\mathcal H=H^b(\mathbb R^3;K)$ this applies to $H_X^aH_y^b$, and for $b\ge2$ the values are again continuous in $y$.

Lean: `hilbert_hardy_iterate` and `hilbert_hardy_gradient_top_even` (HilbertHardyWeak); (DA) in the form used here is `g2_top_full_window_word` (G2TopFullWindow).

The even endpoint inequality enters this section twice: in the next lemma, for the lower modes that enter the source, and through Lemma 8.2 in the third gain.

**Lemma 9.2 (rates of a lower mode).** Let $0\le e<d$, $N=2e+3$, $0<\varepsilon<\tfrac12$, $\gamma=\tfrac34-\tfrac\varepsilon2$ and $R\le1$. Let $S$ be radial in $X$, bounded by $A$ in $H_X^{e+3}H_y^2$ on $B_R\times B_s$, and with rate $-\varepsilon$ through order $2d+1$ and constant $A$. Then $X\mapsto S(X,\cdot)\in\mathcal H$ is continuous on $B_R$, $\|S(0,\cdot)\|_{\mathcal H}\le CA$, and $S-S(0,\cdot)$ has rate $\gamma$ through order $d+2$, with constant $CA$, for $t\le R/4$.

*Proof.* Multiplying by a radial cutoff equal to $1$ on $B_{R/2}$, we may take $S\in H^{e+3}(\mathbb R^N;\mathcal H)$, even, of norm at most $CA$. Write $S=\phi(|X|)$ and $\Phi(\sigma)=\phi(e^\sigma)$, so that $\Lambda^jS$ corresponds to $\Phi^{(j)}$.

*Orders $1\le j\le e+3$: rate $\tfrac32$.* By Euler's identity, $\Lambda^j$ is a combination of the operators $\sum_{|\alpha|=i}\frac{i!}{\alpha!}X^\alpha\partial^\alpha$, $1\le i\le j$, so $|\Lambda^jS|\le C\sum_{i=1}^j|X|^i|D^iS|$. On the shell $A_t$, $|X|^{2i}\le(2t)^{2(e+3)}|X|^{-2(e+3-i)}$, hence
$$
\mathcal N_t\big[|X|^iD^iS\big]^2\le C\,t^{3}\int|D^iS|^2|X|^{-2(e+3-i)} .
$$
For $2\le i\le e+3$ the integral is at most $C\|D^{e+3}S\|^2$ by (H1) with $e+3-i$ steps, allowed because $2(e+3-i)<N$ exactly when $i\ge2$. For $i=1$ it is at most $C\|D^{e+3}S\|^2$ by (HE) with $k=e$. So $\mathcal N_t[\Lambda^jS]\le CA\,t^{3/2}$.

*Order $0$.* By (9.3) and the case $j=1$, $\int_{W_t}\|\Phi'\|\,d\sigma\le CA\,t^{3/2}$ on each window $W_t=(\log t-\log2,\log t+\log2)$. Summing over $t=\tau2^{-k}$ shows that $\Phi(\sigma)$ converges as $\sigma\to-\infty$; call the limit $S(0,\cdot)$. Then $\|S(X,\cdot)-S(0,\cdot)\|_{\mathcal H}\le CA|X|^{3/2}$, so $S$ is continuous at $0$ and $\mathcal N_t[S-S(0,\cdot)]\le CA\,t^{3/2}$; away from $0$, $\Phi$ is locally in $H^1$ and hence continuous. Comparing with $\mathcal N_{R/4}[S]\le C\|S\|_{L^2}$ gives $\|S(0,\cdot)\|\le CA$.

*Orders $e+3<j\le d+2$* (only when $e\le d-2$). On a window $W_t$ put $\Psi=\Phi^{(e+3)}$ and $M=2d+1-(e+3)$. Then $\|\Psi\|_{L^2(W_t)}\le CA\,t^{3/2}$ by the first case and $\|\Psi^{(M)}\|_{L^2(W_t)}\le CA\,t^{-\varepsilon}$ by hypothesis. The interpolation inequality on an interval of fixed length ([R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press 2003, Chapter 5, interpolation inequalities for intermediate derivatives]; the proof is the same for Hilbert-valued functions) gives, with $i=j-e-3$ and $\theta=i/M$,
$$
\|\Psi^{(i)}\|_{L^2(W_t)}\le C\big(\|\Psi\|^{1-\theta}\|\Psi^{(M)}\|^{\theta}+\|\Psi\|\big)\le CA\big(t^{\frac32(1-\theta)-\varepsilon\theta}+t^{3/2}\big).
$$
Since $j\le d+2$ and $e\ge0$, $\theta\le\frac{d-1-e}{2d-2-e}\le\tfrac12$, so the exponent is at least $\tfrac34-\tfrac\varepsilon2=\gamma$. As $t\le1$ and $\gamma<\tfrac32$, all three cases give rate $\gamma$. $\square$

Lean: `mode_rates` (TwoHoleShellRatesLowerMode), from `core_rates` (TwoHoleShellRatesBaseRate), `word_hardy` (TwoHoleShellRatesRadialJetHardy) and `gn_upgrade` (TwoHoleShellRatesInterpolation).


### 9.3 The source at $X$-order $d+2$

At order $d+2$ the dyadic assembly (DA) in dimension $n_d$ needs a rate greater than $\tfrac12$. A lower angular degree $e<d$ contributes to $g_d$ a term that need not vanish at $X=0$. We isolate the Taylor term of $B$ that produces it and estimate the difference from its value at $X=0$ by the first lift in dimension $n_e$.

**Multipliers.** The increment $B=A(x,y)-A(0,y)$, cut off to the two-hole exterior at width $\delta/2$, and its Taylor coefficients $\partial_x^\alpha B(0,y)$ act on $K$ by multiplication in the spectator coordinates and depend on $(x,y)$. The masks and the weights $\mathfrak S$, $\mathfrak M$ are multiplications by functions of the spectators alone; they commute with each other, with $B$ and with derivatives in $X$ and $y$. A derivative in $y$ of a product with $B$ or with a Taylor coefficient falls on both factors by the product rule. Since $B(0,y)=0$, the Taylor remainder of $B$ in $x$ after degree $q-1$ is
$$
R_q(x,y)=B(x,y)-\sum_{1\le|\alpha|\le q-1}\frac{\partial_x^\alpha B(0,y)}{\alpha!}\,x^\alpha\qquad(q\ge1),\qquad R_1=B .
$$
For $e<d$ and the real unit harmonics $Y_{e,a'}$, $a'=1,\dots,2e+1$, put
$$
c_{e,a'}(y)=\sum_{|\alpha|=d-e}\frac{\partial_x^\alpha B(0,y)}{\alpha!}\int_{S^2}Y_{d,a}\,\omega^\alpha\,Y_{e,a'}\,d\omega,\qquad
S_e=-\sum_{a'}J_0\,c_{e,a'}\,U_{e,a'},
$$
where $U_{e,a'}$ is the lifted mode of degree $e$ and harmonic $Y_{e,a'}$. $S_e$ is radial in $X\in\mathbb R^{n_e}$; through its profile we also read it as a radial function on $\mathbb R^{n_d}$.

**Lemma 9.3 (Taylor decomposition).** Let $\mathfrak M$ be the field amplitude of [TAIL] at width $\delta$ and $\mathfrak M_L$ the field amplitude of [LIFT] at width $\delta$ with an offset $o_L\le\delta/4$ (Theorem 8.9 holds for every offset below its own), both formed with one smear of width $\rho\le\delta/8$. There are $r_c,s_c\le1$ and $C$ such that, for $|x|<r_c$ and $|y|<s_c$:

1. on the support of $J_\delta$, for $1\le|\alpha|\le2m_0+3$ and $|\beta|\le2$,
$$
\big|\partial_x^\alpha\partial_y^\beta B(x,y)\big|\le C\,\mathfrak M ; \tag{9.5}
$$
2. on the support of $J_\delta$, with $\Lambda=x\cdot\nabla_x$,
$$
\big|\Lambda^jD_y^\beta R_q(x,y)\big|\le C\,|x|^q\,\mathfrak M\qquad(q\ge1,\ q+j\le 2m_0+3,\ |\beta|\le2); \tag{9.6}
$$
3. for $d\le m_0$ and $e<d$, $J_0c_{e,a'}$ and its $y$-derivatives of order at most $2$ are bounded in modulus by $C\mathfrak M$ and by $C\mathfrak M_L$;
4. on $(B_{r_c}\setminus\{0\})\times B_{s_c}$,
$$
J_0g_d=g_d^{\rm up}+\sum_{e<d}e^{(\kappa_d-\kappa_e)|X|}S_e,\qquad
g_d^{\rm up}=-e^{\kappa_d|X|}|X|^{-d}J_0\Big(\big[B\,E_dh\big]_{d,a}+\sum_{e<d}\big[R_{d-e+1}P_eh\big]_{d,a}\Big)(|X|,y),
$$
and $[BP_eh]_{d,a}=[R_{d-e}P_eh]_{d,a}$ for $e<d$.

*Proof.* (1) is Lemma 7.3(4) with $\sigma_1=\delta$, for $r_c,s_c$ at most half the observation radius of [TAIL]; it applies to every multi-index $\alpha\ne0$, with a constant depending on $|\alpha|$, and only finitely many occur.

(2) Taylor's formula in integral form gives
$$
R_q(x,y)=\sum_{|\alpha|=q}\frac{q\,x^\alpha}{\alpha!}\int_0^1(1-u)^{q-1}\,\partial_x^\alpha B(ux,y)\,du .
$$
Since $\Lambda\big(x^\alpha f(ux)\big)=|\alpha|x^\alpha f(ux)+x^\alpha(\Lambda f)(ux)$, each application of $\Lambda$ keeps the factor $x^\alpha$ and differentiates the integrand at most once more, with coefficients bounded by $|ux|\le1$; $D_y^\beta$ commutes with $\Lambda$ and falls on the integrand. The integrand then carries at most $q+j\le2m_0+3$ derivatives in $x$, each bounded by (9.5) on the support of $J_\delta$, where the spectator configuration lies.

(3) The support of $J_0$ lies in that of $J_\delta$, and $|\int_{S^2}Y_{d,a}\omega^\alpha Y_{e,a'}|\le1$ by Cauchy–Schwarz. The bound by $C\mathfrak M$ is (9.5) at $x=0$. For the bound by $C\mathfrak M_L$, write $\partial_x^\alpha B(0,y)$ as $\partial_x^\alpha P_c(c+x)$ plus $\partial_x^\alpha$ of the pair potential $G_l(c+x-R-y)$ of the two tags, both at $x=0$ (§7.3). The second term is the only part that depends on $y$; its derivatives in $x$ and $y$ are bounded uniformly in $l$ because the tags are separated (§7.3), hence by $C\le C\mathfrak M_L$. For the first term: on the support of $J_0$ every spectator is at distance at least $8\delta$ from $c$ and $R$, so Lemma 7.3(4) applies at $x=y=0$ with $\sigma_1=\delta$ and the observation radius $o_L+\rho$ of $\mathfrak M_L$, its condition $(o_L+\rho)+\rho\le\sigma_1/2$ holding because $o_L\le\delta/4$ and $\rho\le\delta/8$. It gives $|\partial_x^\alpha P_c(c)|\le C\mathfrak M_L$, which does not depend on $y$.

(4) Write $h=E_dh+\sum_{e<d}P_eh$ and, on the band $e$, $B=\sum_{1\le|\alpha|\le d-e}\partial_x^\alpha B(0,y)x^\alpha/\alpha!+R_{d-e+1}$. With $x=r\omega$, $x^\alpha=r^{|\alpha|}\omega^\alpha$ and $P_eh(r\omega)=\sum_{a'}[h]_{e,a'}(r)Y_{e,a'}(\omega)$. On $S^2$ the product $\omega^\alpha Y_{e,a'}$ is the restriction of a polynomial of degree $|\alpha|+e$, hence orthogonal to $Y_{d,a}$ when $|\alpha|<d-e$. This proves the last claim and leaves on each band the terms with $|\alpha|=d-e$:
$$
-e^{\kappa_d r}r^{-d}\,r^{d-e}\sum_{a'}c_{e,a'}[h]_{e,a'}(r)=-e^{(\kappa_d-\kappa_e)r}\sum_{a'}c_{e,a'}U_{e,a'},
$$
because $[h]_{e,a'}(r)=e^{-\kappa_e r}r^{e}\,U_{e,a'}$. The spectator multipliers $\partial_x^\alpha B(0,y)$ commute with $[\cdot]_{d,a}$, and the mask $J_0$ commutes with all of them. $\square$

Lean: `g2_top_source_split` (G2TopSourceSplit), `g2_top_critical_term` (G2TopCriticalTerm), `g2_top_remainder_cap` (G2TopRemainderCap) and `g2_top_lower_tag_le` (G2TopLowerFieldBound), with the Taylor expansion `g2_top_taylor_split` (G2TopTaylorSplit).

**Proposition 9.4 (the source at order $d+2$ and its axis value).** Fix $m_0$ and $0<\varepsilon<\tfrac12$. There is $\delta_0>0$ such that for every $\delta\le\delta_0$ there are radii $r_c,s_c>0$ and a smear bound $\rho_0>0$, and for every smear of radius at most $\rho_0$ a size $L_0$ and a constant $C$, such that for every $l\ge L_0$, every ground ensemble, every $d\le m_0$ and every harmonic $Y_{d,a}$: $J_0g_d$ coincides on $B_{r_c}\times B_{s_c}$ with a function $G_d$, radial in $X$ and continuous in $X$ with values in $H^2(B_{s_c};K)$, such that
$$
\|G_d\|_{H_X^{d+2}H_y^2(K)}+\|G_d(0,\cdot)\|_{H^2(B_{s_c};K)}\le C .
$$
Moreover $G_d(0,\cdot)=\sum_{e<d}S_e(0,\cdot)$; in particular $G_d(0,\cdot)=0$ for $d=0$. We write $(J_0g_d)(0,\cdot)$ for $G_d(0,\cdot)$.

The source one order lower, $J_\sigma Wg_d$ in $H_X^{d+1}H_y^2(K)$ for all weights $W$ and $\sigma\in\{\delta/2,\delta,2\delta\}$, is Lemma 8.3(b); in the notation of Lemma 9.3, its proof uses $[Bh]_{d,a}=[BE_dh]_{d,a}+\sum_{e<d}[R_{d-e}P_eh]_{d,a}$, and, for $\sigma\in\{\delta,2\delta\}$, (9.6) with $q=d-e$ gives the rate $-\varepsilon$; for $\sigma=\delta/2$, where (9.6) is not available, the same bound comes from Lemma 7.3(4) with $\sigma_1=\delta/2$, as in the proof of Lemma 8.3(b).

*Proof.* Take [TAIL] at width $\delta$ with $j_0=2m_0+2$, and [LIFT] at width $\delta$. Let $\delta_0$ and $\rho_0$ be at most their thresholds and smear bounds, with $\rho_0\le\delta/8$, use one smear for both, and take $r_c,s_c\le1$ below their chart radii, with $r_c$ and $2s_c$ at most the radii of Lemma 9.3. All rates below are on $(B_{r_c}\setminus\{0\})\times B_{s_c}$, with $\mathcal H=H^2(B_{s_c};K)$. The words $\Lambda^j$ of [TAIL] have length $j\le2m_0+2$, which covers both $d+2$ and $2d+1$ for every $d\le m_0$, including the two dilations needed at $d=0$.

*The tail rates.* By (T2) of [TAIL], after the mask $J_0$ or $J_{2\delta}$ and the weight $\mathfrak M$, $E_dh$ has rate $d-\varepsilon$ and $P_eh$ has rate $e-\varepsilon$ in $\mathcal N^{(3)}$ through order $2m_0+2$: $P_e=P_eE_e$ is an angular contraction on every shell and commutes with $\Lambda$ and with $y$-derivatives.

*The upper part.* By (9.6) and the product rule, multiplication by $\mathfrak M^{-1}R_q$ on the masked support raises every rate by $q$ through order $d+2$ when $q\le d+1$. With $q=1$ on $E_dh$ and $q=d-e+1$ on $P_eh$, $J_0BE_dh$ and $J_0R_{d-e+1}P_eh$ have rate $d+1-\varepsilon$; by (9.4) and the bounded $\Lambda$-derivatives of $e^{\kappa_d|X|}$, $g_d^{\rm up}$ has rate $1-\varepsilon$ through order $d+2$.

*The lower terms.* Let $e<d$. Since $J_0J_{2\delta}=J_0$,
$$
J_0c_{e,a'}U_{e,a'}=\frac{J_0c_{e,a'}}{\mathfrak M_L}\,\big(J_{2\delta}\mathfrak M_LU_{e,a'}\big)=\frac{J_0c_{e,a'}}{\mathfrak M}\,\big(J_{2\delta}\mathfrak MU_{e,a'}\big).
$$
By Lemma 9.3(3) both quotients, with their $y$-derivatives of order at most $2$, are bounded multipliers on $\mathcal H$ that do not depend on $X$. In the middle expression, $J_{2\delta}\mathfrak M_LU_{e,a'}$ is bounded by $C$ in $H_X^{e+3}H_y^2$ on $\mathbb R^{n_e}\times\mathbb R^3$ by [LIFT]; applying the first quotient to this global representative, cut off in $y$ to $B_{2s_c}$, where Lemma 9.3(3) holds, without change on $B_{s_c}$, bounds $S_e$ by $C$ in $H_X^{e+3}H_y^2$ on $B_{r_c}\times B_{s_c}$. In the last expression, $J_{2\delta}\mathfrak MP_eh$ has rate $e-\varepsilon$ through order $2d+1$, so by (9.4) at degree $e$, $J_{2\delta}\mathfrak MU_{e,a'}$ and then $S_e$ have rate $-\varepsilon$ through order $2d+1$. Both bounds concern the same function $S_e$, so the two amplitudes, whose observation radii may differ, never have to be compared. Lemma 9.2 (with $N=n_e$) shows that $S_e$ is continuous in $X$, that $\|S_e(0,\cdot)\|_{\mathcal H}\le C$, and that $S_e-S_e(0,\cdot)$ has rate $\gamma=\tfrac34-\tfrac\varepsilon2$ through order $d+2$ on shells $t\le r_c/4$. By (9.3) this rate holds also for the profile read on $\mathbb R^{n_d}$.

*Assembly.* Put $\mu_e=\kappa_d-\kappa_e$ and
$$
G=J_0g_d-\sum_{e<d}S_e(0,\cdot)
=g_d^{\rm up}+\sum_{e<d}e^{\mu_e|X|}\big(S_e-S_e(0,\cdot)\big)+\sum_{e<d}\big(e^{\mu_e|X|}-1\big)S_e(0,\cdot).
$$
Since $|\Lambda^j(e^{\mu|X|}-1)|\le C|X|$ for $|X|\le1$ and every $j$, including $j=0$, the last sum has rate $1$. The three parts have rates $1-\varepsilon$, $\gamma$ and $1$, all at least $\gamma$, through order $d+2$. (DA) with $N=n_d$, $p=d+2$ and $\gamma$ applies, since $n_d-2(d+2)+2\gamma=\tfrac12-\varepsilon>0$; so $G$ is bounded by $C$ in $H_X^{d+2}H_y^2$ on $B_{r_c/4}\times B_{s_c}$. Working in $\mathcal H$ includes all weak $y$-derivatives through order $2$, and Fubini and the uniqueness of weak derivatives identify the mixed derivatives obtained with those of the source on the chart. The subtracted terms do not depend on $X$ and have norm at most $C$ in $\mathcal H$.

Shrink $r_c$ to $r_c/8$. Multiplying by a radial cutoff in $X$ equal to $1$ on $B_{r_c}$ and supported in $B_{2r_c}$ gives $G_d$, which coincides with $J_0g_d$ on $B_{r_c}\times B_{s_c}$ and is bounded by $C$ in $H_X^{d+2}H_y^2$. Since $d+2>n_d/2$, (ST) makes $X\mapsto G_d(X,\cdot)$ continuous into $\mathcal H$ with $\sup\|G_d(X,\cdot)\|_{\mathcal H}\le C$. Finally $G_d(X,\cdot)-\sum_{e<d}S_e(0,\cdot)=G(X,\cdot)$ is continuous and has a positive rate at order $0$, so it tends to $0$ as $X\to0$: $G_d(0,\cdot)=\sum_{e<d}S_e(0,\cdot)$. The radii are minima and the constants maxima over the finitely many $d\le m_0$. $\square$

Lean: `twoHole_lifted_sources_2G_of_2B_and_firstLift` (G2TopTaylorAssembly), from `twoHole_lifted_sources_2G_of_lower_rows` (G2TopReceiverAssembly), the upper part `g2_top_receiver_upper_of_2B` (G2TopReceiverUpper), the lower terms `promote_lower` (G2TopReceiverPromotion) with `g2_top_shellRates_budget` (G2TopShellRatesBudget), the equality of the lower term at two observation radii `g2_top_slot_radius` (G2TopReceiverLowerMatch), and the trace `cutoff_trace` (G2TopCutoffTrace).

### 9.4 The third gain

The gain lemma [GAIN] raises the $X$ order of a masked lifted mode by one, given the mode at the order it starts from, its source one order lower, and the tested equation (9.1). Its proof estimates the source of the equation for the $X$ derivatives of the mode. All terms of that source are bounded by the hypotheses and by (H1), except the derivatives of the drift $\kappa\frac{X}{|X|}\cdot\nabla_X$: at order $p$ the coefficient carries up to $p$ derivatives, of size $|X|^{-p}$, and (H1) controls $|X|^{-p}$ only for $2p<n$. At $p=d+2$ one coefficient word is outside this range. The endpoint case of [GAIN] admits $p=d+2$ for an even incoming column: Lemma 8.2 bounds the drift there by (HE).

**Proposition 9.5 (one more $X$ derivative).** Fix $m_0$ and $0<\varepsilon<\tfrac12$, and let $\delta_0$ be at most the thresholds of Proposition 9.4, of [LIFT], of Lemma 8.3 and of Proposition 7.2 at hole width $\delta/2$. For $\delta\le\delta_0$ let $\mathcal Q_0$ be the form domain of the exterior form at hole width $\delta/2$, normed with the shift $C_0$ of Proposition 7.2. There are $r_c,s_c,L_0,C$ such that for every $l\ge L_0$, every ground ensemble, $d\le m_0$ and every harmonic, $J_0U_d$ coincides on $B_{r_c}\times B_{s_c}$ with a function $U^\sharp$, radial in $X$, and $U^\sharp=\iota V^\sharp$ with
$$
\|U^\sharp\|_{H_X^{d+4}H_y^2(K)}+\|U^\sharp\|_{H_X^{d+3}H_y^3(K)}+\|V^\sharp\|_{H_X^{d+3}H_y^2(\mathcal Q_0)}\le C .
$$

*Proof.* Apply Theorem 8.8 at width $4\delta$, with hole width $\sigma_h=\delta/2$, in the endpoint case $p=d+2$, with $\tau=1$. Its masks are then $J_{2\delta}$ and $J_{4\delta}$ in (D2), $J_{4\delta}$ in (ii), $J_{4\delta}$ and $J_{8\delta}$ in (iii), and $J_{8\delta}=J_0$ in (i) and in the output. The window radius $L$ is at most the radius of [LIFT] at width $\delta/2$, the radii $r_1,s_1$ of Lemma 8.3 at width $\delta$, the field radius of Proposition 7.2 at hole width $\delta/2$ and the radius of Proposition 9.4, and $\sqrt2L\le b$, with $b$ the chart radius of Proposition 7.2 at hole width $\delta/2$; then the window $B_L^2=B_L\times B_L$ lies in the joint ball $\{|X|^2+|y|^2<b^2\}$ on which Proposition 7.6 holds. Each hypothesis holds with a constant fixed before $l$ and the ensemble.

- (D1) is Proposition 7.2 at hole width $\delta/2$; this is admissible, since $\delta/2\le(4\delta)/2$.
- (D2) is Lemma 8.3 at width $\delta$ with $\sigma=2\delta$ and $w=1$: part (a) gives $u^\flat=J_{2\delta}U_d$ in $H_X^1H_y^2$, part (c) gives its $\mathcal Q_0$-valued preimages, and part (b) gives $J_{2\delta}g_d$, hence $J_{4\delta}g_d=J_{4\delta}J_{2\delta}g_d$, with two $y$-derivatives in $L^2$.
- (D3) is Proposition 7.6(b) at hole width $\delta/2$, restricted from the joint ball of radius $b$ to $B_L^2$.
- (i): $J_{8\delta}g_d=J_0g_d$ is bounded in $H_X^{d+2}H_y^2$ by Proposition 9.4. Under $J_{8\delta}$ the increment does not depend on the hole width used to form $g_d$.
- (ii): [LIFT] at width $\delta/2$ gives $J_\delta wU_d$ bounded in $H_X^{d+3}H_y^2$ for $w=1$ and $w=\mathfrak S$; since $J_{4\delta}J_\delta=J_{4\delta}$ and $J_{4\delta}$ is a contraction commuting with $X$- and $y$-derivatives, the same holds for $J_{4\delta}wU_d$. The incoming function is radial, hence even in $X$, which is what the endpoint case uses (Lemma 8.2 with $p=d+2$ and (HE) with $k=d$).
- (iii) is Lemma 8.7 at width $4\delta$ with $\tau=1$, at the offset of [LIFT].

Theorem 8.8 then gives a function $U^\sharp$, radial in $X$, equal to $J_0U_d$ almost everywhere on $B_{L/8}^2$, and $V^\sharp\in H_X^{d+3}H_y^2(\mathcal Q_0)$ with $\iota V^\sharp=U^\sharp$ and the stated bound. So the conclusion holds for every $r_c,s_c\le L/8$, with $L_0$ and $C$ the largest of the thresholds and constants over $d\le m_0$. $\square$

Lean: `m2_receiver_physical_mode` (TwoHoleTheoremMReceiverJ0PhysicalMode), with the localization `PhysicalSecondTagFields.m2_receiver_gate` (TwoHoleTheoremMReceiverJ0Gate) and the inputs assembled in `twoHoleTheoremM_receiver_top_lifts_of_2B_2G_first` (TwoHoleTheoremMReceiverJ0Lifts).

**Change of realization.** At hole width $\delta/2$ take any other shift $C_*$ admissible in Proposition 7.2, and let $\mathcal Q$ be the corresponding realization. The form domain does not change; only its norm does. Since $\|\iota v\|_K\le\|v\|_{\mathcal Q_0}$,
$$
\|v\|_{\mathcal Q}^2=\|v\|_{\mathcal Q_0}^2+(C_*-C_0)\|\iota v\|_K^2\le\big(1+(C_*-C_0)_+\big)\|v\|_{\mathcal Q_0}^2 .
$$
The identity map between the two realizations commutes with weak derivatives and with $\iota$. So the bound of Proposition 9.5 holds in $\mathcal Q$, with $C$ multiplied by $\sqrt{1+(C_*-C_0)_+}$.

Lean: `m2_top_zero_shift_map` (TwoHoleTheoremMFinalAssembly) and `TheoremMRectangle.transfer` (TwoHoleTheoremMFinalRectangle).

### 9.5 The second trace and its equation

By [LIFT] at width $\delta/2$, $J_\delta U_d$ is bounded in $H_X^{d+3}H_y^2(K)$, and $d+3>n_d/2$. By (ST), and since $H^2(\mathbb R^3;K)\subset C_b(\mathbb R^3;K)$, it has a representative that is jointly continuous in $(X,y)$ on $B_{r_c}\times B_{s_c}$.

**Definition 9.6 (second trace).** For $|y|<s_c$, $V_d(y)=e^{-\zeta|y|}(J_\delta U_d)(0,y)$, the value of the continuous representative.

Every point is a Lebesgue point of a continuous function, so $V_d(y)$ is also $e^{-\zeta|y|}$ times the limit of the averages of $J_\delta U_d$ over the balls of radius $\varrho\to0$ centred at $(0,y)$. On interior tests only $J_0V_d$ is seen, and the next lemma identifies it with the axis value of the column of Proposition 9.5. Since $e^{-\zeta|y|}U_d=e^{\kappa|X|}a_d$ with $a_d=|X|^{-d}[F]_{d,a}$, and $e^{\kappa|X|}=1$ at $X=0$, $V_d$ is the masked axis value of the ungauged column $a_d$.

**Lemma 9.7 (identification).** In the setting of Proposition 9.5, for $|y|<s_c$,
$$
J_0V_d(y)=e^{-\zeta|y|}\,U^\sharp(0,y)=\iota\big(e^{-\zeta|y|}V^\sharp(0,y)\big).
$$
In particular $J_0V_d(y)\in\iota\mathcal Q$, and $e^{\zeta|y|}J_0V_d$ is bounded by $C$ in $H^3(B_{s_c};K)$ and its $\mathcal Q$-valued preimage by $C$ in $H^2(B_{s_c};\mathcal Q)$.

*Proof.* $J_0$ is bounded on $K$, so $J_0(J_\delta U_d)$ is continuous, and $J_0J_\delta=J_0$. Thus $J_0(J_\delta U_d)$ and $U^\sharp$ are continuous functions (by (ST), since $d+4$ and $d+3$ exceed $n_d/2$) that agree almost everywhere on the open set $B_{r_c}\times B_{s_c}$, hence everywhere; at $X=0$ this is the first equality. Likewise $\iota V^\sharp$ and $U^\sharp$ are continuous and agree almost everywhere, because $\iota$ is bounded. The bounds are (ST) applied to $U^\sharp\in H_X^{d+3}H_y^3(K)$ and $V^\sharp\in H_X^{d+3}H_y^2(\mathcal Q)$. $\square$

Lean: `twoHoleSecondTrace_eq_of_inner_jets` (TheoremJSecondTraceCore) and `twoHoleSecondTrace_evaluation_of_inner_jets` (TwoHoleTheoremMTrace).

**The tested equation.** Put $w=e^{-\zeta|y|}U_d=e^{\kappa|X|}a_d$. The $y$-gauge satisfies $\mathcal Y_y=e^{\zeta|y|}\big(-\tfrac12\Delta_y-\zeta/|y|\big)e^{-\zeta|y|}$, so (9.1) multiplied by $e^{-\zeta|y|}$ is the equation for $w$ with $-\tfrac12\Delta_y-\zeta/|y|$ in place of $\mathcal Y_y$ and source $e^{-\zeta|y|}g_d$. The $X$-gauge is the identity
$$
\Big(-\tfrac12\Delta_X-\frac{Z}{|X|}\Big)\big(e^{-\kappa|X|}w\big)=e^{-\kappa|X|}\Big(-\tfrac12\Delta_X+\kappa\frac{X}{|X|}\cdot\nabla_X-\tfrac12\kappa^2\Big)w\qquad(X\ne0),
$$
which uses $\Delta_X e^{-\kappa|X|}=(\kappa^2-\kappa(n-1)/|X|)e^{-\kappa|X|}$ and $\kappa(n-1)/2=Z$ (it is the gauge identity of the proof of Proposition 7.6(b)). The tested lifted equation, Proposition 7.6(a), is the equation of $a_d=e^{-\kappa|X|}w$, with $-\tfrac12\Delta_X-Z/|X|-\tfrac12\Delta_y-\zeta/|y|+A(0,y)$, tested against $\Theta$ and functions of $(X,y)$ supported in the joint ball of radius $b$, the chart radius of Proposition 7.2 at hole width $\delta/2$; since $r_c^2+s_c^2\le b^2$ (§9.6), this ball contains $B_{r_c}\times B_{s_c}$. We use it only for tests $e^{\kappa|X|}\psi(X)\varphi(y)$ with $\psi$ supported off $X=0$; for these the $X$-gauge identity converts it into the following form. For every interior test $\Theta$, every real $\varphi\in C_c^\infty(B_{s_c})$ and every $\psi\in C_c^\infty(B_{r_c}\setminus\{0\})$,
$$
\iint\psi\varphi\,\Big\langle\Theta,\Big(-\tfrac12\Delta_X+\kappa\frac{X}{|X|}\cdot\nabla_X-\tfrac12\kappa^2\Big)J_0w-e^{-\zeta|y|}J_0g_d\Big\rangle
+\psi\,\langle\Theta,J_0w\rangle\Big(-\tfrac12\Delta\varphi-\frac{\zeta}{|y|}\varphi\Big)+\psi\varphi\,\mathfrak a_y[\Theta,J_0w]\;dX\,dy=0. \tag{9.7}
$$
Here $J_0w=e^{-\zeta|y|}U^\sharp$ has the $X$-derivatives used, by Proposition 9.5, and $J_0w(X,y)\in\iota\mathcal Q$ for almost every $(X,y)$, with $\mathfrak a_y$ applied to its preimage $e^{-\zeta|y|}V^\sharp$. The masks may be inserted because $J_0\iota\Theta=\iota\Theta$: the test lives where $J_0=1$, so by locality (Proposition 7.2(7)) its pairings with $w$, with $J_{\delta/2}w$ and with $J_0w$ coincide, for the form as well as for $K$. For the same reason the source pairing does not depend on the width, at most $4\delta$, at which $B$ is cut off.

**Proposition 9.8 (trace equation).** In the setting of Proposition 9.5, (9.2) holds for every interior test $\Theta$ and every real $\varphi\in C_c^\infty(B_{s_c})$, and $J_0k_d$ is bounded by $C$ in $H^2(B_{s_c};K)$.

*Proof.* Fix $\Theta$ and $\varphi$, and for $0<|X|<r_c$ let $\rho(X)$ be the $y$-integral of the integrand of (9.7) with the factor $\psi$ removed. By Propositions 9.4 and 9.5 and the bound $|\mathfrak a_y[\Theta,\xi]|\le C\|\Theta\|_{\mathcal Q}\|\xi\|_{\mathcal Q}$ (Proposition 7.2(3)), $\rho\in L^2(B_{r_c})$; (9.7) says $\int\psi\rho\,dX=0$ for all $\psi\in C_c^\infty(B_{r_c}\setminus\{0\})$, so $\rho=0$ almost everywhere.

We let $X\to0$ in $\rho$. By (ST) with $d+2>n_d/2$, the maps $X\mapsto U^\sharp(X,\cdot)$ and $X\mapsto\Delta_XU^\sharp(X,\cdot)$ into $H^2(B_{s_c};K)$, $X\mapsto V^\sharp(X,\cdot)$ into $L^2(B_{s_c};\mathcal Q)$, and $X\mapsto(J_0g_d)(X,\cdot)$ into $H^2(B_{s_c};K)$ are continuous. Since $\varphi/|y|\in L^2$, every term of $\rho$ except the drift term converges as $X\to0$ to its value at $X=0$. For the drift term, $\nabla_XU^\sharp\in H_X^{d+3}H_y^2$ is continuous in $X$ and odd, because $U^\sharp$ is radial; so $\nabla_XU^\sharp(0,\cdot)=0$ and
$$
\Big|\int\varphi\Big\langle\Theta,\kappa\frac{X}{|X|}\cdot\nabla_XJ_0w\Big\rangle dy\Big|\le|\kappa|\,\|\Theta\|_K\|\varphi\|_{L^2}\,\|\nabla_XU^\sharp(X,\cdot)\|_{L^2(B_{s_c};K)}\to0 .
$$
Hence $\rho$ has a limit at $X=0$, and the limit is $0$ because $\rho=0$ almost everywhere. Write the limit with $J_0w(0,y)=e^{-\zeta|y|}U^\sharp(0,y)=J_0V_d(y)$ (Lemma 9.7), $\langle\Theta,J_0V_d\rangle=\langle\Theta,V_d\rangle$, and
$$
\big\langle\Theta,-\tfrac12\Delta_XJ_0w(0,y)-e^{-\zeta|y|}(J_0g_d)(0,y)\big\rangle=-\langle\Theta,k_d(y)\rangle .
$$
This is (9.2).

For the bound, $(J_0g_d)(0,\cdot)$ is bounded in $H^2(B_{s_c};K)$ by Proposition 9.4, and $(\Delta_XJ_0U_d)(0,\cdot)=(\Delta_XU^\sharp)(0,\cdot)$ is bounded there by (ST), since $\Delta_XU^\sharp\in H_X^{d+2}H_y^2$ and $d+2>n_d/2$. Multiplication by $e^{-\zeta|y|}$ is bounded on $H^2(B_{s_c};K)$ by Lemma 7.8(4). Finally $J_0$ is a contraction commuting with $y$-derivatives. $\square$

Lean: `theoremM_receiver_at_axis` (TwoHoleTheoremMFinalAxis), from the tested equation `m3_physical_same_chart_receiver` (TwoHoleTheoremMPhysicalSameChart), the punctured-test steps `twoHoleTheoremM_ae_row_of_punctured_tests` and `twoHoleTheoremM_axis_row_of_punctured_tests` (TwoHoleTheoremMOffAxis), `theoremM_receiver_integral` (TwoHoleTheoremMFinalIntegral) and `theoremM_even_profile` (TwoHoleTheoremMFinalForcing). The forcing bound is `twoHoleTheoremM_axis_forcing_jet` (TwoHoleTheoremMAxisForcing), `twoHoleTheoremM_receiver_ungauge_jet` (TwoHoleTheoremMReceiverGauge) and `theoremM_forcing_image` (TwoHoleTheoremMFinalForcing).

### 9.6 The sphere bound and the proof of Theorem 9.1

**The sphere bound.** (R3) is (T3) of [TAIL] at width $\delta$, whose mask of depth $0$ is $J_{8\delta}=J_0$, restricted to $r_c\le r_*$ and $s_c\le s_*$: the $H^2(B_{s_c};K)$ norm is at most the $H^2(B_{s_*};K)$ norm, and $r\le r_c/2$ implies $r\le r_*/2$.

Lean: `TwoHoleTailCell.theoremM_restrict` (TwoHoleTheoremMFinalTail).

**Order of constants.** The motif, the centres $c$ and $R$ with their chart radii, $m_0$ and $\varepsilon$ are fixed first.

1. $\delta_0$ is the smallest of the thresholds of Proposition 7.2 at hole width $\delta/2$, of [TAIL] at width $\delta$, of [LIFT] at widths $\delta/2$ and $\delta$, of Lemma 8.3 at width $\delta$, and of Proposition 9.4.
2. Given $\delta\le\delta_0$: the exterior form at hole width $\delta/2$ with its shift $C_0$ and the second-tag fields of Proposition 7.2; the chart radii, observation radius and smear bound of [TAIL] at width $\delta$ with $j_0=2m_0+2$, of [LIFT] at both widths, of Lemma 8.3 at width $\delta$ and of Proposition 9.4; the localization constant of Lemma 8.7 at width $4\delta$. One admissible smear is chosen, of radius below all smear bounds. This fixes the weights $\mathfrak S$ and $\mathfrak M$. The smear does not appear in Theorem 9.1, whose conclusions are unweighted.
3. The radii $r_c$, $s_c$ are the smallest of the input radii, including those of Lemma 8.3, Lemma 9.3 and Proposition 9.4, after the halvings of (DA) and Proposition 9.5, over $d\le m_0$, and satisfy $r_c^2+s_c^2\le b^2$ with $b$ the chart radius of Proposition 7.2 at hole width $\delta/2$. The shift $C_*$ is any fixed shift admissible in Proposition 7.2 at hole width $\delta/2$, for instance $C_*=C_0$; the change of realization in §9.4 costs the factor $\sqrt{1+(C_*-C_0)_+}$.
4. $L_0$ and $C$ are the largest of the input sizes and constants over the finitely many $d\le m_0$. Every input bound is uniform in the harmonic index, so $C$ is too.

All of these are fixed before $l$ and the ensemble.

*Proof of Theorem 9.1.* Let $\delta\le\delta_0$ and the constants be as above, and let $l\ge L_0$, a ground ensemble, $d\le m_0$ and a harmonic $Y_{d,a}$ be given. (R1) is Proposition 9.5, transferred to the realization with shift $C_*$ by the change of realization of §9.4. (R2): $J_0V_d(y)\in\iota\mathcal Q$ is Lemma 9.7, and the trace equation (9.2) with the bound on $J_0k_d$ is Proposition 9.8. (R3) is the sphere bound above. $\square$

Lean: `twoHole_receiver_of_receiver_top_lifts` (TwoHoleTheoremMFinalAssembly), with the inputs of `twoHoleTheoremM_receiver_top_lifts_of_2B_2G_first` (TwoHoleTheoremMReceiverJ0Lifts) and the sources of `twoHole_lifted_sources_2G_of_2B_and_firstLift` (G2TopTaylorAssembly); the root is `twoHole_contact_inputs` (TwoHoleContactInputs).

## 10. The trace at a second nucleus vanishes, and the contradiction

**Results of this section.**

**Proposition 10.1 [VANISH].** Assume the conclusion of [RETAINED] at the point $c$. Then for every nucleus $R\neq c$ and every $0<\rho\le r_0/2$ ($r_0$ the cutoff radius of §10.1) the retained two-hole trace $\tau_j(R,\rho)$ of (10.2) tends to zero as $j\to\infty$.

**Completion of [CONTACT] (§10.9).** Proposition 10.1, the removal of the auxiliary hole (Lemma 10.25) and signed transport (Proposition 10.26, proved in §10.9) exclude the sequence of [RETAINED]; hence the contact theorem (Theorem 4.1) holds.

*Results used from other sections.* The standing facts (S1) and (S6) of Section 2.7; from Section 5: the trace jet [JET], the residual [RES], the moments [MOM], the local budgets [BUDGET], the nuclear chart regularity [NUC] and the one-hole lower bound, Lemma 5.8; the surviving coefficient [RETAINED] (Section 6); from [TWOCOL] (Section 7): the exterior form, Proposition 7.2 (lower bound (1), IMS and weight identities (5), multipliers and locality (7)), the potentials $P_c$, $P_R$ and the increments $B$, $W_y$ of §7.3, Lemma 7.3(1) and (4) (gradients of the count majorant and the field amplitude, tag increments), the tested lifted equation, Proposition 7.6(a), and Lemma 7.8(4); the first lift [LIFT] at width $8\sigma$ (Section 8); the receiver estimates [RECV] at width $\sigma/8$ with $m_0=m$ and $\varepsilon=\tfrac14$ (Section 9).

*Plan.* §10.1 fixes the data and the order of limits. §10.2 shows that the retained trace is the value at $y=0$ of the second trace of the two-tag column, and that the lower second traces vanish. §10.3 turns a nonvanishing retained trace into a nonvanishing norming vector. §10.4 builds the spectator tests. §10.5 is the potential theory of the two-pole equation. §10.6–10.7 derive the joint source on the $y$-dipole. §10.8 reads off the degree-six axial coefficient, which forces the dipole at the second nucleus to vanish against the sign given by the norming test; this proves Proposition 10.1. §10.9 removes the auxiliary hole, proves signed transport (Proposition 10.26) and closes the argument.

*Notation.* Some letters carry more than one meaning in this section. $r_0$ is the cutoff radius of §10.1, not a chart radius of Section 7 (Section 7 is applied with both chart radii equal to $r_{\rm ch}$ of §10.1). $\rho$ is the retained radius of (10.2); $\rho_c$, $\rho_{\rm sm}$ and $\rho_w$ are the chart radius at $c$, the smear width of [LIFT] and a spectator density; in §10.9 $\rho$ also denotes a density. $\varepsilon$ is the norming level of Corollary 10.8; the exponent of [RECV] is written out as $\tfrac14$, and $\varepsilon$, $\varepsilon_t$ are local in §10.9. $q$ is a spectator configuration in $P_c(\cdot;q)$ and $P_R(\cdot;q)$, the shifted form in $q[\cdot,\cdot]$, and the constant in $N_j=q\,l_j^3$. $b$ is a harmonic component index in §§10.3–10.8 and the hole radius of Proposition 10.27 in §10.9. $w$ is the normalized coefficient $z/\|z\|$, a component $w_i$ of the norming vector, or the pair part $w(y)$ of $W_y$. $n$ is the dimension of $X$; §10.5 uses $n$ and $N=n+3$ for general dimensions, and the proof of Proposition 10.26 sets $n=N-1$. In Proposition 10.24 and its proof, $A$, $B$ and $S$ are local, distinct from the form $A$, the increment $B$ and the selection $\mathcal S$. $T=(r^2+s^2)^{1/2}$ is distinct from the Taylor coefficients $T_j$, the smoothing operators of Lemma 10.12 and the kinetic energy $\mathcal T$.

### 10.1 Data, the retained trace, and the order of limits

**The data.** Fix the point $c$ and its charge $Z\ge 0$. By [RETAINED] there are volumes $l_j\to\infty$, ground ensembles $\Gamma_j$ on $Q_{l_j}$ with $N_j=q\,l_j^3\ge 2$, a chart radius $\rho_c>0$ (no nucleus other than $c$ in $B(c,4\rho_c)$), a degree $m=k+1\ge 1$, a mask scale $\delta>0$ (the one-hole mask $b_\delta$ vanishes when a spectator lies within $\delta$ of $c$), a harmonic index $a$ of degree $m$ and a floor $\kappa_*>0$, such that the masked degree-$m$ traces
$$
z_j=b_\delta v_{j,m,a}\qquad\text{satisfy}\qquad \|z_j\|\ge\kappa_*\ \text{ for all } j, \tag{10.1}
$$
and every lower masked coefficient vanishes in the limit: $\|b_{\sigma'}v_{j,d,a}\|\to 0$ for every $\sigma'>0$, every $d<m$ and every $a$. The index $j$ is dropped when no confusion arises; $N=N_j$, $l=l_j$. Let $d_{\min}>0$ be the smallest distance between two distinct nuclei of the crystal, and fix a cutoff radius $0<r_0\le1$ with $2r_0\le\min(\rho_c,\delta)$ and $4r_0\le d_{\min}$. With $r_0$ fixed, let $\delta_*$ be the smallest mask width of the list of §5.2 for the application of Section 5 at width $\delta$ and degree $m$; the smear $\eta$ of that application (Section 2.4), of radius $r_\eta\le\min(\delta_*/16,\rho_c/4,r_0/2)$, is fixed with $r_0$; the traces at other widths and degrees used in Lemmas 10.4–10.5 do not depend on the smear. It enters through the local budgets of Proposition 5.5 in §10.9.

**Selection.** Let $K_1$ be the $L^2$ space of the $N-1$ spectators of the tagged column and $K$ the $L^2$ space of $N-2$ of them (with spins and the ensemble index, as in Section 2). For $f\in K_1$ and a point $\theta\in Q_l$ put
$$
\mathcal S f(\theta)=\sqrt{N-1}\,f(\theta,\cdot)\in K ,
$$
the column with one spectator placed at $\theta$. For a nucleus $R$ let $\chi_R$ be a smooth cutoff of the selected variable, equal to one on $B(R,r_0)$ and supported in $B(R,2r_0)$, and put $P_Rf(\theta)=\chi_R(\theta)\,\mathcal Sf(\theta)$. By [NUC], applied with this $r_0$ and this smear, $\|P_Rz_j\|_{H^{7/4}(Q_l;K)}^2\le K_{\rm nuc}$ for all large $j$, with $K_{\rm nuc}$ independent of $j$ and of $R$. Discarding finitely many $j$, we assume that this and the other conclusions of Section 5 at width $\delta$ and degree $m$ hold for every $j$.

**Lemma 10.2 (point values).** Let $t>3/2$ and $P\in H^t(Q_l;\mathcal H)$ with values in a Hilbert space $\mathcal H$. The Fourier series of $P$ converges absolutely, so $P$ has a continuous representative, and for every $M\ge 1$ and every $\theta$
$$
\|P(\theta)\|\le C_t\,\|P\|_{H^t},\qquad \|P(\theta)\|\le C\,M^{3/2}\|P\|_{L^2}+C_t\,M^{3/2-t}\|P\|_{H^t},
$$
with constants independent of $l$.

*Proof.* Write $P=\sum_\xi \hat P(\xi)e^{i\xi\cdot\theta}$ over $\xi\in(l\Lambda)^*$, with $\hat P(\xi)=|Q_l|^{-1}\int P e^{-i\xi\cdot\theta}$, so that $\sum_\xi\|\hat P(\xi)\|^2=|Q_l|^{-1}\|P\|_{L^2}^2$ and $\sum_\xi(1+|\xi|^2)^t\|\hat P(\xi)\|^2=|Q_l|^{-1}\|P\|_{H^t}^2$. The number of $\xi$ in a ball of radius $M\ge1$ is at most $C M^3|Q_l|$, and $\sum_{|\xi|>M}(1+|\xi|^2)^{-t}\le C_t M^{3-2t}|Q_l|$, both by comparison with the integral over $\mathbb R^3$ (the dual lattice has density $|Q_l|/(2\pi)^3$). Cauchy–Schwarz on $\{|\xi|\le M\}$ and on $\{|\xi|>M\}$ gives the split bound; $M=1$ in the second sum gives the first bound. $\square$

The **one-hole contact** and the **retained trace** at a nucleus $R\ne c$ are, for $0<\rho\le r_0/2$,
$$
\kappa_j(R)=\|P_Rz_j(R)\|_K^2,\qquad \tau_j(R,\rho)=\|J_\rho\,P_Rz_j(R)\|_K^2 , \tag{10.2}
$$
where point values are those of the continuous representative and $J_\rho$ is the smooth two-hole mask of width $\rho$ around $c$ and $R$ acting on the $N-2$ remaining spectators; since $|R-c|\ge4\rho_c\ge8r_0\ge16\rho$ (no nucleus other than $c$ lies in $B(c,4\rho_c)$, $2r_0\le\rho_c$ and $\rho\le r_0/2$), the $2\rho$-neighbourhoods of $c$ and $R$ are disjoint, as Section 2.4 requires. For $w=z/\|z\|$ the spectator density $\rho_w(\theta)=\|\mathcal Sw(\theta)\|^2$ satisfies $\rho_w(R)=\kappa(R)/\|z\|^2$.

All masks below are multiplications by functions with values in $[0,1]$. The two-hole mask $J_\sigma$ vanishes when a spectator lies within $\sigma$ of $c$ or of $R$ and equals one when all lie outside $2\sigma$. Hence $J_{\sigma_1}\le J_{\sigma_2}$ and $J_{\sigma_1}J_{\sigma_2}=J_{\sigma_1}$ whenever $2\sigma_2\le\sigma_1$; the same holds for the one-hole masks $b_\sigma$, and $J_\sigma b_{\sigma'}=J_\sigma$ when $2\sigma'\le\sigma$. [RECV] is applied below with width $\sigma/8$; its plateau mask is then $J_\sigma$, and a form vector $\Theta$ with $J_\sigma\Theta=\Theta$ is an *interior test*.

**The two-tag objects.** Fix a nucleus $R\ne c$ of charge $\zeta>0$ and put $r_{\rm ch}=\min(\rho_c/2,d_{\min}/4)$. Then $B(c,4r_{\rm ch})$ and $B(R,4r_{\rm ch})$ are disjoint (as $|R-c|\ge4\rho_c\ge8r_{\rm ch}$) and contain no nucleus other than $c$ and $R$, so Section 7 applies with both of its chart radii equal to $r_{\rm ch}$; and $r_0\le r_{\rm ch}$ by the choice of $r_0$. With $x=$ first tag $-\,c$, $y=$ second tag $-\,R$, the two-tag column is $F(x,y)=\sqrt{N(N-1)}\,\psi(c+x,R+y,\cdot)\in K$. For a degree $d$ and a real harmonic component $a$, $a_d(r,y)=r^{-d}[F]_{d,a}(r,y)$, lifted radially in $X\in\mathbb R^{n_d}$, $n_d=2d+3$; $U_d=e^{\kappa_d r+\zeta s}a_d$, and $V_d$ is the second trace of Definition 9.6 at $\delta=\sigma/8$. By [RECV] (R1), applied with $\delta=\sigma/8$, the masked mode $J_\sigma U_d$ lies in $H_X^{d+4}H_y^2(K)\cap H_X^{d+3}H_y^3(K)\cap H_X^{d+3}H_y^2(\mathcal Q)$ on a fixed chart, with a bound uniform in $l$, for every mask scale $\sigma\le\sigma_*$ and $d\le m$ ([RECV] with $m_0=m$), where $\sigma_*>0$ is the smallest of the thresholds on $\sigma$ listed under *Order of limits* below; since $d+3>n_d/2$, $J_\sigma U_d$ has a continuous representative, and by Lemma 9.7
$$
J_\sigma V_d(y)=e^{-\zeta s}(J_\sigma U_d)(0,y),\qquad J_{\sigma''}V_d(y)=e^{-\zeta s}(J_{\sigma''}U_d)(0,y)\quad(\sigma''\ge2\sigma),
$$
the second because $J_{\sigma''}=J_{\sigma''}J_\sigma$. So $J_\sigma V_d$ lies in $H^2_y(K)$ (multiplication by $e^{-\zeta s}$ is bounded on $H^2$, Lemma 7.8(4)) and is continuous in $y$. No unmasked axis value of $U_d$ is used: every vector $\Theta$ paired with $U_d$, $a_d$ or $V_d$ below satisfies $J_\sigma\Theta=\Theta$, so $\langle\Theta,U_d\rangle=\langle\Theta,J_\sigma U_d\rangle$, and such a pairing is read as the continuous scalar function $(X,y)\mapsto\langle\Theta,(J_\sigma U_d)(X,y)\rangle$; likewise $\langle\Theta,V_d(y)\rangle=\langle\Theta,J_\sigma V_d(y)\rangle$.

**Order of limits.** The following are fixed in this order, each before the next: the nucleus $R$ and the radius $\rho$ (Proposition 10.1); the mask scale $\sigma$, below the thresholds of [LIFT] at width $8\sigma$, of [RECV] at width $\sigma/8$ and of Lemma 10.10, and with $64\sigma\le\rho$; a smear for [LIFT] at width $8\sigma$, of width $\rho_{\rm sm}$ below its smear bound and at most $\sigma/2$, which fixes the weights $\mathfrak S$ and $\mathfrak M=\mathfrak M_o$ of [LIFT] at width $8\sigma$, where $o$ is the smaller of $\sigma$ and the offset of [LIFT] at width $8\sigma$ (Theorem 8.9 holds for every smaller offset), so that $o+2\rho_{\rm sm}\le2\sigma$; the chart radius $L$, at most $\sigma$, at most $o/2$, at most the chart radius of Proposition 7.2 at hole width $\sigma/16$, at most $r_c/2$ and $s_c$ for the radii $r_c,s_c$ of [RECV], and at most $t_0/2$ of Corollary 10.6; the harmonic component $(b,i)$ and the norming level $\varepsilon$ (Corollary 10.8); the test parameters $\mathsf K,\tau$ (Proposition 10.13). Only then does $j\to\infty$, along subsequences. Every limit function lives on the fixed chart $\mathfrak B_L=\{(X,y):|X|^2+|y|^2<L^2\}$, and every statement $O(T^b)$ or $o(T^b)$, $T=(r^2+s^2)^{1/2}$, concerns these limit functions as $T\to0$. The limits $j\to\infty$ and $T\to0$ are never interchanged.

### 10.2 The retained trace is a second trace at $y=0$

**Lemma 10.3 (selection).** Let $f\in K_1$ have $|f|$ symmetric under permutations of the spectators, let $\sigma>0$ and $0<t_0\le\sigma$. Then
$$
\int_{B(0,t_0)}\|J_\sigma\,\mathcal Sf(R+y)\|_K^2\,dy\le\|f\|_{K_1}^2 .
$$

*Proof.* By symmetry of $|f|$ the left side equals $\int\sum_{i=1}^{N-1}\mathbf 1_{B(R,t_0)}(z_i)\,J_\sigma(z_{\neq i})^2|f(z)|^2\,dz$, where $z_{\ne i}$ are the spectators other than $z_i$. If two spectators $z_i,z_k$ lie in $B(R,t_0)$, then $J_\sigma(z_{\neq i})=0$, because $z_k$ is within $\sigma$ of $R$. So the sum is at most one pointwise. $\square$

The point of the lemma is that one-hole smallness passes to the second tag with the factor $\sqrt{N(N-1)}$ already in $F$, and with no further factor $N-1$.

**Lemma 10.4 (identification of the second trace).** Fix $\sigma\le\sigma_*$, a degree $d\le m$, a component $a$, and $\sigma'\le\sigma/2$. There are $t_0>0$ and $j_0$ such that for $j\ge j_0$ and almost every $y\in B(0,t_0)$
$$
J_\sigma V_{d,a}(y)=J_\sigma\,P_R\big(b_{\sigma'}v_{d,a}\big)(R+y).
$$
Here $b_{\sigma'}v_{d,a}=z_{\sigma'}$ is the masked free coefficient of Section 5 (Section 5 applied at width $\sigma'$ and degree $d$, with its own list of masks and smear; $j_0$ includes its size threshold).

*Proof.* Let $F_1(x)=\sqrt N\psi(c+x,\cdot)\in K_1$ be the one-tag column. Then $F(x,y)=\mathcal S F_1(x)(R+y)$, and taking the degree-$d$ angular component in $x$ commutes with selection (they act on different variables). Hence the lifted one-tag mode $f_1(X)=e^{\kappa_d|X|}|X|^{-d}[F_1]_{d,a}(|X|)$ satisfies, for a.e. $(X,y)$ near $0$,
$$
J_\sigma e^{-\zeta s}U_{d}(X,y)=J_\sigma\,\mathcal S\big(b_{\sigma'}f_1(X)\big)(R+y),
$$
where we used $J_\sigma b_{\sigma'}=J_\sigma$ on the remaining spectators, and that the factor of $b_{\sigma'}$ for the selected spectator equals one: $|R+y-c|\ge4\rho_c-|y|\ge7r_0>2\sigma'$ for $|y|\le r_0$, because $2\sigma'\le\sigma\le r_0$ (in §10.1, $\sigma\le\rho/64$). Let $t_0\le\min(\sigma,r_0,s_c)$. By Lemma 10.3 the map $g\mapsto[y\mapsto J_\sigma\mathcal Sg(R+y)]$ is a contraction from the antisymmetric vectors of $K_1$ to $L^2(B(0,t_0);K)$. As $X\to0$, $b_{\sigma'}f_1(X)\to z_{\sigma'}$ in $K_1$ by [JET] and Corollary 5.2(1) at width $\sigma'$ and degree $d$ (the masked lift agrees near $0$ with a continuous function whose value at $0$ is the masked trace). On the left, $J_\sigma e^{-\zeta s}U_d(X,\cdot)\to e^{-\zeta s}(J_\sigma U_d)(0,\cdot)=J_\sigma V_{d,a}$ in $L^2(B(0,t_0);K)$, by continuity of the $X$-trace on $H_X^{d+3}H_y^2(K)$ and §10.1. So the identity holds for a.e. $y\in B(0,t_0)$ with $X=0$; since $\chi_R=1$ on $B(R,r_0)$ and $t_0\le r_0$, $\mathcal S$ may be replaced by $P_R$. $\square$

Only the almost-everywhere identity is used: no regularity of the selected column at width $\sigma'$ is needed.

**Lemma 10.5 (the retained trace is read at $y=0$).** Let $64\sigma\le\rho$ and $\sigma\le\sigma_*$. For $j$ large,
$$
\tau_j(R,\rho)\le\big\|J_{32\sigma}V_{m,a}(0)\big\|_K^2 .
$$

*Proof.* Take $\sigma'\le\min(\sigma,\delta)/2$; then $z_j=b_\delta(b_{\sigma'}v)$ (Section 5, traces at other widths), with $v=v_{j,m,a}$. The one-hole mask is a product of one-body factors, so selection splits off the factor of the selected spectator: for $g\in K_1$,
$$
\mathcal S(b_\delta g)(\theta)=\beta(\theta)\,b'_\delta\,\mathcal Sg(\theta),\qquad\beta(\theta)=\cos\big(\tfrac\pi2\theta^c_\delta(\theta)\big)\in[0,1],
$$
where $b'_\delta$ is the one-hole mask of the $N-2$ remaining spectators. With $J_\rho=J_\rho J_\sigma$ (as $\rho\ge2\sigma$) and Lemma 10.4 at $d=m$, for a.e. $y$ near $0$
$$
J_\rho P_Rz_j(R+y)=\beta(R+y)\,b'_\delta\,J_\rho V_{m,a}(y).
$$
Both sides are continuous in $y$: the left by [NUC] and Lemma 10.2, the right because $\beta$ is continuous and $J_\rho V_{m,a}(y)=e^{-\zeta s}(J_\rho U_m)(0,y)$ (§10.1). So the identity holds at $y=0$. Since $0\le\beta,b'_\delta\le1$ and $0\le J_\rho\le J_{32\sigma}$ (as $\rho\ge64\sigma$), $\tau_j(R,\rho)=\|J_\rho P_Rz_j(R)\|^2\le\|J_{32\sigma}V_{m,a}(0)\|^2$. $\square$

**Corollary 10.6 (lower second traces vanish).** For $\sigma\le\sigma_*$, every $d\le k$ and every component $a$, $\sup_{|y|\le t_0/2}\|J_\sigma V_{d,a}(y)\|_K\to0$ as $j\to\infty$.

*Proof.* By Lemmas 10.3 and 10.4, $\int_{B(0,t_0)}\|J_\sigma V_{d,a}\|^2\le\|b_{\sigma'}v_{j,d,a}\|^2\to0$ by [RETAINED]. By §10.1, $\|J_\sigma V_{d,a}\|_{H^2(B(0,t_0);K)}\le C$. The interpolation inequality $\sup_{B(0,t_0/2)}\|g\|\le C\|g\|_{L^2(B(0,t_0))}^{1/4}\|g\|_{H^2(B(0,t_0))}^{3/4}$ in dimension three (valid for Hilbert-valued $g$, after extension from the ball) concludes. $\square$

Lean: Lemma 10.3 is `GroundCell.lintegral_selection_le` (SelectionBoundLocal); Lemma 10.4 is `secondTrace_of_nuclearJet` (NuclearTraceLocal); Lemma 10.5 is `GroundCell.retainedTrace_le_selection` (RetainedSelectionLocal) with `CFinalGDRetained.axis_not_tendsto_of_nuclearJet` (AxisSelectionLocal); Corollary 10.6 is `cfinalGD_joint_lowerK_of_nuclearJet` (LowerKLocal); the absolute convergence of Lemma 10.2 is `selected_summable_of_nuclear` (NuclearPointLocal).

### 10.3 From the retained trace to a norming vector

For Hilbert-space coefficients $V=(V_a)_{a\le 2m+1}$ let $P_m(x;V)=\sum_a V_a\,|x|^mY_{m,a}(x/|x|)$, a homogeneous harmonic polynomial of degree $m$ in $x$ with values in the Hilbert space. Its derivative $\partial_{x_j}P_m(x;V)$ is a homogeneous harmonic polynomial of degree $k=m-1$; write $p_j(V)\in\mathcal H^{2k+1}$ for its vector of coefficients in the basis $|x|^kY_{k,b}$.

**Lemma 10.7 (Euler and the pair Hessian).** (i) $\|V\|\le C_m\sum_{j=1}^3\|p_j(V)\|$. (ii) Let $H_l=\operatorname{Hess}G_l(c-R)$, $G_l$ the mean-zero periodic Green function of $Q_l$. Then $D^\alpha G_l\to D^\alpha|\cdot|^{-1}$ uniformly near $c-R$ for every $\alpha$, $H_l\to H=\operatorname{Hess}(|\cdot|^{-1})(c-R)$, and $H$ is invertible; so $|H_l^{-1}|\le C$ for $l$ large.

*Proof.* (i) By Euler's identity $x\cdot\nabla P=mP$, so $p_j(V)=0$ for all $j$ forces $P=0$, hence $V=0$. The map $V\mapsto(p_j(V))_j$ is given by a fixed scalar matrix acting on the coefficients; it is injective on scalar coefficients and therefore has a left inverse, which acts componentwise on Hilbert-valued coefficients with the same norm. (ii) $G_l(w)=l^{-1}G(w/l)$ and $G(w)=|w|^{-1}+g(w)$ with $g$ smooth near $0$; hence $D^\alpha G_l(w)-D^\alpha|w|^{-1}=l^{-1-|\alpha|}(D^\alpha g)(w/l)\to0$. Finally $\operatorname{Hess}(|w|^{-1})=(3\hat w\hat w^{\mathsf T}-I)|w|^{-3}$ has eigenvalues $2|w|^{-3},-|w|^{-3},-|w|^{-3}$. $\square$

Put $p(y)=(p_j(V_m(y)))_{j=1,2,3}$, built from the second trace $V_m=(V_{m,a})_a$ of all components, and define the **norming vector**
$$
w=H_l\,p(0),\qquad w_{b,i}=\sum_{j}(H_l)_{ij}\,p_{j,b}(0)\in K ,\qquad b\le 2k+1,\ i\le3. \tag{10.3}
$$

**Corollary 10.8.** Suppose $\tau_j(R,\rho)\not\to0$ for some $R\ne c$ and $\rho>0$. Then for every $\sigma\le\sigma_*$ with $64\sigma\le\rho$ there are $\varepsilon>0$, a component $(b,i)$ and a subsequence along which $\|J_{32\sigma}w_{b,i}\|_K\ge\varepsilon$.

*Proof.* Pass to a subsequence with $\tau_j(R,\rho)\ge\varepsilon_0>0$. By Lemma 10.5, $\|J_{32\sigma}V_m(0)\|\ge\varepsilon_0^{1/2}$. The masks commute with scalar matrices, so Lemma 10.7 gives $\|J_{32\sigma}V_m(0)\|\le C\sum_{b,i}\|J_{32\sigma}w_{b,i}\|$ for $j$ large. There are finitely many $(b,i)$; one of them works along a further subsequence. $\square$

Lean: `leading` (LeadingLocal), `cfinalGD_pairHessian_uniform_leftInverse` (CFinalGDPairHessian), `cfinalGD_pairHessian_limit` (CFinalGDGreenHessian), `theoremJ_gradCoeff_leftInverse` (CFinalGDGradient), `retained_extraction` (RetainedExtractionLocal).

From here on, assume for contradiction that $\tau_j(R,\rho)\not\to0$; fix $\sigma$ (below all thresholds and with $64\sigma\le\rho$), and $\varepsilon$, $(b,i)$ and the subsequence from Corollary 10.8. We write $w_i$ for $w_{b,i}$.


### 10.4 Multipliers and spectator tests

**The form.** We use the exterior form of Proposition 7.2 at hole width $\sigma/16$ (the form of [RECV] at width $\sigma/8$) with its shift $C_*=C_{\sigma/16}$, on the form domain $\mathcal Q$, and identify $\Theta\in\mathcal Q$ with $\iota\Theta\in K$. Write $q$ for the form of $A(0,0)$, shift included. Its domain $\mathcal Q$ is not dense in $K$: its vectors vanish when a spectator lies within $\sigma/16$ of $c$ or $R$. As in Proposition 7.2(8), let $K_{\rm ext}$ be the closure of $\mathcal Q$ in $K$ and $P_{\rm ext}$ the orthogonal projection onto it. The form $q$ is closed on $K_{\rm ext}$ with dense domain $\mathcal Q$, and $A$ denotes its self-adjoint operator on $K_{\rm ext}$ [Kato, *Perturbation Theory for Linear Operators*, Theorem VI.2.1]: $D(A)\subset\mathcal Q$ is a core of $q$, and $q[\Xi,\xi]=\langle A\Xi,\xi\rangle$ for $\Xi\in D(A)$ and $\xi\in\mathcal Q$. For $\lambda\ge0$, $(A+\lambda)^{-1}$ denotes the bounded operator $(A+\lambda)^{-1}P_{\rm ext}$ on $K$, which is zero on $K_{\rm ext}^\perp$. Since $\langle\xi,h\rangle=\langle\xi,P_{\rm ext}h\rangle$ for $\xi\in\mathcal Q$, for every $h\in K$ the vector $z=(A+\lambda)^{-1}h$ is the unique $z\in\mathcal Q$ with $q[\xi,z]+\lambda\langle\xi,z\rangle=\langle\xi,h\rangle$ for all $\xi\in\mathcal Q$. We use:

- (F1) $q[\Theta]\ge\|\Theta\|^2$ (Proposition 7.2(1));
- (F2) (Proposition 7.2(5) and (7)) for a real, bounded, Lipschitz function $g$ of the configuration, symmetric under permutations of the spectators (so that it acts on the antisymmetric space $K$), $g\mathcal Q\subset\mathcal Q$ and $q[g\Theta]=\operatorname{Re}q[g^2\Theta,\Theta]+\tfrac12\||\nabla g|\Theta\|^2$, and for real, bounded, Lipschitz, symmetric $\varphi$ and real $\alpha$
$$
\operatorname{Re}q\big[e^{\alpha\varphi}\Theta,e^{-\alpha\varphi}\Theta\big]=q[\Theta]-\tfrac{\alpha^2}2\||\nabla\varphi|\Theta\|^2 ; \tag{10.4}
$$
here $\nabla$ is the gradient in all spectator positions;
- the count majorant $\mathfrak S\ge1$ and the field amplitude $\mathfrak M\ge1$, the weights of [LIFT] fixed in §10.1, satisfy $|\nabla\mathfrak S|+|\nabla\mathfrak M|\le C\mathfrak S^{1/2}$ (Lemma 7.3(1)).

A **test** is a $\Theta\in\mathcal Q$ that vanishes unless every spectator is at distance at least $8\sigma$ from $c$ and from $R$. Then $J_\sigma=1$ on a neighbourhood of its support, so $\Theta$ is an interior test, and for $f$ with $J_\sigma f\in\mathcal Q$ we put $q[\Theta,f]=q[\Theta,J_\sigma f]$. For $\mathsf K_1\ge1$ let $\mathcal G_{\mathsf K_1}$ (resp. $\mathcal G'_{\mathsf K_1}$) be the set of configurations with every spectator at distance at least $8\sigma$ (resp. $4\sigma$) from $c$ and $R$ and $\mathfrak S,\mathfrak M\le \mathsf K_1$.

**Lemma 10.9 (multiplier tests).** Let $g$ be a real Lipschitz function of the configuration, symmetric under permutations of the spectators, with $|g|\le G_0$, $|\nabla g|\le G_1$. Then $q[g\Theta]\le 4G_0^2\,q[\Theta]+G_1^2\|\Theta\|^2$.

*Proof.* This is the multiplier bound of Proposition 7.2(7) for the form $q=q_{0,0}$. $\square$

**The tag multipliers.** By §7.3, the increments of the spectator operator in the tags are multiplications by functions of the spectator configuration $q$:
$$
B(x,y)=A(x,y)-A(0,y)=P_c(c+x;q)-P_c(c;q)+G_l(c+x-R-y)-G_l(c-R-y),
$$
$$
W_y=A(0,y)-A(0,0)=P_R(R+y;q)-P_R(R;q)+G_l(c-R-y)-G_l(c-R),
$$
where $P_c$ and $P_R$ are the potentials of §7.3 (spectators, nuclei and background, with the bare pole of the own nucleus removed). Define the Taylor coefficients at the centres, as symmetric tensors,
$$
T_j(q)=\tfrac1{j!}D^j_zP_c(c;q)\ (j\ge1),\qquad E^c=T_1,\qquad E^R(q)=\nabla_zP_R(R;q),\qquad G^R(q)=D_z^2P_R(R;q),
$$
and the pair field $E_{\rm pair}(y)=\nabla G_l(c-R-y)$. Fix $\chi$ smooth, with values in $[0,1]$, equal to $1$ on $[0,1]$ and to $0$ on $[2,\infty)$; let $\theta'(z)=\min\big(4\sigma,(8\sigma-\operatorname{dist}(z,\{c,R\}))_+\big)$ and $\varphi'=(\sum_k\theta'(q_k)^2)^{1/2}$. For a coefficient $T$ and $\mathsf K_1>0$ put
$$
\gamma_T=\chi(\mathfrak S/\mathsf K_1)\,\chi(\mathfrak M/\mathsf K_1)\,\chi(\varphi'/2\sigma)\,T .
$$

**Lemma 10.10 (tag multipliers).** Fix $J\ge2$. Let $\sigma$ be so small that Lemma 7.3(4) applies with $\sigma_1=4\sigma$, and let the chart radius satisfy $L\le\sigma$ and $L\le o/2$, with $o$ the offset fixed in §10.1. For every $\mathsf K_1$ there is $C(\mathsf K_1)$, independent of $l\ge L_0$, such that on $\mathcal G'_{\mathsf K_1}$ and for $|x|,|y|\le L$:
1. $|T_j|\le C(\mathsf K_1)$ for $1\le j\le J$, and $|E^R|+|G^R|\le C(\mathsf K_1)$;
2. $\big|P_c(c+x)-P_c(c)-\sum_{1\le j\le J}T_j[x^{\otimes j}]\big|\le C(\mathsf K_1)r^{J+1}$ and $\big|W_y-E^R\cdot y-\tfrac12y\cdot G^Ry-w(y)\big|\le C(\mathsf K_1)s^3$, where $w(y)=G_l(c-R-y)-G_l(c-R)$;
3. on configurations with every spectator at distance at least $4\sigma$ from $c$ and $R$, $|\nabla_qT_j|^2+|\nabla_qE^R|^2+|\nabla_qG^R|^2\le C\,\mathfrak S$ for $1\le j\le J$;
4. the pair functions $D^\alpha G_l(c-R-y)$ converge uniformly for $|y|\le L$ as $l\to\infty$, for every $\alpha$ (Lemma 10.7).

Consequently, for each coefficient $T$ among the components of $T_j$ ($1\le j\le J$), $E^R$, $G^R$, and for each $\mathsf K_1$, the function $\gamma_T$ defined above is real, Lipschitz and symmetric under permutations of the spectators, with $|\gamma_T|+|\nabla\gamma_T|\le C(\mathsf K_1)$ everywhere and $\gamma_T=T$ on $\mathcal G_{\mathsf K_1}$.

*Proof.* Apply Lemma 7.3(4) with $\sigma_1=4\sigma$, on configurations with every spectator at distance at least $4\sigma$ from $c$ and $R$. Its observation radius is that of $\mathfrak M=\mathfrak M_o$, namely $r_o=o+\rho_{\rm sm}$, with $\rho_{\rm sm}$ the width of the smear fixed in §10.1, and it requires $r_o+\rho_{\rm sm}=o+2\rho_{\rm sm}\le\sigma_1/2=2\sigma$, which holds by the choice of $o$ and $\rho_{\rm sm}$ in §10.1. Finally $|x|,|y|\le L\le o/2\le r_o/2$. For $1\le|\alpha|\le J+1$ it gives $|\partial^\alpha_xP_c(c+x)|+|\partial^\alpha_yP_R(R+y)|\le C\mathfrak M\le C\mathsf K_1$ on $\mathcal G'_{\mathsf K_1}$, and $\sum_i\big(|\nabla_{q_i}\partial^\alpha_xP_c(c+x)|^2+|\nabla_{q_i}\partial^\alpha_yP_R(R+y)|^2\big)\le C\mathfrak S$. At $x=0$, $y=0$ these are items 1 and 3. Item 2 is Taylor's theorem in $x$ (resp. $y$) with the bound on $D^{J+1}P_c$ (resp. $D^3P_R$) on the ball of radius $L$; the pair part of $W_y$ is $w(y)$. Item 4 is Lemma 10.7(ii). For the last statement: $\varphi'$ is a $1$-Lipschitz function of the configuration that vanishes when every spectator is beyond $8\sigma$ and is at least $4\sigma$ when some spectator is within $4\sigma$. All factors of $\gamma_T$ are symmetric under permutations of the spectators. Then $\gamma_T=T$ on $\mathcal G_{\mathsf K_1}$, $\gamma_T$ vanishes outside $\mathcal G'_{2\mathsf K_1}$, and items 1 and 3 with $|\nabla\mathfrak S|+|\nabla\mathfrak M|\le C\mathfrak S^{1/2}$ give the bounds on $\gamma_T$. $\square$

Lean: `theoremJ_tagMultiplier_holds` (TheoremJTagMultiplierHolds), which proves that on the region where the sharp two-hole symbol equals one and the count and field symbols are at most $\mathsf K_1$ the one-tag increments are $C^{j+1}$ with bounded derivatives on a ball, and that each Taylor coefficient at a centre is a bounded multiple of a symmetric multiplier with bounded gradient; `theoremJ_pairDeriv_bounded_of_m6` (TheoremJPairDerivBridge) for $|D^iG_l(w)|\le C|w|^{-i-1}$; `normingExteriorForm_multiplier` (NormingFormMultiplier) for Lemma 10.9.

**Lemma 10.11 (trace moments).** For $d\le m$ and every component $a$,
$$
\|J_\sigma V_{d,a}(0)\|_{\mathcal Q}+\|\mathfrak S\,J_{16\sigma}V_{d,a}(0)\|_K+\|\mathfrak M\,J_{16\sigma}V_{d,a}(0)\|_K\le C .
$$

*Proof.* By §10.1, $J_\sigma V_d(0)=(J_\sigma U_d)(0,0)$ and $J_{16\sigma}V_d(0)=(J_{16\sigma}U_d)(0,0)$, values of continuous representatives. By [RECV] (R1) the $\mathcal Q$-valued column $V^\sharp$, with $\iota V^\sharp=J_\sigma U_d$ on the chart, is bounded in $H_X^{d+3}H_y^2(\mathcal Q)$, and $H^{a}(\mathbb R^{n};H^b(\mathbb R^3;\mathcal H))$ embeds into bounded continuous functions for $a>n/2$, $b>3/2$; here $a=d+3>n_d/2=d+\tfrac32$. So $J_\sigma V_d(0)=\iota V^\sharp(0,0)$ (continuous functions that agree almost everywhere agree everywhere, as in the proof of Lemma 9.7), with $\|V^\sharp(0,0)\|_{\mathcal Q}\le C$. For the weighted terms apply [LIFT] at width $8\sigma$, whose mask is $J_{16\sigma}$, with the weights $\mathfrak S$ and $\mathfrak M$: $J_{16\sigma}\mathfrak SU_d$ is bounded in $H_X^{d+3}H_y^2(K)$, hence has a bounded continuous representative. For fixed $l$, $\mathfrak S$ is a bounded multiplication, so this representative and $\mathfrak S(J_{16\sigma}U_d)$ are continuous and agree almost everywhere, hence everywhere; at $(0,0)$ this gives $\|\mathfrak SJ_{16\sigma}V_d(0)\|\le C$. The same holds for $\mathfrak M$. $\square$

Lean: the moments are read inside `late_detector` (LateDetectorLocal3), from `twoHole_base_mass_cap` (TwoHoleTailMomentBridge) and `smear_moving_mass` (SmearMoving).

**Lemma 10.12 (smoothing operators).** Let $\mathsf G=A^{-1}$, in the sense fixed above: $\mathsf G=A^{-1}P_{\rm ext}$ on $K$. For $h\in K$, $\mathsf Gh\in D(A)$ and $q[\xi,\mathsf Gh]=\langle\xi,h\rangle$ for $\xi\in\mathcal Q$; taking $\xi=\mathsf Gk$ shows that $\mathsf G$ is self-adjoint, and taking $\xi=\mathsf Gh$ gives $q[\mathsf Gh]=\langle h,\mathsf Gh\rangle$, so $0\le\mathsf G\le1$ by (F1) (it is $\iota\iota^*$, with $\iota^*$ the Hilbert adjoint of the inclusion $\iota:\mathcal Q\to K$). Its kernel is $K_{\rm ext}^\perp$ and its range is $D(A)$. Fix $\varrho\ge0$ even, smooth, supported in $(-1,1)$, with $\int\varrho=1$, and put $f(t)=\int\varrho(a)\cos(at)\,da$, a Schwartz function with $f(0)=1$. For $\tau>0$ let $F_\tau(\lambda)=f(\tau/\sqrt\lambda)$ for $0<\lambda\le1$, $F_\tau(0)=0$, and $T_\tau=F_\tau(\mathsf G)$ (continuous functional calculus [Reed–Simon, *Methods of Modern Mathematical Physics I*, Theorem VII.1]). Since $F_\tau(0)=0$, $T_\tau$ vanishes on $K_{\rm ext}^\perp$ and maps $K$ into $K_{\rm ext}$.

(a) For $v\in K$: $T_\tau v\in D(A)$, $AT_\tau v\in D(A)$, and $\|T_\tau v\|_{\mathcal Q}+\|AT_\tau v\|+\|AT_\tau v\|_{\mathcal Q}\le C(\tau)\|v\|$. For $w\in\mathcal Q$: $\|(1-T_\tau)w\|\le\tau\,q[w]^{1/2}$.

(b) Let $\varphi$ be a real, bounded, Lipschitz function of the configuration, symmetric under permutations of the spectators, with $|\nabla\varphi|\le1$ almost everywhere, and let $E$, $F$ be sets of configurations, symmetric under permutations, with $\varphi=0$ on $E$ and $\varphi\ge d$ on $F$. If $\tau\le\sqrt2\,d$, then $\mathbf 1_FT_\tau\mathbf 1_E=0$ and $\mathbf 1_FAT_\tau\mathbf 1_E=0$.

*Proof.* (a) Since $f$ is Schwartz, $\sup_{0<\lambda\le1}|F_\tau(\lambda)|\lambda^{-p}=\sup_{t\ge1}t^{2p}|f(\tau t)|\le C_p\tau^{-2p}$ for every $p\ge0$, so $F_\tau$ is continuous on $[0,1]$ and $F_\tau/\lambda^p$ extends continuously by $0$. Hence $T_\tau v=\mathsf G h_1$ with $h_1=(F_\tau/\lambda)(\mathsf G)v$, so $T_\tau v\in D(A)$; and $h_1\in K_{\rm ext}$, because $F_\tau/\lambda$ vanishes at $0$, so $AT_\tau v=h_1=\mathsf Gh_2$ with $h_2=(F_\tau/\lambda^2)(\mathsf G)v$. For $w=\mathsf Gh$ one has $q[w]=\langle h,\mathsf Gh\rangle=\|\mathsf G^{1/2}h\|^2$, as above; this gives $q[T_\tau v]=\|(F_\tau/\lambda^{1/2})(\mathsf G)v\|^2$ and $q[AT_\tau v]=\|(F_\tau/\lambda^{3/2})(\mathsf G)v\|^2$, both at most $C(\tau)\|v\|^2$. For the approximation, $|1-f(t)|\le\int\varrho(a)\min(a^2t^2/2,2)\,da\le\min(t^2/2,2)\le t$, so $\sup_\lambda|1-F_\tau(\lambda)|\lambda^{1/2}\le\tau$. For $w=\mathsf Gh$, $(1-T_\tau)w=\big((1-F_\tau)\lambda^{1/2}\big)(\mathsf G)\,\mathsf G^{1/2}h$, so $\|(1-T_\tau)w\|\le\tau q[w]^{1/2}$; the range of $\mathsf G$ is $D(A)$, which is dense in $\mathcal Q$ for the form norm, and both sides are continuous in that norm.

(b) The indicators $\mathbf 1_E$, $\mathbf 1_F$ and the multipliers $e^{\pm\alpha\varphi}$ are symmetric, so they act on $K$. *Weighted resolvent.* For $\kappa>0$ let $\mathsf G_\kappa=(A+\kappa^2)^{-1}$, in the sense fixed above. For $k\in K$ put $z=\mathsf G_\kappa e^{-\alpha\varphi}k\in\mathcal Q$ and $u=e^{\alpha\varphi}z\in\mathcal Q$ (F2). Testing the variational equation $q[\xi,z]+\kappa^2\langle\xi,z\rangle=\langle\xi,e^{-\alpha\varphi}k\rangle$ ($\xi\in\mathcal Q$) with $\xi=e^{\alpha\varphi}u$ and taking real parts, (10.4) and (F1) give $(1+\kappa^2-\alpha^2/2)\|u\|^2\le\|u\|\|k\|$. With $\alpha=\sqrt2\kappa$, $\|e^{\alpha\varphi}\mathsf G_\kappa e^{-\alpha\varphi}\|\le1$, hence $\|\mathbf 1_F\mathsf G_\kappa\mathbf 1_E\|\le e^{-\sqrt2\kappa d}$.

*Laplace support.* If $g$ is bounded and continuous on $[0,\infty)$ and $|\int_0^\infty e^{-\kappa a}g(a)\,da|\le C e^{-D\kappa}$ for all large real $\kappa$, then $g=0$ on $[0,D]$. Indeed, $H(z)=\int_0^De^{z(D-a)}g(a)\,da$ is entire, bounded on $\operatorname{Re}z\le0$, of exponential type, and bounded on the positive real axis, because $H(\kappa)=e^{\kappa D}\big(\int_0^\infty-\int_D^\infty\big)e^{-\kappa a}g\,da$ and the second part is at most $\|g\|_\infty/\kappa$. The Phragmén–Lindelöf principle in the two quadrants of the right half-plane [Conway, *Functions of One Complex Variable I*, §VI.4] makes $H$ bounded on $\mathbb C$, so $H$ is constant by Liouville's theorem; $H(-t)\to0$ as $t\to+\infty$, so $H=0$. Then $\int_0^D(D-a)^ng(a)\,da=H^{(n)}(0)=0$ for all $n$, and $g=0$ on $[0,D]$ by the Weierstrass approximation theorem.

*Propagation.* Let $S_a(\lambda)=\sqrt\lambda\,\sin(a/\sqrt\lambda)$, $S_a(0)=0$; then $|S_a|\le1$, $\|S_a-S_b\|_\infty\le|a-b|$, $S_{-a}=-S_a$, and $\int_0^\infty e^{-\kappa a}S_a(\lambda)\,da=\lambda/(1+\kappa^2\lambda)$. The map $a\mapsto S_a(\mathsf G)$ is norm continuous, so the functional calculus commutes with the integral and $\int_0^\infty e^{-\kappa a}S_a(\mathsf G)\,da=\mathsf G(1+\kappa^2\mathsf G)^{-1}=\mathsf G_\kappa$ (both sides vanish on $K_{\rm ext}^\perp$ and equal $(A+\kappa^2)^{-1}$ on $K_{\rm ext}$). For $u,k\in K$ the function $g(a)=\langle\mathbf 1_Fu,S_a(\mathsf G)\mathbf 1_Ek\rangle$ is bounded, continuous and odd, and its Laplace transform is $O(e^{-\sqrt2\kappa d})$; so $g=0$ on $[-\sqrt2d,\sqrt2d]$. Integration by parts in $a$ gives
$$
F_\tau=-\tau^{-1}\int\varrho'(a)\,S_{a\tau}\,da,\qquad F_\tau/\lambda=\tau^{-3}\int\varrho'''(a)\,S_{a\tau}\,da .
$$
On the support of $\varrho$, $|a\tau|<\tau\le\sqrt2d$, so $\mathbf 1_FT_\tau\mathbf 1_E=0$ and $\mathbf 1_F(F_\tau/\lambda)(\mathsf G)\mathbf 1_E=\mathbf 1_FAT_\tau\mathbf 1_E=0$. $\square$

Lean: `formResolvent_weak` and the resolvent of a closed form (FormResolvent), `normingShiftedResolvent_weight` and `normingShiftedResolvent_offDiagonal` (NormingResolventWeight), `laplace_support_eq_zero` (LaplaceSupport), `normingSineOperator_vanish` (NormingSinePropagation).

**Proposition 10.13 (norming test).** There are $\mathsf K_1$ and, for every $l$ along the subsequence, a vector $\Xi\in D(A)$ with $A\Xi\in\mathcal Q$ such that, with constants independent of $l$:
1. $\|\Xi\|_{\mathcal Q}+\|A\Xi\|_K+\|A\Xi\|_{\mathcal Q}\le C$;
2. $\Xi$ and $A\Xi$ vanish outside $\mathcal G_{\mathsf K_1}$; in particular they are tests;
3. $\operatorname{Re}\langle\Xi,w_i\rangle\ge\varepsilon^2/2$.

*Proof.* *Barrier.* Put $\Psi=(\mathfrak S^2+\mathfrak M^2)^{1/4}$. Since $\mathfrak S,\mathfrak M\le\Psi^2$ and $|\nabla\mathfrak S|+|\nabla\mathfrak M|\le C\mathfrak S^{1/2}\le C\Psi$, $|\nabla\Psi|\le(\mathfrak S|\nabla\mathfrak S|+\mathfrak M|\nabla\mathfrak M|)/(2\Psi^3)\le C_\Psi$. For a level $\mathsf K\ge1$ let $g_{\mathsf K}=\chi(\Psi^4/\mathsf K^2)$ with $\chi$ as in Lemma 10.10, a symmetric function with values in $[0,1]$. Then $1-g_{\mathsf K}\le(\mathfrak S^2+\mathfrak M^2)/\mathsf K^2$ and $g_{\mathsf K}=0$ where $\Psi^4>2\mathsf K^2$.

*The vector.* Put $d=8\sigma$, $\Psi_0=(2\mathsf K^2)^{1/4}$, $v=g_{\mathsf K}J_{32\sigma}w_i\in K$, and $\Xi=T_\tau v$ with $\tau\le\sqrt2d$ fixed below. Let $\theta$ be a one-body function with $|\nabla\theta|\le1$, $\theta(z)=\min\big(d,(32\sigma-\operatorname{dist}(z,\{c,R\}))_+\big)$, and $\varphi_{\rm geo}=(\sum_k\theta(q_k)^2)^{1/2}$, which is $1$-Lipschitz in the configuration. Let
$$
\varphi=\min\Big(d,\ \max\big(\varphi_{\rm geo},\ (\Psi-\Psi_0)_+/C_\Psi\big)\Big),
$$
bounded, $1$-Lipschitz and symmetric under permutations of the spectators. On the support of $v$ every spectator is beyond $32\sigma$ and $\Psi\le\Psi_0$, so $\varphi=0$. Where $\varphi<d$, every spectator is beyond $32\sigma-d=24\sigma$, and $\Psi<\Psi_0+C_\Psi d$, so $\mathfrak S,\mathfrak M\le \mathsf K_1:=(\Psi_0+C_\Psi d)^2$. Lemma 10.12(b) with the symmetric sets $E=\{\varphi=0\}$, $F=\{\varphi\ge d\}$ gives item 2, because $v=\mathbf 1_Ev$. Lemma 10.12(a), with $\|v\|\le\|J_{32\sigma}w_i\|\le C$ (Lemma 10.11), gives item 1, with a constant depending on $\tau$.

*Norming.* Let $\theta_*(z)=\min\big(8\sigma,(16\sigma-\operatorname{dist}(z,\{c,R\}))_+\big)$, $\varphi_*=(\sum_k\theta_*(q_k)^2)^{1/2}$ and $g=\chi(\varphi_*/4\sigma)$; then $|g|\le1$, $|\nabla g|\le C/\sigma$, and $g=1$ when every spectator is beyond $16\sigma$. Put $u=g\,J_\sigma w_i$. Since $gJ_\sigma=1$ on the support of $\Xi$, $\langle\Xi,w_i\rangle=\langle\Xi,u\rangle$. The vector $w_i$ is a combination, with coefficients bounded uniformly in $l$ (Lemma 10.7), of the components of $V_m(0)$; by Lemmas 10.9 and 10.11, $u\in\mathcal Q$ with $q[u]\le C$. Since $T_\tau$ is self-adjoint, $\langle\Xi,u\rangle=\langle v,u\rangle-\langle v,(1-T_\tau)u\rangle$, and the second term is at most $C\tau$ by Lemma 10.12(a). For the first, $gJ_\sigma=1$ on the support of $J_{32\sigma}$, and $J_{32\sigma}\le J_{16\sigma}^2$, so
$$
\langle v,u\rangle=\int g_{\mathsf K}J_{32\sigma}|w_i|^2\ge\|J_{32\sigma}w_i\|^2-\mathsf K^{-2}\big(\|\mathfrak SJ_{16\sigma}w_i\|^2+\|\mathfrak MJ_{16\sigma}w_i\|^2\big)\ge\varepsilon^2-C\mathsf K^{-2},
$$
by Corollary 10.8 and Lemma 10.11 (the integral is over the configuration with the spin and ensemble labels summed). Choose $\mathsf K$ with $C\mathsf K^{-2}\le\varepsilon^2/4$, then $\tau\le\sqrt2d$ with $C\tau\le\varepsilon^2/4$. $\square$

All of $\mathsf K$, $\tau$, $\mathsf K_1$ are fixed here, before $l$.

Lean: `exists_physical_normingTest_late` (TheoremJNormingLate), with `retained_norming` (ShortNorm).

**Lemma 10.14 (form pairing).** Let $\Xi$ be as in Proposition 10.13. For every $f$ with $J_\sigma f\in\mathcal Q$, $q[\Xi,f]=\langle A\Xi,f\rangle$.

*Proof.* $q[\Xi,f]=q[\Xi,J_\sigma f]=\langle A\Xi,J_\sigma f\rangle=\langle A\Xi,f\rangle$, because $J_\sigma=1$ on the support of $A\Xi$. $\square$

Lean: no separate statement; the Lean treats the form term through `projected_parts` (ShortParts).

**Lemma 10.15 (form traces vanish).** Let $d\le k$, let $\Theta=\Theta_l$ be tests with $q[\Theta]\le C$ that vanish outside $\mathcal G_{\mathsf K_2}$ for some fixed $\mathsf K_2$, and let $\phi\in C_c^\infty(B(0,L))$. Then $\int\phi(y)\,q[\Theta,J_\sigma V_d(y)]\,dy\to0$ as $l\to\infty$.

*Proof.* Fix $h\le4\sqrt2\sigma$ and split $\Theta=T_h\Theta+(1-T_h)\Theta$. Let $\theta''(z)=\min\big(4\sigma,(8\sigma-\operatorname{dist}(z,\{c,R\}))_+\big)$, $\varphi''_{\rm geo}=(\sum_k\theta''(q_k)^2)^{1/2}$, $\Psi_2=(2\mathsf K_2^2)^{1/4}$ and $\varphi=\min\big(4\sigma,\max(\varphi''_{\rm geo},(\Psi-\Psi_2)_+/C_\Psi)\big)$. Then $\varphi=0$ on the support of $\Theta$, and where $\varphi<4\sigma$ the configuration lies in $\mathcal G'_{\mathsf K_3}$, $\mathsf K_3=(\Psi_2+4C_\Psi\sigma)^2$. By Lemma 10.12(b), $T_h\Theta$ and $(1-T_h)\Theta$ vanish outside $\mathcal G'_{\mathsf K_3}$; they are interior tests, and $W_y$ is bounded by $C(\mathsf K_3)$ on their supports (Lemma 10.10).

For $\xi=T_h\Theta\in D(A)$: $q[\xi,J_\sigma V_d(y)]=\langle AT_h\Theta,J_\sigma V_d(y)\rangle$, which is at most $C(h)\sup_y\|J_\sigma V_d(y)\|\to0$ by Lemma 10.12(a) and Corollary 10.6.

For $\xi=(1-T_h)\Theta$ write
$$
q[\xi,J_\sigma V_d(y)]=\mathfrak a_y[\xi,J_\sigma V_d(y)]-\langle W_y\xi,V_d(y)\rangle+C_*\langle\xi,V_d(y)\rangle,
$$
where $\mathfrak a_y$ is the unshifted form of $A(0,y)$ (as in [RECV]) and $q$ includes the shift $C_*$; this holds because $A(0,y)=A(0,0)+W_y$ and $W_y$ is a bounded multiplication on the support of $\xi$. By the trace equation [RECV] (R2), tested with $\xi$ and $\phi$,
$$
\int\phi\,\mathfrak a_y[\xi,J_\sigma V_d]\,dy=\int\phi\Big(\langle\xi,k_d\rangle+\tfrac12\kappa_d^2\langle\xi,V_d\rangle\Big)dy-\int\Big(-\tfrac12\Delta\phi-\tfrac{\zeta}{|y|}\phi\Big)\langle\xi,V_d\rangle\,dy ,
$$
which is at most $C_\phi\|\xi\|\le C_\phi h\,q[\Theta]^{1/2}$ by the bounds of (R1)–(R2) and Lemma 10.12(a). The terms $\int\phi\langle W_y\xi,V_d\rangle$ and $C_*\int\phi\langle\xi,V_d\rangle$ are at most $C_\phi C(\mathsf K_3)\|\xi\|$ as well, by the uniform bound on $J_\sigma V_d$ (§10.1). Hence $\limsup_l|\int\phi\,q[\Theta,J_\sigma V_d]|\le C_\phi h$ for every small $h>0$. $\square$

Lean: `aux_probe` (AuxProbe), `aux_energy` (AuxEnergy), `aux_supply` (AuxSupply).

### 10.5 The two-pole equation on the axis

Throughout this subsection $n\ge3$, $N=n+3$, points of $\mathbb R^N$ are $z=(X,y)$ with $X\in\mathbb R^n$, $y\in\mathbb R^3$, $r=|X|$, $s=|y|$, $T=|z|$, and $\mathfrak B=\{T<L\}$. The two-pole operator is
$$
\mathcal L=L_X+L_y,\qquad L_X=-\tfrac12\Delta_X-\frac Zr,\qquad L_y=-\tfrac12\Delta_y-\frac\zeta s .
$$
A function on $\mathfrak B$ is *$X$-radial* if it depends on $X$ only through $r$.

**The tested equation.** For a degree $d$ and a component $a$ let $a_d(X,y)=r^{-d}[F]_{d,a}(r,y)$ be the ungauged lifted mode, so $U_d=e^{\kappa_dr+\zeta s}a_d$, and for a test $\Theta$ put $a_\Theta=\langle\Theta,a_d\rangle$. The ungauged tested lifted equation is Proposition 7.6(a); in the present notation it reads as follows.

**Lemma 10.16 (tested equation).** For every test $\Theta$ that vanishes outside some $\mathcal G'_{\mathsf K'}$ and every $d\le m$, $a_\Theta$ is continuous on $\mathfrak B_L$ ($n=n_d$), $X$-radial, and
$$
\mathcal L a_\Theta=g_\Theta,\qquad g_\Theta=C_*a_\Theta-q[\Theta,a_d]-\langle W_y\Theta,a_d\rangle-\big\langle\Theta,r^{-d}[BF]_{d,a}\big\rangle \tag{10.5}
$$
in $\mathcal D'(\mathfrak B_L)$, with $C_*$ a constant bounded uniformly in $l$; every term of $g_\Theta$ is locally integrable.

Here $\langle\Theta,r^{-d}[BF]_{d,a}\rangle=r^{-d}\int_{S^2}Y_{d,a}(\omega)\langle B(r\omega,y)\Theta,F(r\omega,y)\rangle\,d\omega$, $B$ being a real multiplication, bounded on the support of $\Theta$ by Lemma 10.10.

*Proof.* $\Theta\in\mathcal Q$ is $H^1$ in the spectators, and since it vanishes unless every spectator is beyond $8\sigma$, $J_{\sigma/16}\Theta=\Theta$ and $J_\sigma\Theta=\Theta$. Proposition 7.6(a) at width $\sigma/16$, in its shifted form, gives $\mathcal La_\Theta=C_*a_\Theta-q_{0,y}[\Theta,J_\sigma a_d]-\langle\Theta,r^{-d}[BF]_{d,a}\rangle$ in $\mathcal D'(\mathfrak B_L)$, with $C_*=C_{\sigma/16}$, every term locally integrable; the mask $J_\sigma$ may be used by Proposition 7.2(7). Since $W_y$ is a real multiplication, bounded on the support of $\Theta$ by Lemma 10.10, $q_{0,y}[\Theta,f]=q[\Theta,f]+\langle W_y\Theta,f\rangle$, which is (10.5). Continuity is (R1) and the embedding used in Lemma 10.11, and $a_\Theta$ is $X$-radial by construction. $\square$

Lean: `testedEquation_instance` (TheoremJTestedEquation).

**Projections.** For $\ell\ge0$ let $\Pi_\ell$ be the projection onto $y$-angular degree $\ell$ on each sphere $|y|=s$:
$$
\Pi_\ell f(X,s\omega)=\sum_{b}Y_{\ell,b}(\omega)\int_{S^2}Y_{\ell,b}(\omega')f(X,s\omega')\,d\omega' .
$$
Equivalently $\Pi_\ell f(X,y)=(2\ell+1)\int_{SO(3)}\chi_\ell(g)f(X,g^{-1}y)\,dg$, with $\chi_\ell$ the character of the irreducible representation of degree $\ell$ and $dg$ the Haar probability measure.

**Lemma 10.17 (projections).**
1. $\Pi_\ell$ maps $C_c^\infty(\mathfrak B)$ into itself, is symmetric for the $L^2$ pairing, and commutes with $\Delta_X$, $\Delta_y$ and with multiplication by functions of $(r,s)$. Hence $\mathcal L u=g$ in $\mathcal D'(\mathfrak B)$ implies $\mathcal L\Pi_\ell u=\Pi_\ell g$.
2. $\sup_{|y|=s}|\Pi_1f(X,y)|\le\tfrac32\sup_{|y|=s}|f(X,y)|$. If $f$ is even in $y$, $\Pi_1f=0$; $\Pi_1f$ is odd in $y$.
3. For $f\in H^2(B(0,L))$ (values in $\mathbb C$) and $|y|=s<L$: $|\Pi_1f(y)|\le C s^{1/2}\|f\|_{H^2}$.
4. Let $\mathcal H$ be a Hilbert space and $\lambda\in H^{n/2+3/2}(\mathbb R^n;\mathcal H)$ radial. Then $\|\lambda(X)-\lambda(0)\|\le C|X|^{3/2}\|\lambda\|_{H^{n/2+3/2}}$, and $\|\lambda(X)-\lambda(0)\|=o(|X|^{3/2})$ as $X\to0$.

*Proof.* 1. The integral over $SO(3)$ of a smooth compactly supported function composed with rotations is smooth and supported in the rotation hull of the support, which lies in $\mathfrak B$. Symmetry follows from $\chi_\ell(g^{-1})=\chi_\ell(g)$ and invariance of $dy$; the commutation from rotation invariance of $\Delta_y$, $s$ and $r$. For the equation: $\langle\Pi_\ell u,\mathcal L\phi\rangle=\langle u,\mathcal L\Pi_\ell\phi\rangle=\langle g,\Pi_\ell\phi\rangle=\langle\Pi_\ell g,\phi\rangle$.
2. $\Pi_1f(X,s\omega)=\frac3{4\pi}\int_{S^2}(\omega\cdot\omega')f(X,s\omega')\,d\omega'$ and $\int_{S^2}|\omega\cdot\omega'|\,d\omega'=2\pi$. Parity is clear.
3. $\Pi_1$ annihilates constants, so $\Pi_1f=\Pi_1(f-f(0))$; Morrey's inequality gives $|f(y)-f(0)|\le Cs^{1/2}\|f\|_{H^2}$ in dimension three; then use item 2.
4. With $\hat\lambda$ the Fourier transform, $\lambda(X)-\lambda(0)=(2\pi)^{-n}\int\hat\lambda(\xi)(e^{iX\cdot\xi}-1)\,d\xi$, and $\hat\lambda$ is radial, hence even, so we may subtract $iX\cdot\xi$ on $\{|\xi|<M\}$, $M=1/|X|$. Then $|e^{iX\cdot\xi}-1-iX\cdot\xi|\le|X|^2|\xi|^2/2$ on $\{|\xi|<M\}$ and $|e^{iX\cdot\xi}-1|\le2$ outside. With $w(\xi)=|\xi|^{n+3}$ and $\epsilon(M_0)^2=\int_{|\xi|>M_0}w\|\hat\lambda\|^2$, Cauchy–Schwarz gives $\int_{|\xi|>M}\|\hat\lambda\|\le C\epsilon(M)M^{-3/2}$ and, for $M_0<M$, $|X|^2\int_{|\xi|<M}|\xi|^2\|\hat\lambda\|\le C(M_0)|X|^2+C\epsilon(M_0)|X|^{2}M^{1/2}$, because $\int_{|\xi|<M}|\xi|^{4-n-3}d\xi=CM$. Since $\epsilon(M_0)\le C\|\lambda\|_{H^{n/2+3/2}}$ and $\epsilon(M_0)\to0$ as $M_0\to\infty$, both claims follow. $\square$

Lean: `pi1_weakPoisson` (Pi1WeakPoisson), `chartPi1_norm_le` (TheoremJPi1Basic), `radial_pointValue_rep` (TheoremJRadialPointValue).

**Proposition 10.18 (axis lemma).** Let $u\in C(\mathfrak B)$ be $X$-radial, and suppose $-\tfrac12\Delta u=f$ in $\mathcal D'(\mathfrak B)$ with $f\in L^1_{\rm loc}(\mathfrak B)$.

(a) *Noncritical case.* Suppose $|f|\le C\,T^q(r^{-1}+s^{-1})+C\,T^p$ a.e., and $|u(0,y)|\le Cs^b$, where $0<b\le\min(q+1,p+2)$ and $b\notin\mathbb Z$. Then $|u|\le C'T^b$ near $0$.

(b) *Critical case.* Let $\ell\ge2$ be even. Suppose $u$ is odd in $y$, $|f|\le C\,T^q(r^{-1}+s^{-1})+\omega(T)\,T^{\ell-2}$ a.e. with $q>\ell-1$ and $\omega(t)\to0$ as $t\to0$, and $|u(0,y)|\le Cs^\ell$. Then $u=o(T^\ell)$.

In applications $f=(Z/r+\zeta/s)u+g$ for $\mathcal Lu=g$; a bound $|u|\le CT^{q_0}$ and $|g|\le CT^p+CT^h(r^{-1}+s^{-1})$ give the hypothesis with $q=\min(q_0,h)$.

*Proof.* *Two integrals.* For $A_t=\{t/2<|w|<t\}$, scaling and local integrability of $|w_X|^{-1}$ and $|w_y|^{-1}$ in $\mathbb R^N$ give
$$
\int_{A_t}|f|\le C\,t^N\big(t^{q-1}+t^p\big)\quad\text{in (a)},\qquad \int_{A_t}|f|\le C\,t^N\big(t^{q-1}+\omega^*(t)t^{\ell-2}\big)\quad\text{in (b)}, \tag{10.6}
$$
with $\omega^*(t)=\sup_{t'\le t}\omega(t')$. Next, for every $z$ and $\varrho>0$,
$$
\int_{B(z,\varrho)}|z-w|^{2-N}\big(|w_X|^{-1}+|w_y|^{-1}\big)\,dw\le C\varrho. \tag{10.7}
$$
By scaling it suffices to take $\varrho=1$. For the $y$-pole, integrating $|z-w|^{2-N}$ first over all $w_X\in\mathbb R^n$ gives $C|z_y-w_y|^{-1}$ (since $N-2>n$), and $\int_{|w_y-z_y|<1}|z_y-w_y|^{-1}|w_y|^{-1}dw_y\le C$ uniformly in $z_y$ by Hölder's inequality, since $|\cdot|^{-1}$ has uniformly bounded $L^{5/3}$ and $L^{5/2}$ norms on balls of radius one in $\mathbb R^3$. For the $X$-pole, integrating first over all $w_y\in\mathbb R^3$ gives $C|z_X-w_X|^{2-n}$ (since $N-2>3$), and $\int_{|w_X-z_X|<1}|z_X-w_X|^{2-n}|w_X|^{-1}dw_X\le C$ by Hölder's inequality with exponents $p_1<n/(n-2)$, $p_2<n$, $1/p_1+1/p_2=1$.

*Representation.* Let $\Gamma(z)=c_N|z|^{2-N}$ be the fundamental solution of $-\tfrac12\Delta$ and $u_N=\Gamma*(f\mathbf 1_{\mathfrak B'})$ for a smaller ball $\mathfrak B'$. Then $u-u_N$ is harmonic in $\mathfrak B'$ (Weyl's lemma), hence smooth. For $|w|>|z|$, $\Gamma(z-w)=\sum_{j<J}\mathcal T_j(z,w)+\mathcal R_J(z,w)$, where $\mathcal T_j$ is a harmonic polynomial of degree $j$ in $z$ with $|\mathcal T_j|\le C|z|^j|w|^{2-N-j}$, $\mathcal T_j(z,-w)=(-1)^j\mathcal T_j(z,w)$, and $|\mathcal R_J|\le C|z|^J|w|^{2-N-J}$ for $|w|\ge2|z|$.

*(a).* Fix $|z|=T$ small and $J=\lceil b\rceil>b$. For $j<b$ the moment $\int_{\mathfrak B'}\mathcal T_j(z,w)f(w)\,dw$ converges, because by (10.6) the annulus $A_t$ contributes at most $C|z|^j(t^{q+1-j}+t^{p+2-j})$ and $j<b\le\min(q+1,p+2)$; it is a harmonic polynomial of degree $j$ in $z$. Write
$$
u_N(z)=\sum_{j<b}\int_{\mathfrak B'}\mathcal T_jf-\sum_{j<b}\int_{|w|<2T}\mathcal T_jf+\int_{|w|<2T}\Gamma(z-w)f(w)\,dw+\int_{|w|\ge2T}\mathcal R_J(z,w)f(w)\,dw .
$$
Summing (10.6) over dyadic annuli: the second term is at most $C\sum_jT^j\sum_{t\le2T}(t^{q+1-j}+t^{p+2-j})\le CT^b$; the last is at most $CT^J\sum_{t\ge2T}(t^{q+1-J}+t^{p+2-J})\le CT^b$ (if an exponent is positive the sum is bounded and $T^J\le T^b$; if it is zero the sum is at most $C\log(2/T)$ and $T^J\log(2/T)\le CT^b$, as $J>b$). In the third, the part $|w|<T/2$ is at most $CT^{2-N}\int_{|w|<T/2}|f|\le C(T^{q+1}+T^{p+2})$, and the part $T/2\le|w|<2T$ lies in $B(z,3T)$, where $|f|\le CT^q(|w_X|^{-1}+|w_y|^{-1})+CT^p$, so by (10.7) it is at most $C(T^{q+1}+T^{p+2})$. Adding the Taylor polynomial of degree $<b$ of the smooth function $u-u_N$, we get $u=H+O(T^b)$ with $H$ a harmonic polynomial of degree $<b$. Averaging over rotations of $X$ preserves all of this, so $H$ may be taken $X$-radial. An $X$-radial polynomial is a polynomial in $r^2$, $H=\sum_ir^{2i}p_i(y)$, and $\Delta H=0$ means $2(i+1)(2i+n)p_{i+1}=-\Delta_yp_i$; so $H$ is determined by $p_0=H(0,\cdot)$. Moreover $H(0,y)=u(0,y)+O(s^b)=O(s^b)$, and a polynomial of degree $<b$ that is $O(s^b)$ vanishes. So $p_0=0$, $H=0$ and $u=O(T^b)$.

*(b).* The moments of degree $j\le\ell-1$ converge as before, with inner tails $O(T^{q+1})+o(T^\ell)$, since $\sum_{t\le2T}\omega^*(t)t^{\ell-j}\le C\omega^*(2T)T^{\ell-j}$. The moment of degree $\ell$ vanishes annulus by annulus: $f$ is odd under $w\mapsto-w$ (it is odd in $y$ and $X$-radial) and $\mathcal T_\ell(z,\cdot)$ is even. With $J=\ell+1$ the outer remainder is at most
$$
CT^{\ell+1}\sum_{2T\le t\le L}\big(t^{q-\ell}+\omega^*(t)t^{-1}\big)\le C\,T^{\min(q,\ell)+1}\log(2/T)+C\,T^{\ell+1}\Big(\frac{\omega^*(\sqrt T)}{T}+\frac{1}{\sqrt T}\Big)=o(T^\ell),
$$
splitting the sum of $\omega^*(t)t^{-1}$ at $t=\sqrt T$; the sum of $t^{q-\ell}$ is at most $CT^{q-\ell}$, $C\log(2/T)$ or $C$ according as $q<\ell$, $q=\ell$ or $q>\ell$, and $\min(q,\ell)+1>\ell$. The inner and middle terms are $O(T^{q+1})+o(T^\ell)$ as in (a). Hence $u=H+o(T^\ell)$ with $H$ an $X$-radial harmonic polynomial of degree $\le\ell$. Replacing $H$ by its odd part in $y$, which for an $X$-radial polynomial is its part odd under $z\mapsto-z$, $H$ has only homogeneous parts of odd degree, hence degree $\le\ell-1$. Then $H(0,y)=O(s^\ell)$ forces $H(0,\cdot)=0$, so $H=0$. $\square$

Lean: `physical_noncritical` and `physical_critical` (AxisBootstrapPhysicalExpansion); `critical_axial_trace_forces_zero` (AxialTrace).

### 10.6 Limits on the chart, and the preliminary estimate

**The tests used.** Fix the norming test $\Xi$ of Proposition 10.13. From here on $J=m+2$ in Lemma 10.10, with the threshold $\mathsf K_1$ of Proposition 10.13, and for each coefficient $T$ among the components of $T_j$ ($1\le j\le J$), $E^R$ and $G^R$ we fix the function $\gamma_T$ of Lemma 10.10. Let $\mathcal T$ be the finite list of vectors
$$
\Xi,\quad A\Xi,\quad \gamma_T\,\Xi\ \ (T\ \text{a component of}\ T_j\ (1\le j\le J),\ E^R\ \text{or}\ G^R).
$$
Since $\gamma_T=T$ on $\mathcal G_{\mathsf K_1}$ and $\Xi$ vanishes outside $\mathcal G_{\mathsf K_1}$, $\gamma_T\Xi=T\Xi$. Every $\Theta\in\mathcal T$ is a test vanishing outside $\mathcal G_{\mathsf K_1}$, with $q[\Theta]\le C$ by Proposition 10.13 and Lemma 10.9.

**Conventions for limits.** For a function $f$ on $\mathfrak B_L$, "$f=O(T^b)$" means $|f|\le CT^b$ near $0$, and "$f=o(T^b)$" means $f/T^b\to0$ as $T\to0$; likewise with $r$ or $s$ in place of $T$, uniformly in the other variable. These statements concern limit functions only.

**Lemma 10.19 (limits).** Let $\mathcal T'$ consist of $\mathcal T$ and the vectors $\gamma_T\Theta$, $\Theta\in\mathcal T$, with $\gamma_T$ as above; it is finite, and its vectors are tests bounded in $K$ that vanish outside $\mathcal G_{\mathsf K_1}$. There is a subsequence along which, for every $d\le m$ and every component, the scalar functions $\langle\Theta,U_d\rangle=\langle\Theta,J_\sigma U_d\rangle$ ($\Theta\in\mathcal T'$) and $q[\Theta,J_\sigma U_d]$ ($\Theta\in\mathcal T$) converge weakly in $H_X^{d+3}H_y^2$ and uniformly on compact subsets of $\mathfrak B_L$, $\langle\Theta,(J_\sigma U_m)(0,\cdot)\rangle$ converges weakly in $H^3_y$, the left side $\mathcal La_\Theta$ of (10.5) converges in $\mathcal D'(\mathfrak B_L)$, and each term of $g_\Theta$ in (10.5), as well as each of the finitely many pieces into which these terms are split in Propositions 10.20 and 10.23, converges weakly-$*$ in $L^\infty(\mathfrak B_L)$. Moreover:
1. the limits are $X$-radial; all relations that are linear in these functions pass to the limit, and $\Pi_1$ commutes with the limits;
2. if a sequence of terms satisfies $|g_l|\le\beta_l$ a.e., with $\beta_l\to\beta$ uniformly on compact subsets of $\mathfrak B_L\setminus\{r=0\}$ and $\beta_l\le\bar\beta\in L^1_{\rm loc}$, then its limit $g$ satisfies $|g|\le\beta$ a.e.

*Proof.* The bounds are $|\langle\Theta,f\rangle|\le\|\Theta\|\|f\|$ and $|q[\Theta,f]|\le q[\Theta]^{1/2}q[f]^{1/2}$ applied to (R1) (derivatives in $X$ and $y$ pass through the pairing). Functions bounded in $H^{a}(\mathbb R^n;H^b(\mathbb R^3))$ with $a>n/2+\alpha$, $b>3/2+\alpha$ are bounded in $C^{0,\alpha}$; here $a-n/2=3/2$ and $b-3/2=1/2$. Weak compactness and the Arzelà–Ascoli theorem give the convergence along a subsequence. Then $\mathcal La_\Theta$ converges in $\mathcal D'$, because $a_\Theta=e^{-\kappa_dr-\zeta s}\langle\Theta,J_\sigma U_d\rangle$ converges locally uniformly and $1/r$, $1/s$ are locally integrable.

The terms of $g_\Theta$ are bounded in $L^\infty(\mathfrak B_L)$ uniformly in $l$. For $C_*a_\Theta$, $q[\Theta,a_d]=e^{-\kappa_dr-\zeta s}q[\Theta,J_\sigma U_d]$ and $\langle W_y\Theta,a_d\rangle$ this follows from the bounds above and $|W_y|\le C$ on the support of $\Theta$ (Lemma 10.10). For the $B$ term we use, before any limit, the splitting of Proposition 10.20(v) (with $d\le m$ there): on the support of $\Theta$, the Taylor term $(e,j)$, $e\le m$, is $r^{j+e-d}$ times a fixed combination of pairings of vectors of $\mathcal T'$, or of $P_j(y)\Theta$, with $J_\sigma a_{e,a'}$, and $j+e-d\ge0$; the remainder $B_{>J}$ on $F_e$ is at most $Cr^{J+1+e-d}\sup\|J_\sigma a_e\|$ with $J+1+e-d\ge3$; and the high part is at most $Cr^{-d}r^{m+1-d}r^{m+1-1/4}\le Cr^{7/4}$ in $H^2_y$ for almost every $r$, by [RECV] (R3) with $\varepsilon=\tfrac14$, which applies on $\mathfrak B_L$ because $L\le r_c/2$ and $L\le s_c$. Each of these pieces is bounded in $L^\infty(\mathfrak B_L)$. Bounded sequences in $L^\infty(\mathfrak B_L)=L^1(\mathfrak B_L)^*$ have weakly-$*$ convergent subsequences, and a diagonal extraction handles the finitely many functions, terms and pieces. Item 2: for $\phi\ge0$ in $C_c^\infty$, $|\int g\phi|=\lim|\int g_l\phi|\le\int\beta\phi$ by dominated convergence. $\square$

Lean: `theoremJ_classA_isBigO`, `theoremJ_pi1_le_of_ball` (TheoremJLimit).

Two uniform facts from (R1) are used repeatedly. With Lemma 10.17(4), applied with $\mathcal H=H^2(B(0,L);K)$, and the relation $(J_\sigma U_d)(0,y)=e^{\zeta s}J_\sigma V_d(y)$ of §10.1,
$$
\|J_\sigma a_d(r,\cdot)\|_{H^2_y(K)}\le C,\qquad \|J_\sigma a_d(r,y)\|_K\le\|J_\sigma V_d(y)\|_K+Cr^{3/2}, \tag{10.8}
$$
uniformly in $l$. Multiplication by $e^{\pm\zeta s}$ is bounded on $H^2(B(0,L))$ (§10.1), so $H^2_y$ statements may be moved freely between gauged and ungauged functions.

**Proposition 10.20 (preliminary estimate).** Let $d\le k$ and $\Theta\in\mathcal T$, and let $a$ be the limit of $a_\Theta=\langle\Theta,a_d\rangle$. Then $a$ is continuous and $X$-radial on $\mathfrak B_L$ with $n=n_d$, $a(0,y)=0$, $\|a(r,\cdot)\|_{H^2_y}=o(r^{3/2})$, $a=O(T^{13/4})$ and $\Pi_1a=o(T^4)$.

*Proof.* (i) $a(0,y)=\lim\langle\Theta,J_\sigma V_d(y)\rangle=0$ by Corollary 10.6.

(ii) The limit $\mu$ of $\langle\Theta,U_d\rangle$ lies in $H^{n_d/2+3/2}(\mathbb R^{n_d};H^2_y)$, is radial in $X$, and $\mu(0,\cdot)=e^{\zeta s}a(0,\cdot)=0$. By Lemma 10.17(4), $\|\mu(r,\cdot)\|_{H^2_y}=o(r^{3/2})$, hence $\|a(r,\cdot)\|_{H^2_y}=o(r^{3/2})$. The same argument, which uses only $\|\Theta\|_K$, applies to the limit of $\langle\Theta',a_e\rangle$ for every $e\le k$ and $\Theta'\in\mathcal T'$.

We bound the four terms of $g_\Theta$ in (10.5), along the sequence, and pass to the limit with Lemma 10.19.

(iii) *Form term.* $\lambda_l=q[\Theta,J_\sigma U_d]$ is bounded in $H_X^{d+3}H_y^2$, and its value on the axis is $e^{\zeta s}q[\Theta,J_\sigma V_d(y)]$. By Lemma 10.15 (with $\mathsf K_2=\mathsf K_1$), $q[\Theta,J_\sigma V_d(\cdot)]\to0$ in $\mathcal D'$; it also converges weakly in $H^2_y$ to $e^{-\zeta s}\lambda(0,\cdot)$. So $\lambda(0,\cdot)=0$, and Lemma 10.17(4) gives $\|\lambda(r,\cdot)\|_{H^2_y}=o(r^{3/2})$. The limit $\ell=e^{-\kappa_dr-\zeta s}\lambda$ of $q[\Theta,a_d]$ is therefore $O(r^{3/2})$, and $\Pi_1\ell=o(r^{3/2})s^{1/2}=o(T^2)$ by Lemma 10.17(3).

(iv) *$W_y$ term.* By Lemma 10.10(2), $|W_y|\le C(\mathsf K_1)s$ on the support of $\Theta$, so by (10.8) $|\langle W_y\Theta,a_d\rangle|\le Cs\big(\sup_y\|J_\sigma V_d(y)\|+Cr^{3/2}\big)$. By Corollary 10.6 and Lemma 10.19(2) the limit is $O(sr^{3/2})=O(T^{5/2})$.

(v) *$B$ term.* Split $F=\sum_{e\le m}F_e+E_{m+1}F$, with $F_e(x,y)=r^e\sum_{a'}a_{e,a'}(r,y)Y_{e,a'}(\omega)$. Split $B=\sum_{j=1}^J\big(T_j+P_j(y)\big)[x^{\otimes j}]+B_{>J}$, where $P_j(y)=\frac1{j!}D^jG_l(c-R-y)$ and, by Lemma 10.10, $|B_{>J}|\le C(\mathsf K_1)r^{J+1}$ on the support of $\Theta$ with $y$-derivatives of order $\le2$ bounded in the same way (the spectator part does not depend on $y$). The degree-$d$ angular part of $x^{\otimes j}Y_{e,a'}(\omega)$ is nonzero only if $j\ge|e-d|$ and $j+e-d$ is even. So the Taylor term $(e,j)$ equals $r^{j+e-d}$ times a combination with fixed coefficients of $\langle\gamma_T\Theta,a_{e,a'}\rangle$ ($T$ a component of $T_j$; $T\Theta=\gamma_T\Theta$ because $\Theta$ vanishes outside $\mathcal G_{\mathsf K_1}$) and of $P_j(y)\langle\Theta,a_{e,a'}\rangle$.
- $e\le k$: the power is $\ge0$ and the pairing is $o(r^{3/2})$ in $H^2_y$ by (ii) (the smooth factor $P_j(y)$ does not change this). The limit is $O(r^{3/2})$, and its $\Pi_1$ is $o(T^2)$.
- $e=m$: $j\ge m-d$ and $j+m-d$ even give power $\ge2(m-d)\ge2$; the pairing is bounded in $H^2_y$ by (10.8). The term is $O(r^2)$ and its $\Pi_1$ is $O(r^2s^{1/2})=o(T^2)$ (Lemma 10.17(3), applied before the limit, then Lemma 10.19(2)).
- The remainder $B_{>J}$ on each $F_e$ is bounded in $H^2_y$ by $Cr^{J+1+e-d}\le Cr^4$.
- The high part: only $B_{\ge m+1-d}=B-\sum_{j\le m-d}(T_j+P_j)[x^{\otimes j}]$ contributes to the degree-$d$ projection of $BE_{m+1}F$, and $|B_{\ge m+1-d}|\le Cr^{m+1-d}$. By [RECV] (R3) with $m_0=m$ and $\varepsilon=\tfrac14$, this term is bounded in $H^2_y$ by $Cr^{-d}r^{m+1-d}r^{m+1-1/4}\le Cr^{4-1/4}$.

The constant term $C_*a_\Theta$ is $O(r^{3/2})$ by (ii), with $\Pi_1$ equal to $o(T^2)$ by (ii) and Lemma 10.17(3).

Altogether the limit $g$ of $g_\Theta$ satisfies $g=O(T^{3/2})$ and $\Pi_1g=o(T^2)$, and $\mathcal La=g$. By (ii), $a=O(T^{3/2})$. Proposition 10.18(a) with $p=3/2$ and $a(0,\cdot)=0$, applied twice ($q=3/2$, $b=5/2$; then $q=5/2$, $b=13/4$), gives $a=O(T^{13/4})$. By Lemma 10.17, $\Pi_1a$ is continuous, $X$-radial and odd in $y$, $\Pi_1a(0,y)=0$, $\Pi_1a=O(T^{13/4})$, and $\mathcal L\Pi_1a=\Pi_1g=o(T^2)$. Proposition 10.18(b) with $\ell=4$ and $q=13/4>3$ gives $\Pi_1a=o(T^4)$. $\square$

Lean: `theoremJ_lemmaA` (TheoremJLemmaA).

The proposition is applied to the following pairs $(d;\Theta)$: $(e;\Xi)$ for $e\le k$; $(k;A\Xi)$; $(k;E^R_b\Xi)$, only through $a=O(T^{13/4})$; $(k;G^R_{bc}\Xi)$, only through (ii); and $(k-j;T_j\Xi)$ for $1\le j\le k$.

### 10.7 The joint source on the $y$-dipole

From here on $n=n_k=2m+1$. Let $b$ be the degree-$k$ component fixed in Corollary 10.8, write $p_b(V)=(p_{1,b}(V),p_{2,b}(V),p_{3,b}(V))$ for the degree-$k$ component $b$ of $\nabla_xP_m(x;V)$, put $c_m=1/(2m+1)$, and for $\Theta\in\mathcal T'$ let $\pi_\Theta(y)\in\mathbb C^3$ be the limit of $\langle\Theta,p_b(V_m(y))\rangle$ (Lemma 10.19; $p_b$ is a fixed linear map). The limit Hessian $H=\lim H_l$ is real and symmetric, and
$$
u:=H\,\pi_\Xi(0)\in\mathbb C^3\qquad\text{satisfies}\qquad u_i=\lim\langle\Xi,w_i\rangle,\quad \operatorname{Re}u_i\ge\varepsilon^2/2 \tag{10.9}
$$
by (10.3) and Proposition 10.13.

**Lemma 10.21 (leading cusp).** Let $\psi$ be a function on $B(0,L)\subset\mathbb R^3$ with $e^{\zeta s}\psi\in C^{1,1/2}$ and $L_y\psi=h\in C^{0,1/2}$ in $\mathcal D'$. Then, as $s\to0$:
1. the spherical mean satisfies $\psi_0(s)=\psi(0)(1-\zeta s)+O(s^2)$;
2. $\Pi_1\psi=(\beta\cdot y)(1-\zeta s/2)+O(s^{5/2})$ for some $\beta\in\mathbb C^3$;
3. $\psi-\psi_0-\Pi_1\psi=O(s^{3/2})$.

*Proof.* 1. Write $\psi_0=e^{-\zeta s}b_0$, with $b_0$ the mean of $e^{\zeta s}\psi$, a radial $C^1$ function, so $b_0'(0)=0$. A direct computation turns $L_y\psi_0=h_0$ ($h_0$ the mean of $h$) into
$$
\big(s^2e^{-2\zeta s}b_0'\big)'=-2s^2e^{-2\zeta s}\big(e^{\zeta s}h_0+\tfrac12\zeta^2b_0\big)=O(s^2).
$$
Integrating from $0$ gives $b_0'=O(s)$, so $b_0=\psi(0)+O(s^2)$ and $\psi_0=\psi(0)(1-\zeta s)+O(s^2)$.

2. Write $\Pi_1\psi=s\,e^{-\zeta s/2}\,\mathbf b(s)\cdot\hat y$ with $\mathbf b(s)\in\mathbb C^3$. Since $e^{\zeta s}\psi\in C^{1,1/2}$, $\Pi_1(e^{\zeta s}\psi)=\beta\cdot y+O(s^{3/2})$ for some $\beta$, so $\mathbf b$ is bounded and $\mathbf b(s)\to\beta$. The component $q_1$ of $\Pi_1h$, defined by $\Pi_1h=q_1(s)\cdot\hat y$, is $O(s^{1/2})$ because $h$ is Hölder and $\Pi_1$ annihilates $h(0)$. A direct computation turns $L_y\Pi_1\psi=\Pi_1h$ into
$$
\big(s^4e^{-\zeta s}\mathbf b'\big)'=-2s^3e^{-\zeta s/2}q_1-\tfrac{\zeta^2}4s^4e^{-\zeta s}\mathbf b=O(s^{7/2}).
$$
So $\mathcal J=s^4e^{-\zeta s}\mathbf b'$ has a limit at $0$; if it were nonzero, $\mathbf b'\sim\mathcal J(0)s^{-4}$ would make $\mathbf b$ unbounded. Hence $\mathcal J=O(s^{9/2})$, $\mathbf b'=O(s^{1/2})$, $\mathbf b=\beta+O(s^{3/2})$, and $\Pi_1\psi=(\beta\cdot y)e^{-\zeta s/2}+O(s^{5/2})=(\beta\cdot y)(1-\zeta s/2)+O(s^{5/2})$.

3. $e^{\zeta s}\psi=c_0+\beta'\cdot y+O(s^{3/2})$; the projection onto $y$-degrees $\ge2$ of $e^{-\zeta s}(c_0+\beta'\cdot y)$ is zero, and that of $O(s^{3/2})$ is $O(s^{3/2})$: this projection is $1-\Pi_0-\Pi_1$, and on each sphere $\sup|\Pi_0f|\le\sup|f|$ ($\Pi_0$ is the mean) and $\sup|\Pi_1f|\le\tfrac32\sup|f|$ (Lemma 10.17(2)), so $\sup|(1-\Pi_0-\Pi_1)f|\le\tfrac72\sup|f|$. $\square$

Both computations use only $\Delta_y(\phi(s)Y_\ell)=(\phi''+2\phi'/s-\ell(\ell+1)\phi/s^2)Y_\ell$. With $\mathbf b$ constant the second gives
$$
L_y\big[(v\cdot y)e^{-\zeta s/2}\big]=-\tfrac{\zeta^2}8(v\cdot y)e^{-\zeta s/2}\qquad(v\in\mathbb C^3), \tag{10.10}
$$
which is used in §10.8.

**Lemma 10.22 (cusp data).** For $\Theta=\Xi$ and for $\Theta=E^c_a\Xi$ ($a=1,2,3$), every component $\psi$ of $\pi_\Theta$ satisfies the hypotheses of Lemma 10.21.

*Proof.* By (R1) and §10.1, $e^{\zeta s}J_\sigma V_m=(J_\sigma U_m)(0,\cdot)$ is bounded in $H^3_y(K)$, so $e^{\zeta s}\langle\Theta,p_b(V_m)\rangle$ is bounded in $H^3\subset C^{1,1/2}$ and its weak limit lies there. By (R2), tested with $\Theta$, $L_y\langle\Theta,V_m\rangle=\langle\Theta,k_m\rangle-\mathfrak a_y[\Theta,J_\sigma V_m]+\tfrac12\kappa_m^2\langle\Theta,V_m\rangle$. Here, since $\mathfrak a_y$ is the unshifted form of $A(0,y)=A(0,0)+W_y$ and $q$ includes the shift $C_*$,
$$
\mathfrak a_y[\Theta,J_\sigma V_m(y)]=e^{-\zeta s}q[\Theta,(J_\sigma U_m)(0,y)]+\langle W_y\Theta,V_m(y)\rangle-C_*\langle\Theta,V_m(y)\rangle ;
$$
the first term is bounded in $C^{0,1/2}$ because $(J_\sigma U_m)(0,\cdot)$ is bounded in $H^2_y(\mathcal Q)$, the second because $W_y$ is Lipschitz in $y$ with bounded constant on the support of $\Theta$ (Lemma 10.10) and $J_\sigma V_m$ is bounded in $H^2_y(K)$, and the third because $J_\sigma V_m$ is bounded in $H^2_y(K)\subset C^{0,1/2}$. The term with $k_m$ is bounded in $H^2_y\subset C^{0,1/2}$. Let $\psi_j$ be the component of $\langle\Theta,p_b(V_m)\rangle$ whose limit is $\psi$; then $h_j=L_y\psi_j$, a fixed linear combination of the right-hand sides above, is bounded in $C^{0,1/2}(\overline{B(0,L)})$ uniformly in $j$, and $h_j\to L_y\psi$ in $\mathcal D'$ because $\psi_j\to\psi$. By Arzelà–Ascoli a subsequence of $(h_j)$ converges uniformly on compact subsets of $B(0,L)$; its limit is therefore $L_y\psi$, which lies in $C^{0,1/2}$ with the same bound. $\square$

Lean: `cusp_supply` (ShortCoulomb), `theoremJ_cusp_cuspData_holds` (TheoremJCuspData).

**Proposition 10.23 (joint source).** Let $a$ be the limit of $\Pi_1\langle\Xi,a_k\rangle$, with $a_k$ the component $b$. Then $a$ is continuous and $X$-radial on $\mathfrak B_L$, odd in $y$, $a(0,y)=0$, $a=o(T^4)$, and in $\mathcal D'(\mathfrak B_L)$
$$
\mathcal La=-c_m\,r^2(\alpha-u)\cdot y+c_m\kappa_m\,r^3(\alpha-u)\cdot y+c_m\zeta\,r^2s\,(\tfrac12\alpha-u)\cdot y+\varrho,\qquad\varrho=o(T^4), \tag{10.11}
$$
for some $\alpha\in\mathbb C^3$, with $u$ as in (10.9).

*Proof.* The first assertions are Proposition 10.20 for $(k;\Xi)$. By Lemma 10.17(1), $\mathcal La$ is the limit of $\Pi_1g_\Xi$, with $g_\Xi$ from (10.5) at $d=k$. We treat its terms in turn.

1. *Constant term.* $C_*\Pi_1\langle\Xi,a_k\rangle\to C_*a=o(T^4)$.

2. *Form term.* By Lemma 10.14, $q[\Xi,a_k]=\langle A\Xi,a_k\rangle$; its $\Pi_1$ is $o(T^4)$ by Proposition 10.20 for $(k;A\Xi)$.

3. *$W_y$ term.* On the support of $\Xi$, $W_y=E^R\cdot y+\tfrac12y\cdot G^Ry+w(y)+\varrho_3$ with $w$ smooth, $w(0)=0$, $|\varrho_3|\le Cs^3$ (Lemma 10.10).
 - $\sum_by_b\langle E^R_b\Xi,a_k\rangle$ has limit $O(sT^{13/4})$ by Proposition 10.20 for $(k;E^R_b\Xi)$.
 - Let $\sigma_{bc}$ be the limit of $\langle G^R_{bc}\Xi,a_k\rangle$. By Proposition 10.20(ii), $\|\sigma_{bc}(r,\cdot)\|_{H^2_y}=o(r^{3/2})$, so $\sigma_{bc}(r,y)=\sigma_{bc}(r,0)+o(r^{3/2})s^{1/2}$ (Morrey). The part $\tfrac12y_by_c\sigma_{bc}(r,0)$ is even in $y$ and $\Pi_1$ annihilates it; the rest is $o(r^{3/2})s^{5/2}=o(T^4)$.
 - $w(y)\langle\Xi,a_k\rangle$ has limit $O(sT^{13/4})$, and the $\varrho_3$ part is $O(s^3r^{3/2})$ by (10.8) and Corollary 10.6.

4. *Lower degrees in the $B$ term* ($e\le k$, as in Proposition 10.20(v) with $d=k$). The power $j+e-k$ is zero exactly when $j=k-e\ge1$. The spectator part of such a term is a fixed combination of $\langle T_j\Xi,a_e\rangle$, whose $\Pi_1$ is $o(T^4)$ by Proposition 10.20 for $(e;T_j\Xi)$. The pair part is $P_j(y)\langle\Xi,a_e\rangle=P_j(0)\langle\Xi,a_e\rangle+O(s)\langle\Xi,a_e\rangle$: the first has $\Pi_1$ equal to $o(T^4)$ and the second is $O(sT^{13/4})$, by Proposition 10.20 for $(e;\Xi)$. Every other Taylor term on a lower degree has power $\ge2$ (the power has the parity of $j+e-k$), so it is $r^2\cdot o(r^{3/2})$ in $H^2_y$ and its $\Pi_1$ is $o(r^{7/2})s^{1/2}=o(T^4)$. The remainder $B_{>J}$ on lower degrees is $O(r^4)$ in $H^2_y$, so its $\Pi_1$ is $O(r^4s^{1/2})$.

5. *Degree $m$ with $j\ge2$, and the high part.* The term $(e,j)=(m,2)$ vanishes, since $2+m-k=3$ is odd. For $j\ge3$ the power is $j+1\ge4$ and the pairing is bounded in $H^2_y$ by (10.8); $\Pi_1$ gives $O(r^4s^{1/2})$. The remainder $B_{>J}$ on degree $m$ is $O(r^{J+2})$ in $H^2_y$. The high part is $O(r^{4-1/4})$ in $H^2_y$, as in Proposition 10.20(v), so its $\Pi_1$ is $O(r^{15/4}s^{1/2})=o(T^4)$.

6. *The leading coupling* $e=m$, $j=1$. For a vector $E\in\mathbb R^3$, $(E\cdot x)P_m(x;V)$ is homogeneous of degree $m+1$ and $\Delta\big((E\cdot x)P_m\big)=2E\cdot\nabla P_m$ is harmonic, so $(E\cdot x)P_m=h_{m+1}+|x|^2h_{m-1}$ with $h_i$ harmonic of degree $i$, and $\Delta(|x|^2h_{m-1})=(4m+2)h_{m-1}$ gives $h_{m-1}=c_m\,E\cdot\nabla P_m$. Hence $r^{-k}[(E\cdot x)F_m]_{k,b}=c_m\,r^2\,E\cdot p_b(a_m(r,y))$, and the term is
$$
-c_m\,r^2\Big(E_{\rm pair}(y)\cdot\langle\Xi,p_b(a_m)\rangle+\sum_{a=1}^3\langle E^c_a\Xi,p_{a,b}(a_m)\rangle\Big).
$$
For $\Theta=\Xi$ and $\Theta=E^c_a\Xi$, (R1) and Lemma 10.17(4) give, in the limit, $\langle\Theta,p_b(a_m(r,y))\rangle=e^{-\kappa_mr}\big(\pi_\Theta(y)+\varrho_\Theta(r,y)\big)$ with $\|\varrho_\Theta(r,\cdot)\|_{H^2_y}=o(r^{3/2})$; the $\varrho_\Theta$ parts contribute $r^2o(r^{3/2})s^{1/2}=o(T^4)$ after $\Pi_1$. In the limit, $E_{\rm pair}(y)=\nabla G_l(c-R-y)$ becomes $\nabla|\cdot|^{-1}(c-R-y)$ (Lemma 10.7(ii)); expand it: $\nabla|\cdot|^{-1}(c-R-y)=E_0-Hy+\mathcal Q(y)+O(s^3)$ with $\mathcal Q$ quadratic. With Lemmas 10.21 and 10.22:
 - $E_0\cdot\pi_\Xi(y)$ has $\Pi_1=(\beta_1\cdot y)(1-\zeta s/2)+O(s^{5/2})$;
 - $-(Hy)\cdot\pi_\Xi(y)$: against the mean $\pi_{\Xi,0}(s)=\pi_\Xi(0)(1-\zeta s)+O(s^2)$ it is $-(u\cdot y)(1-\zeta s)+O(s^3)$, using $H^{\mathsf T}=H$; against the dipole part it is a quadratic form in $y$ times a radial function, hence even, so $\Pi_1$ annihilates it; against the rest it is $O(s^{5/2})$;
 - $\mathcal Q(y)\cdot\pi_\Xi(y)$ is even against the mean and $O(s^3)$ against the rest;
 - $\sum_a\pi_{E^c_a\Xi,a}(y)$ has $\Pi_1=(\beta_2\cdot y)(1-\zeta s/2)+O(s^{5/2})$.

 With $\alpha=\beta_1+\beta_2$, the bracket has $\Pi_1$ equal to $(\alpha-u)\cdot y-\zeta s(\tfrac12\alpha-u)\cdot y+O(s^{5/2})$. Multiplying by $-c_mr^2e^{-\kappa_mr}=-c_mr^2(1-\kappa_mr+O(r^2))$ gives the three displayed terms of (10.11) up to $O(r^2s^{5/2})+O(r^3s^2)+O(r^4s)=O(T^{9/2})$.

Collecting, $\varrho=o(T^4)$. $\square$

Lean: `theoremJ_row1`, `theoremJ_assembly` (TheoremJRowsBasic), `theoremJ_row6` (TheoremJRow6), `theoremJ_centred_zero_isLittleO` (TheoremJRow6), `image_dipole` (ShortDipole), `projected_parts` (ShortParts), `force_error` (ShortRows).

### 10.8 The degree-six axial coefficient, and the proof of Proposition 10.1

**Proposition 10.24 (the dipole at the second nucleus vanishes).** Let $a$, $\alpha$, $u$ be as in Proposition 10.23. Then $u=0$.

*Proof.* Put $v=\alpha-u$, $D_v(y)=(v\cdot y)e^{-\zeta s/2}$, $n=2m+1$, and
$$
\mathcal F(r)=A\,r^4+B\,r^5,\qquad A=\frac{c_m}{2(n+2)},\qquad B=-\frac{2(c_m\kappa_m+ZA)}{5(n+3)},
$$
$$
S(X,y)=\zeta\,(u\cdot y)\Big[\frac{c_m}{18}\,r^2s^3-\frac{s^5}{360}\Big],\qquad W=a-\mathcal F D_v-S .
$$
*Equation for $\mathcal FD_v$.* Since $\Delta_Xr^p=p(p+n-2)r^{p-2}$, $L_X\mathcal F=-2(n+2)A\,r^2-\big(ZA+\tfrac52(n+3)B\big)r^3-ZB\,r^4=-c_mr^2+c_m\kappa_mr^3+O(r^4)$. With (10.10),
$$
\mathcal L(\mathcal FD_v)=(L_X\mathcal F)D_v-\tfrac{\zeta^2}8\mathcal FD_v=-c_mr^2(v\cdot y)+c_m\kappa_mr^3(v\cdot y)+\tfrac{c_m\zeta}2r^2s\,(v\cdot y)+O(T^5),
$$
using $e^{-\zeta s/2}=1-\zeta s/2+O(s^2)$.

*Equation for $S$.* For $g=g(r,s)$, $\Delta\big((u\cdot y)g\big)=(u\cdot y)\big(g_{rr}+\tfrac{n-1}rg_r+g_{ss}+\tfrac4sg_s\big)$. For $g=\frac{c_m}{18}r^2s^3-\frac{s^5}{360}$ this is $(u\cdot y)\big(\frac{c_mn}9s^3+c_mr^2s-\frac{s^3}9\big)=c_m\,r^2s\,(u\cdot y)$, because $c_mn=1$. Hence $-\tfrac12\Delta S=-\tfrac{c_m\zeta}2r^2s(u\cdot y)$, and $\mathcal LS=-\tfrac{c_m\zeta}2r^2s(u\cdot y)+O(T^5)+O(T^6)/r$, since $S=O(T^6)$.

Both functions are $C^1$ with locally bounded second derivatives (the least regular factors are $e^{-\zeta s/2}$, $s^3$ and $r^5$), so these pointwise identities hold in $\mathcal D'(\mathfrak B_L)$. Subtracting from (10.11), and using $\tfrac12\alpha-u=\tfrac12v-\tfrac12u$,
$$
\mathcal LW=\varrho+O(T^5)+O(T^6)/r,\qquad\varrho=o(T^4).
$$
*Properties of $W$.* $W$ is continuous, $X$-radial and odd in $y$; $W=O(T^4)$ because $a=o(T^4)$, $\mathcal FD_v=O(T^5)$ and $S=O(T^6)$; and on the axis
$$
W(0,y)=\frac{\zeta}{360}\,(u\cdot y)\,s^5 . \tag{10.12}
$$
*Axis lemma.* Proposition 10.18(a) with $q=4$, $p=4$ (the term $O(T^6)/r$ counts with exponent $6$ in $q$) and $|W(0,y)|\le Cs^6$ gives $W=O(T^{19/4})$, and then, with $q=19/4$, $W=O(T^{11/2})$. Proposition 10.18(b) with $\ell=6$, $q=11/2>5$ and source $o(T^4)+O(T^5)+O(T^6)/r$ gives $W=o(T^6)$. On the ray $y=te$, $X=0$, (10.12) gives $\zeta(u\cdot e)t^6/360=o(t^6)$, so $u\cdot e=0$ for every unit vector $e$, since $\zeta>0$. Hence $u=0$. $\square$

Lean: `cornerParent_subtraction` (CornerParentDefs), `cornerParent_green_identity` (CornerParentGreenIdentity), `cornerParent_sixth_order` (CornerParentAxis), `cornerParent_dipole_eq_zero` (CornerParentClosure), `critical_axial_trace_forces_zero` (AxialTrace).

**Proof of Proposition 10.1.** Suppose $\tau_j(R,\rho)\not\to0$ for some nucleus $R\ne c$ and some $0<\rho\le r_0/2$. Fix $\sigma$, the smear of [LIFT] and the chart radius $L$ as in §10.1 (none of them depends on $\varepsilon$ or $(b,i)$), then $\varepsilon$, the component $(b,i)$ and the subsequence as at the end of §10.3, then the test $\Xi$ (Proposition 10.13) and the subsequence of Lemma 10.19. Proposition 10.23 applies, and (10.9) gives $\operatorname{Re}u_i\ge\varepsilon^2/2>0$. This contradicts Proposition 10.24. $\square$

Lean: `short_limit` (ShortLimit).

### 10.9 Removal of the auxiliary hole, signed transport, and the contradiction

The retained trace sees the one-hole contact through the mask $J_\rho$. The mask can be removed at a cost that is small in $\rho$ uniformly in $j$.

**Lemma 10.25 (removal).** There is $C$, independent of $j$, of $\rho$ and of the nucleus $R\ne c$, such that for $0<\rho\le r_0/2$ and all $j$
$$
\kappa_j(R)\le\tau_j(R,\rho)+C\rho^{1/7}.
$$

*Proof.* Write $P=P_Rz_j$. On the vectors $z_j$ no spectator lies in $B(c,2r_0)$ (the mask $b_\delta$, since $2r_0\le\delta$), so only the hole at $R$ of $J_\rho$ acts, and $0\le1-J_\rho\le\sum_k\mathbf 1_{B(R,2\rho)}(q_k)$, the sum over the $N-2$ remaining spectators. Since $1-J_\rho^2\le2(1-J_\rho)$,
$$
\kappa_j(R)-\tau_j(R,\rho)=\langle P(R),(1-J_\rho^2)P(R)\rangle\le2\|P(R)\|\,\|(1-J_\rho)P(R)\| .
$$
By Lemma 10.2 and [NUC], $\|P(R)\|\le C$. The operator $1-J_\rho$ acts on the remaining spectators only, so it commutes with the Fourier expansion in the selected variable and $\|(1-J_\rho)P\|_{H^{7/4}}\le\|P\|_{H^{7/4}}\le C$. For the $L^2$ norm, $|z_j|^2$ is symmetric under exchange of the selected point with a spectator, so
$$
\|(1-J_\rho)P\|_{L^2(Q_l;K)}^2\le\int_{B(R,2\rho)}\big\|N'^{1/2}\,\mathcal Sz_j(\theta)\big\|^2\,d\theta ,
$$
$N'$ the number of remaining spectators in $B(R,2r_0)$. Let $g=\tilde\chi\,N'^{1/2}\mathcal Sz_j$ with $\tilde\chi$ a cutoff equal to one on $B(R,r_0)$ and supported in $B(R,2r_0)$. Hardy's inequality $\int|g|^2|\theta-R|^{-2}\le4\int|\nabla g|^2$ gives $\int_{B(R,2\rho)}\|g\|^2\le16\rho^2\int\|\nabla g\|^2\le C\rho^2$, by the count-weighted bound of [NUC]. Lemma 10.2 with $t=7/4$ then gives $\|(1-J_\rho)P(R)\|\le C(M^{3/2}\rho+M^{-1/4})$ for every $M\ge1$; take $M=\rho^{-4/7}$, which is at least $1$ because $\rho\le r_0/2\le\tfrac12$. $\square$

Lean: `oneHole_removal_sequence_modulus_of_fractionalSplit`, `auxHole_lost_l2_hardy_bound_of_order_one`, `twoHoleRetainedTrace_eq_auxHoleRetainedTrace_of_hasHole_supercell` (AuxiliaryHoleRemoval); `cfinal_fractionalSplit_of_nuclearChart` (CFinalRemoval); `oneHolePromotedContact_centre_eq_zero` (CFinalCentreContact) for $\kappa_j(c)=0$. The Lean removal statement gives, for each width and each finite set of nuclei, a modulus that tends to zero, for all large $j$; the explicit exponent $1/7$ and the uniformity in $R$ are supplied by the argument above.

For the normalized vectors $w_j=z_j/\|z_j\|$ recall the spectator density $\rho_{w_j}(\theta)=\|\mathcal Sw_j(\theta)\|^2$, so $\rho_{w_j}(R)=\kappa_j(R)/\|z_j\|^2$ and $\rho_{w_j}(c)=0$.

**Proposition 10.26 (signed transport).** There are $c_*>0$ and $D_0$ such that for every $D\ge D_0$ and all large $j$
$$
\sum_{R\in\overline B(c,3D)}Z_R\,\rho_{w_j}(R)\ge c_*D^3,
$$
the sum running over the nuclei in the closed ball $\overline B(c,3D)$.

Lean: `signed_transport` (SignedTransport).

*Proof.* We outline the argument first. Move every spectator of $w_j$ along a slow, volume-preserving flow supported in $B(c,2D)$, chosen at random through a coefficient vector $\alpha$. To first order in time the flow moves a point $\theta$ to the reference endpoint $\theta+t\chi_D(\theta)Z_\alpha(\theta)$, and for every $\theta$ the law of $Z_\alpha(\theta)$ is one fixed isotropic law $\nu$ on the unit ball (Lemma 10.30). The actual endpoints differ from the reference ones by a curl correction and a nonlinear time error, which cost $O(\delta_tD^3)$ in the averaged nuclear energy (Lemma 10.39). The moved vector still has a hole at $c$, so its energy is bounded below (Lemma 5.8), while the energy of $w_j$ is bounded above ([JET]). The kinetic, pair and tag energies change by $o(D^3)$, by the local budgets of [BUDGET]. For the nuclear energy, Newton's theorem on the torus shows that a random displacement $sz$, with $z$ distributed by $\nu$, lowers the nuclear energy $-V$ of an electron, on average, by $\tfrac{2\pi}{3}\rho_{\rm ion}m_2(\nu)s^2$ (this comes from the neutralizing background in the periodic Coulomb kernel), except within distance $s$ of a nucleus $R$, where it can rise by at most $Z_R(|\theta-R|^{-1}-s^{-1})_+$. By local neutrality the spectators carry charge of order $D^3$ in $B(c,D)$, so the gain is of order $t^2D^3$. Since the energy cannot fall by more than a constant, this gain must be paid by the contact terms, which are bounded above by $\tfrac{2\pi}{3}t^2\sum_RZ_R\rho_{w_j}(R)$ plus a Hölder error, (10.20).

We first state the estimate for a single normalized spectator vector (Proposition 10.27) and deduce Proposition 10.26 from it; the rest of this subsection proves Proposition 10.27.

**Notation for this proof.** $n=N-1$ is the number of spectators, $Y=(y_1,\dots,y_n)$ a spectator configuration (spins and the ensemble index are carried along and suppressed), and for a vector $u\in K_1$ and a function $f$ of the configuration, $\langle f\rangle_u=\int f(Y)\,|u(Y)|^2\,dY$, where $|u(Y)|^2$ includes the sum over spins and the ensemble weights. A function $\rho\ge 0$ on $Q_l$ is a *density* of $u$ if $\int_{Q_l}f\rho=\langle\sum_kf(y_k)\rangle_u$ for every bounded measurable $f$. For the normalized coefficient $w=z/\|z\|$, the function $\rho_w(\theta)=\|\mathcal Sw(\theta)\|^2$ of §10.1 is a density of $w$, by antisymmetry.

$H^{\rm sp}_c$ and $E_0$ are as in Section 5. By (S6) of Section 2.7, for a spectator vector $u$ with a hole about $c$ in the form domain,
$$
\langle u,(H^{\rm sp}_c-E_0)u\rangle=\mathcal T[u]+\langle \mathcal W\rangle_u-\Big\langle\sum_kV(y_k)\Big\rangle_u+\Big\langle\sum_kG_l(y_k-c)\Big\rangle_u-E_0\|u\|^2, \tag{10.13}
$$
with $\mathcal T[u]=\tfrac12\sum_k\int|\nabla_ku|^2$, $\mathcal W(Y)=\sum_{i<k}G_l(y_i-y_k)$, and $V$ the periodic nuclear potential; $H_l$ contains no constant term. We write $q[u]$ for the left side.

For $D>0$ we take $l$ so large that every ball of radius $4D$ in $\mathbb R^3$ projects injectively into $Q_l$ and every nonzero vector of $l\Lambda$ is longer than $8D$; we then identify $B(c,4D)$ with its image. Every set and every map below that involves $D$ lives in this ball. $\chi$ is a fixed smooth radial function on $\mathbb R^3$ with $0\le\chi\le1$, $\chi=1$ on $B(0,1)$ and $\chi=0$ outside $B(0,2)$, and $\chi_D(\theta)=\chi((\theta-c)/D)$. $\rho_{\rm ion}=q/|Q|$ is the nuclear charge density.

*Local budgets.* $\eta$ is the smear of Section 2.4, of radius $r_\eta\le\min(\delta_*/16,\rho_c/4,r_0/2)$ (§10.1); it is the smear of Proposition 5.5. For $D\ge0$ we use the quantities of Proposition 5.5: the local kinetic energy $T_{B(c,2D)}[u]=\sum_k\int\mathbf 1\{y_k\in B(c,2D)\}|\nabla_ku|^2$; the smeared electron field energy $\mathcal F_{2D+r_\eta}$; the count square $\mathcal N_{2D+r_\eta}(Y)=\int_{B(0,2D+r_\eta)}N_{B(c+v,5r_\eta)}(Y)^2\,dv$; the short pair sum $\mathcal P_{2D}$; the restored field energy $\mathcal F^{\rm res}_{2D+r_\eta}$ of all charges (spectators, the electron at $c$, the nuclei, smeared by $\eta$) on $B(c,2D+r_\eta)$; and the count $N_{2D+r_\eta}$ of spectators in $B(c,2D+r_\eta)$. We say that $u$ *has budgets* $C_P$ *at scale* $D$ if
$$
T_{B(c,2D)}[u]+\big\langle\mathcal F_{2D+r_\eta}+\mathcal N_{2D+r_\eta}+\mathcal P_{2D}+\mathcal F^{\rm res}_{2D+r_\eta}+N_{2D+r_\eta}\big\rangle_u\le C_P(1+D^3). \tag{10.14}
$$

*Nuclear modulus.* A density $\rho$ has the *nuclear modulus* $(C_2,\beta,r_0)$ on $B(c,r)$ if, for every nucleus $R\in\overline B(c,r)$ and every $|h|\le r_0$,
$$
\rho(R+h)\le C_2,\qquad |\rho(R+h)-\rho(R)|\le C_2|h|^\beta . \tag{10.15}
$$

**Proposition 10.27 (signed transport for one vector).** Fix the motif, the smear $\eta$, and constants $b,C_H,C_b,C_P,C_2,r_0>0$ and $0<\beta\le1$. There are $c_*>0$, depending only on the motif (and the fixed choices of $\chi$ and of the law $\varsigma$ below), and $D_0$ such that the following holds for every $D\ge D_0$, every $l$ satisfying the chart condition above, every ground ensemble $\Gamma$ at size $l$ and every point $c$. Let $w$ be a spectator vector in the form domain with $\|w\|=1$ and:

1. no spectator in $B(c,b)$;
2. $q[w]\le C_H$;
3. $q[u]\ge-C_b\|u\|^2$ for every $u$ in the form domain with no spectator in $B(c,b/2)$;
4. $w$ has budgets $C_P$ at scale $D$;
5. $w$ has a density $\rho$ with the nuclear modulus $(C_2,\beta,r_0)$ on $B(c,3D)$.

Then
$$
\sum_{R\in\overline B(c,3D)}Z_R\,\rho(R)\ \ge\ c_*D^3 . \tag{10.16}
$$
One can take $c_*=\tfrac12\rho_{\rm ion}^2m_2(\nu)\int\chi^2$, with $m_2(\nu)=3/8$ (Lemma 10.30).

Lean: `signed_transport`, `signed_transport_of_inputs` (SignedTransport). The Lean hypotheses correspond to those above, with these differences. Its chart premise asks that the closed ball of radius $4D$ have reduced coordinates below $1/4$; at fixed $D$ this holds for all large $l$ and implies the chart condition above. Its budget premise `TransportBudgets` consists of four separate inequalities, each with the bound $C_P(1+D^3)$: the local kinetic energy; the field, count and short-pair terms together; the restored field energy; and the count, which there includes the electron at $c$. Budgets $C_P$ in the sense of (10.14) give this premise with $C_P+1$ in place of $C_P$. Its modulus premise is `NuclearHolder`.

**Lemma 10.28 (nuclear readout).** Let $r_0$, $K_{\rm nuc}$ and $P_R$ be as in §10.1, and let $z$ satisfy [NUC] with $\|z\|\ge\kappa_*$. For $w=z/\|z\|$ the density $\rho_w(\theta)=\|\mathcal Sw(\theta)\|^2$, with point values near each nucleus taken from the continuous representative of $P_Rw$ (Lemma 10.2), has the nuclear modulus $(C_2,1/8,r_0)$ on every ball, with $C_2=C\,K_{\rm nuc}/\kappa_*^2$ and $C$ independent of $l$, $\Gamma$, the nucleus and the ball.

*Proof.* Fix a nucleus $R$ and put $P=P_Rw$, so $\|P\|_{H^{7/4}}^2\le K_{\rm nuc}/\kappa_*^2$ by [NUC]. On $B(R,r_0)$, $\chi_R=1$ and so $\rho_w=\|P\|^2$. Lemma 10.2 gives $\|P(\theta)\|\le C\|P\|_{H^{7/4}}$. For the modulus write $P=\sum_\xi\hat P(\xi)e^{i\xi\cdot\theta}$ as in the proof of Lemma 10.2. Since $|e^{ia}-1|\le\min(2,|a|)\le2|a|^{1/8}$,
$$
\|P(\theta+h)-P(\theta)\|\le\sum_\xi2|\xi|^{1/8}|h|^{1/8}\|\hat P(\xi)\|
\le2|h|^{1/8}\Big(\sum_\xi(1+|\xi|^2)^{-13/8}\Big)^{1/2}\Big(\sum_\xi(1+|\xi|^2)^{7/4}\|\hat P(\xi)\|^2\Big)^{1/2}.
$$
The first sum is at most $C|Q_l|$ by the two counting facts in the proof of Lemma 10.2 (with $M=1$ and exponent $13/8>3/2$), and the second is $|Q_l|^{-1}\|P\|_{H^{7/4}}^2$. Hence $\|P(\theta+h)-P(\theta)\|\le C|h|^{1/8}\|P\|_{H^{7/4}}$, and
$|\rho_w(R+h)-\rho_w(R)|\le(\|P(R+h)\|+\|P(R)\|)\,\|P(R+h)-P(R)\|\le C|h|^{1/8}K_{\rm nuc}/\kappa_*^2$. $\square$

Lean: `cfinalGD_nuclearReadouts_of_sitewise_split` (CFinalGDNuclearReadouts), with the exponent $\beta=\min(1,(t-3/2)/2)=1/8$ at $t=7/4$; `colTrace_transport_premises_nucleusCutoff_near` (SignedTransportDensityPremises), `nuclearHolder_nucleusCutoff` (PerNucleusHolder) and `cfinalGD_glued_near_contact` (CFinalGDNuclearReadouts) for the glued density and its values at the nuclei.

**Proof of Proposition 10.26 from Proposition 10.27.** Take the data of §10.1 and put $b=2r_0$. Apply Proposition 5.5 with $b_0=2r_0$ to $u=z_j$; as in §5.9, $b_0\in[4r_\eta,\delta]$, because $r_\eta\le r_0/2$ and $2r_0\le\delta$ (§10.1). Its hypotheses hold by Theorem 5.3 [RES] and Proposition 5.4 [MOM]. Proposition 5.5 bounds the first four terms of (10.14) together by $C_{\rm bud}(1+D^3)$, and the restored field energy and the count separately by $C_{\rm bud}(1+D^3)$ each. Dividing by $\|z_j\|^2\ge\kappa_*^2$, the vectors $w_j=z_j/\|z_j\|$ have budgets $C_P=3C_{\rm bud}/\kappa_*^2$ at every scale $D\ge0$, for all large $j$. The other hypotheses of Proposition 10.27 hold with constants independent of $j$ and $D$:

1. $z_j=b_\delta v_{j,m,a}$ vanishes when a spectator lies in $B(c,\delta)\supset B(c,2r_0)$, by the definition of the mask $b_\delta$ and $2r_0\le\delta$;
2. $q[w_j]=q_c[z_j]/\|z_j\|^2\le C/\kappa_*^2$ by [JET];
3. Lemma 5.8 with $\beta'=r_0$ gives $q[u]\ge-C_b\|u\|^2$ on vectors with no spectator in $B(c,r_0)$;
4. Lemma 10.28 gives the nuclear modulus $(C K_{\rm nuc}/\kappa_*^2,1/8,r_0)$ for $\rho_{w_j}$.

Let $c_*$ and $D_0$ be given by Proposition 10.27 for these constants. For $D\ge D_0$ and $j$ so large that $l_j$ satisfies the chart condition at scale $D$ and the size thresholds of [JET], [RES], [MOM] and Lemma 5.8, (10.16) is the inequality of Proposition 10.26. $\square$

Lean: `cfinalGD_retainedFailure_of_nuclearReadouts` (CFinalGDNuclearReadouts), which applies `signed_transport` (SignedTransport) with hole radius $b$, the one-hole lower bound `oneHoleLowerAt_physical` at $b/2$ (TransportHoleLower) and the bound $q\le C_Q/\kappa^2$; the budgets come from `masked_column_budgets_of_patch_inputs` (MaskedJetLocalKineticAndPair) through `jetUnnormalizedBudgets_to_transportBudgets` (MaskedJetBudgetInterface).

The rest of this subsection proves Proposition 10.27. Constants $C$ depend only on the motif, $\eta$, $\chi$ and the constants fixed in Proposition 10.27; they never depend on $D$, $\ell$, $t$, $l$, $\Gamma$, $c$, $w$ or the coefficient vector $\alpha$ below.

#### The transport fields and the isotropic law

Write $\theta_i$ for the coordinates of $\theta-c$, with indices $i\in\{1,2,3\}$ taken cyclically, and $e_i$ for the unit vectors. For a coefficient vector $\alpha=(\alpha_{i,0},\alpha_{i,1})_{i=1,2,3}\in\mathbb R^6$ and a scale $\ell>0$ put
$$
Z_\alpha(\theta)=\sum_{i}e_i\Big[\alpha_{i,0}\cos\frac{\theta_{i+1}}\ell+\alpha_{i,1}\sin\frac{\theta_{i+1}}\ell\Big],\qquad
A_\alpha(\theta)=\ell\sum_ie_{i+2}\Big[\alpha_{i,0}\sin\frac{\theta_{i+1}}\ell-\alpha_{i,1}\cos\frac{\theta_{i+1}}\ell\Big].
$$
Since $\operatorname{curl}(f(\theta_{i+1})e_{i+2})=f'(\theta_{i+1})\,e_i$, we have $\operatorname{curl}A_\alpha=Z_\alpha$. The *transport field* is
$$
v_\alpha=\operatorname{curl}(\chi_DA_\alpha)=\chi_DZ_\alpha+\nabla\chi_D\times A_\alpha .
$$

**Lemma 10.29 (the flows).** There is $C$ such that for $1\le\ell\le D$ and $|\alpha|\le1$ the field $v_\alpha$ is smooth, divergence-free, zero outside the open ball $B(c,2D)$ (so supported in $\overline B(c,2D)$), with $|v_\alpha|\le C$ and $|Dv_\alpha|\le \varkappa:=C/\ell$. Its flow $(\varphi_t)_{t\in\mathbb R}$ consists of volume-preserving diffeomorphisms of $\mathbb R^3$ that are the identity outside $B(c,2D)$ and map $\overline B(c,r)$ onto itself for every $r\ge 2D$. Moreover, for all $t$ and $\theta,\theta'$:

(a) $|\varphi_t(\theta)-\theta|\le C|t|$;

(b) $|D\varphi_t(\theta)|\le e^{\varkappa|t|}$, $|D\varphi_t(\theta)-I|\le e^{\varkappa|t|}-1$, and $|\varphi_t(\theta)-\varphi_t(\theta')|\ge e^{-\varkappa|t|}|\theta-\theta'|$;

(c) $|\varphi_t(\theta)-\theta-t\chi_D(\theta)Z_\alpha(\theta)|\le C\big(|t|\ell/D+t^2/\ell\big)$.

*Proof.* Each component of $Z_\alpha$ is the inner product of $(\alpha_{i,0},\alpha_{i,1})$ with a unit vector, so $|Z_\alpha|\le|\alpha|\le1$, and $|DZ_\alpha|\le1/\ell$, $|A_\alpha|\le\ell$, $|DA_\alpha|\le1$. With $|\nabla\chi_D|\le C/D$ and $|D^2\chi_D|\le C/D^2$ this gives $|v_\alpha|\le1+C\ell/D\le C$, $|v_\alpha-\chi_DZ_\alpha|\le C\ell/D$ and $|Dv_\alpha|\le C(1/D+1/\ell+\ell/D^2)\le C/\ell$. A curl is divergence-free. The field is smooth with compact support, so its flow is global; Liouville's formula $\det D\varphi_t=\exp\int_0^t\operatorname{div}v_\alpha(\varphi_s)\,ds=1$ gives volume preservation. Points outside $B(c,2D)$ are fixed, and since $\varphi_t$ is a bijection it maps every ball $\overline B(c,r)$, $r\ge2D$, onto itself. (a) holds because $|v_\alpha|\le C$. (b): the variational equation $\partial_tD\varphi_t=Dv_\alpha(\varphi_t)D\varphi_t$ and Gronwall's inequality give the first two bounds; the third is the first bound for $\varphi_{-t}=\varphi_t^{-1}$. (c): $\varphi_t(\theta)-\theta-tv_\alpha(\theta)=\int_0^t\big(v_\alpha(\varphi_s\theta)-v_\alpha(\theta)\big)ds$ has norm at most $\int_0^{|t|}\varkappa Cs\,ds\le Ct^2/\ell$ by (a), and $|t||v_\alpha-\chi_DZ_\alpha|\le C|t|\ell/D$. $\square$

Lean: `field_trace`, `field_bounds`, `displacement_bound` (TransportFields); `flow_bounds`, `flow_eq_self`, `flow_mapsTo_closedBall` (TransportFlow); `IsFlowOf.det_fderiv`, `IsFlowOf.measurePreserving` (SolenoidalFlowVolume).

We fix $\bar t>0$ (depending only on the fixed constants) so small that for $0<t\le \bar t$ and $\ell\ge1$:
$$
\varepsilon_t:=e^{\varkappa t}-1\le\min\big(1,\,2Ct/\ell\big),\qquad Ct\le\min(b/2,\,r_0/4),\qquad \delta_t:=C(t\ell/D+t^2/\ell)\le r_0/4,\qquad t\le r_0/4, \tag{10.17}
$$
with the constants $C$ of Lemma 10.29 (the bound on $\delta_t$ uses $\ell\le D$, so $\delta_t\le C(t+t^2)$).

**Lemma 10.30 (the isotropic law).** Let $\alpha$ be distributed by the uniform probability law $\varsigma$ on the unit ball of $\mathbb R^6$, and let $\nu$ be the law of its first block $(\alpha_{1,0},\alpha_{2,0},\alpha_{3,0})$:
$$
\nu(z)=\frac{8}{\pi^2}\big(1-|z|^2\big)_+^{3/2},\qquad z\in\mathbb R^3 .
$$
For every $\theta$ and $\ell$, the law of $Z_\alpha(\theta)$ is $\nu$. The density $\nu$ is radial, supported in $\overline B(0,1)$, bounded by $8/\pi^2$, and $m_2(\nu)=\int|z|^2\nu(z)\,dz=3/8$.

*Proof.* Put $\vartheta_i=\theta_{i+1}/\ell$ and let $O_\theta$ rotate each plane $(\alpha_{i,0},\alpha_{i,1})$ by the angle $\vartheta_i$: $(O_\theta\alpha)_{i,0}=\alpha_{i,0}\cos\vartheta_i+\alpha_{i,1}\sin\vartheta_i$, $(O_\theta\alpha)_{i,1}=-\alpha_{i,0}\sin\vartheta_i+\alpha_{i,1}\cos\vartheta_i$. Then $O_\theta$ is orthogonal and $Z_\alpha(\theta)$ is the first block of $O_\theta\alpha$. The uniform law is rotation invariant, so $O_\theta\alpha$ is again uniform and $Z_\alpha(\theta)$ has the law $\nu$ of the first block. The density of the first block at $z$ is the volume of $\{w\in\mathbb R^3:|w|^2<1-|z|^2\}$ divided by $|B^6|=\pi^3/6$, that is $\tfrac{4\pi}3(1-|z|^2)_+^{3/2}\cdot\tfrac{6}{\pi^3}$. Finally $m_2(\nu)=\tfrac12\int|\alpha|^2d\varsigma=\tfrac12\cdot\tfrac68$, since both blocks have the same law and $\int|\alpha|^2d\varsigma=d/(d+2)$ in dimension $d=6$. $\square$

Lean: `lead_law`, `radialLaw_secondMoment` (TransportRadialLaw). The Lean proof uses a smooth radial law supported in the open unit ball (`CoeffSmear`, `exists_coeffSmear`); any radial probability density on the unit ball with bounded three-dimensional marginal works in the same way.

#### Newton's theorem on the torus

For a radial probability density $\mu$ on $\mathbb R^3$ put
$$
k_\mu(y)=\int\mu(z)\Big(\frac1{|y|}-\frac1{\max(|y|,|z|)}\Big)dz,\qquad K_s(y)=\Big(\frac1{|y|}-\frac1s\Big)_+ ,
$$
and let $k_\mu^l(y)=\sum_{\gamma\in l\Lambda}k_\mu(y+\gamma)$ be the periodization. The integrand of $k_\mu$ is nonnegative and nonincreasing in $|y|$.

**Lemma 10.31 (Newton's theorem on $Q_l$).** Let $\mu$ be a bounded radial probability density supported in $\overline B(0,s)$, with $s$ less than half the length of the shortest nonzero vector of $l\Lambda$. Then for $y\notin l\Lambda$
$$
\int\mu(z)\,G_l(y-z)\,dz=G_l(y)-k^l_\mu(y)+\frac{2\pi}{3}\,\frac{m_2(\mu)}{|Q_l|}, \tag{10.18}
$$
where at most one term of $k_\mu^l(y)$ is nonzero. Moreover $0\le k_\mu\le K_s$, $k_\mu=0$ outside $B(0,s)$, and $\int_{\mathbb R^3}k_\mu=\tfrac{2\pi}3m_2(\mu)$.

*Proof.* The mean of $|y-z|^{-1}$ over the sphere $|z|=r$ equals $\max(|y|,r)^{-1}$ (Newton's theorem; Lieb and Loss, *Analysis*, 2nd ed., AMS 2001, Theorem 9.7). Integrating against the radial density $\mu$ gives $\int\mu(z)|y-z|^{-1}dz=|y|^{-1}-k_\mu(y)$, so $-\Delta k_\mu=4\pi(\delta_0-\mu)$ in $\mathcal D'(\mathbb R^3)$. Let $g$ be the left side of (10.18) minus $G_l-k_\mu^l$. In $\mathcal D'(Q_l)$, $-\Delta\int\mu(z)G_l(\cdot-z)dz=4\pi(\mu^l-|Q_l|^{-1})$ and $-\Delta G_l=4\pi(\delta^l-|Q_l|^{-1})$, where $\mu^l,\delta^l$ are periodizations; hence $\Delta g=0$ and $g$ is a constant. Since $\int_{Q_l}G_l=0$, Fubini gives $\int_{Q_l}g=\int_{Q_l}k^l_\mu=\int_{\mathbb R^3}k_\mu$, so $g=|Q_l|^{-1}\int_{\mathbb R^3}k_\mu$, and
$$
\int_{\mathbb R^3}k_\mu=\int\mu(z)\int_{|y|<|z|}\Big(\frac1{|y|}-\frac1{|z|}\Big)dy\,dz=\int\mu(z)\,\frac{2\pi}3|z|^2\,dz .
$$
Both sides of (10.18) are continuous off $l\Lambda$, so (10.18) holds pointwise there. If $|y|\ge s$ then $\max(|y|,|z|)=|y|$ on the support of $\mu$ and $k_\mu(y)=0$; if $|y|<s$ then $\max(|y|,|z|)\le s$ and $k_\mu(y)\le|y|^{-1}-s^{-1}$. $\square$

Lean: `green_smear` (GreenRepSmear), `smearKernel_le_contactKernel`, `pointShortMass_greenSmear` (TransportContactKernel).

**Lemma 10.32 (isotropic average of the nuclear potential).** Let $0<t\le\min(\bar t,D)$, $1\le\ell\le D$ and $T_\alpha(\theta)=\theta+t\chi_D(\theta)Z_\alpha(\theta)$. For every $\theta$ that is not a nucleus,
$$
\int V(T_\alpha\theta)\,d\varsigma(\alpha)\ \ge\ V(\theta)+\frac{2\pi}3\rho_{\rm ion}m_2(\nu)\,t^2\chi_D(\theta)^2-\sum_{R\in\overline B(c,3D)}Z_R\,K_t(\theta-R). \tag{10.19}
$$
If moreover a density $\rho$ has the nuclear modulus $(C_2,\beta,r_0)$ on $B(c,3D)$, then for every nucleus $R\in\overline B(c,3D)$
$$
\int\rho(\theta)K_t(\theta-R)\,d\theta\le\frac{2\pi}3t^2\rho(R)+c_\beta C_2\,t^{2+\beta},\qquad c_\beta=\frac{4\pi}{(\beta+2)(\beta+3)} . \tag{10.20}
$$

*Proof.* Put $s=t\chi_D(\theta)\le t$. If $s=0$ there is nothing to prove. Otherwise, by Lemma 10.30 and since $\nu$ is even, $\int V(\theta+sZ_\alpha(\theta))d\varsigma(\alpha)=\int\nu(z)V(\theta+sz)dz=\int\nu_s(z)V(\theta-z)dz$ with $\nu_s(z)=s^{-3}\nu(z/s)$, which is supported in $\overline B(0,s)$ and has $m_2(\nu_s)=s^2m_2(\nu)$. Now $V(\theta)=\sum_RZ_RG_l(\theta-R)$, the sum over the nuclei of one supercell, whose charges add up to $ql^3=\rho_{\rm ion}|Q_l|$. Applying (10.18) to each term,
$$
\int V(T_\alpha\theta)\,d\varsigma(\alpha)=V(\theta)-\sum_RZ_Rk^l_{\nu_s}(\theta-R)+\frac{2\pi}3\rho_{\rm ion}m_2(\nu)s^2 .
$$
Since $\chi_D(\theta)>0$, $\theta\in B(c,2D)$; a nonzero term $k^l_{\nu_s}(\theta-R)$ needs a lift of $R$ within $s\le t\le D$ of $\theta$, hence in $B(c,3D)$, and there $k_{\nu_s}\le K_s\le K_t$. This proves (10.19). For (10.20): $\int K_t=\tfrac{2\pi}3t^2$ and $\int|h|^\beta K_t(h)\,dh=4\pi\int_0^tr^{2+\beta}(r^{-1}-t^{-1})dr=c_\beta t^{2+\beta}$; since $K_t(h)=0$ for $|h|\ge t$ and $t\le r_0$, (10.15) gives $\rho(R+h)\le\rho(R)+C_2|h|^\beta$ on the support. $\square$

Lean: `radial_nuclear_average`, `radial_nuclear_increment` (TransportRadialAverage); `integral_contactKernel`, `contact_holder`, `contact_density` (TransportContactKernel).

#### Transported vectors and the kinetic energy

Fix $|\alpha|\le1$, $1\le\ell\le D$ and $t$, and read $\varphi_t=\varphi_{\alpha,t}$ on $Q_l$ through the chart (it is the identity off $B(c,2D)$). Let $\Phi_t(Y)=(\varphi_t(y_1),\dots,\varphi_t(y_n))$, spins and ensemble index unchanged. It is a volume-preserving diffeomorphism of $Q_l^n$ that commutes with permutations. For a spectator vector $u$ put
$$
u_t=u\circ\Phi_t^{-1}=u\circ\Phi_{-t}.
$$
Then $\|u_t\|=\|u\|$, $u_t$ is antisymmetric, $\langle f\rangle_{u_t}=\langle f\circ\Phi_t\rangle_u$ for every measurable $f\ge0$, and if $\rho$ is a density of $u$ then $\langle\sum_kf(y_k)\rangle_{u_t}=\int\rho\,(f\circ\varphi_t)$. Since $\Phi_{-t}$ is smooth with bounded derivatives, $u_t$ is in $H^1$ when $u$ is, and since the Coulomb terms of (10.13) are $\Delta$-bounded with relative bound zero ((S1) of Section 2.7), hence form-bounded by the kinetic energy, $u_t$ is in the form domain when $u$ is. If $u$ has no spectator in $B(c,b)$ and $Ct\le b/2$, then by Lemma 10.29(a) $u_t$ has no spectator in $B(c,b/2)$. By (10.13), for such $u$ with density $\rho$,
$$
q[u_t]-q[u]=\big(\mathcal T[u_t]-\mathcal T[u]\big)+\langle \mathcal W\circ\Phi_t-\mathcal W\rangle_u+\Big\langle\sum_k\big(G_l(\varphi_ty_k-c)-G_l(y_k-c)\big)\Big\rangle_u+\int\rho\,(V-V\circ\varphi_t), \tag{10.21}
$$
every term being finite.

**Lemma 10.33 (kinetic energy).** $\mathcal T[u_t]-\mathcal T[u]\le(\varepsilon_t+\tfrac12\varepsilon_t^2)\,T_{B(c,2D)}[u]$, with $\varepsilon_t=e^{\varkappa|t|}-1$.

*Proof.* For smooth $u$, $\nabla_ku_t(Y)=D\varphi_{-t}(y_k)^{\!\top}(\nabla_ku)(\Phi_{-t}Y)$. If $y_k\notin B(c,2D)$ then $D\varphi_{-t}(y_k)=I$; otherwise $|D\varphi_{-t}(y_k)|\le1+\varepsilon_t$ by Lemma 10.29(b). Since $y_k\in B(c,2D)$ exactly when $\varphi_{-t}y_k\in B(c,2D)$,
$$
|\nabla_ku_t(Y)|^2\le\Big(1+\big((1+\varepsilon_t)^2-1\big)\mathbf 1\{(\Phi_{-t}Y)_k\in B(c,2D)\}\Big)|\nabla_ku(\Phi_{-t}Y)|^2 .
$$
Sum over $k$, integrate and change variables $Y\mapsto\Phi_tY$; then multiply by $\tfrac12$. The inequality passes to the form domain by density, both sides being continuous in the $H^1$ norm. $\square$

Lean: `kinetic_transport` (TransportKinetic).

#### The pair energy

Let $\mathcal E_\eta(Y)=(8\pi)^{-1}\int_{Q_l}|E_Y|^2$, where $E_Y=-\nabla u_Y$ and $u_Y$ is the periodic solution of $-\Delta u_Y=4\pi\mu_Y$, $\mu_Y=\sum_i\eta(\cdot-y_i)-n/|Q_l|$; thus $\operatorname{div}E_Y=4\pi\mu_Y$, and $\mathcal F_{2D+r_\eta}(Y)=\int_{B(c,2D+r_\eta)}|E_Y|^2$. The short kernel of Proposition 5.5 is $w_\eta=k^l_{\eta*\eta}$: by Lemma 10.31 it is nonnegative, vanishes at distance $\ge2r_\eta$ from $l\Lambda$, and for $|y|$ less than half the shortest nonzero vector of $l\Lambda$
$$
w_\eta(y)=\frac1{|y|}-u_\eta(|y|),\qquad u_\eta(|y|)=\int(\eta*\eta)(z)\max(|y|,|z|)^{-1}dz ,
$$
where $u_\eta$ is nonincreasing and bounded by $B_\eta=u_\eta(0)$; $w_\eta$ itself is nonincreasing in $|y|$.

**Lemma 10.34 (self-subtraction).** For every configuration $Y$ of distinct points,
$$
\mathcal W(Y)=\mathcal E_\eta(Y)+\sum_{i<k}w_\eta(y_i-y_k)-e'_{l,n},
$$
where $e'_{l,n}=\tfrac n2(G_l*\eta*\eta)(0)+\tfrac{2\pi}3m_2(\eta*\eta)\,\tfrac{n(n-1)}{2|Q_l|}$ depends only on $l$, $n$ and $\eta$.

*Proof.* By (10.18) with $\mu=\eta*\eta$, $G_l=G_l*\eta*\eta+w_\eta-\tfrac{2\pi}3m_2(\eta*\eta)/|Q_l|$ off $l\Lambda$. Since $\int_{Q_l}G_l=0$, integrating by parts gives $\mathcal E_\eta(Y)=\tfrac12\int u_Y\mu_Y=\tfrac12\sum_{i,k}(G_l*\eta*\eta)(y_i-y_k)$. Sum the first identity over the pairs $i<k$ and insert the second. $\square$

Lean: `greenSplit_of_greenSmear`, `selfSubtraction` (SelfSubtraction).

**Lemma 10.35 (moving smear).** Let $v$ be a smooth divergence-free field on $\mathbb R^3$ that is zero outside the open ball $B(c,R')$ (its support may meet the sphere $|\theta-c|=R'$), with $|Dv|\le \varkappa$, let $\varphi_t$ be its flow, assume that $B(c,R'+r_\eta)$ embeds in $Q_l$, and let $\varepsilon=e^{\varkappa|t|}-1\le1$. Then for every configuration $Y$
$$
\mathcal E_\eta(\Phi_tY)-\mathcal E_\eta(Y)\le C\big(\varepsilon F+\varepsilon\sqrt{FQ}+\varepsilon^2Q\big),\qquad
F=\int_{B(c,R'+r_\eta)}|E_Y|^2,\quad Q=\int_{B(c,R'+r_\eta)}N_{B(\theta,2r_\eta)}(Y)^2\,d\theta,
$$
with $C$ depending only on $\eta$.

*Proof.* (i) *Minimum field.* If $E'\in L^2(Q_l;\mathbb R^3)$ has weak divergence $4\pi\mu_{Y'}$, then $\mathcal E_\eta(Y')\le(8\pi)^{-1}\|E'\|^2$. Indeed $E'-E_{Y'}$ is weakly divergence-free and $E_{Y'}=-\nabla u_{Y'}$ with $u_{Y'}$ smooth, so $\int E_{Y'}\cdot(E'-E_{Y'})=0$ and $\|E'\|^2=\|E_{Y'}\|^2+\|E'-E_{Y'}\|^2$.

(ii) *Piola transport.* For a vector field $F$ put $\Pi_\tau F=(D\varphi_\tau\,F)\circ\varphi_\tau^{-1}$. Since $\det D\varphi_\tau=1$, a change of variables gives $\int\nabla\Psi\cdot\Pi_\tau F=\int\nabla(\Psi\circ\varphi_\tau)\cdot F$ for every $C^1$ function $\Psi$. Moreover $\Pi_\tau F=F$ outside $B(c,R')$, and $\int_B|\Pi_\tau F|^2\le e^{2\varkappa|\tau|}\int_B|F|^2$ for $B=B(c,R'+r_\eta)$, which $\varphi_\tau$ maps onto itself.

(iii) *The moving-smear current.* Let
$$
j_s(\theta)=\sum_i\eta(\theta-\varphi_sy_i)\big(v(\varphi_sy_i)-v(\theta)\big),\qquad p=\int_0^t\Pi_{t-s}j_s\,ds .
$$
We claim that for every $C^1$ function $\Psi$
$$
\int\nabla\Psi\cdot p=\sum_i\int\eta(\theta-\varphi_ty_i)\Psi(\theta)\,d\theta-\sum_i\int\eta(\theta-y_i)\Psi(\varphi_t\theta)\,d\theta . \tag{10.22}
$$
Put $f(\sigma)=\sum_i\int\eta(h)\,\Psi\big(\varphi_{t-\sigma}(\varphi_\sigma y_i+h)\big)dh$; then $f(t)$ and $f(0)$ are the two terms on the right. Differentiating $\varphi_\tau\circ\varphi_h=\varphi_{\tau+h}$ in $h$ gives $\partial_\tau\varphi_\tau(x)=D\varphi_\tau(x)v(x)$, so for $x(\sigma)=\varphi_\sigma y_i+h$, whose velocity is $v(\varphi_\sigma y_i)$,
$$
\frac d{d\sigma}\varphi_{t-\sigma}(x(\sigma))=D\varphi_{t-\sigma}(x(\sigma))\big(v(\varphi_\sigma y_i)-v(x(\sigma))\big).
$$
Hence, with $\theta=\varphi_\sigma y_i+h$, $f'(\sigma)=\int\nabla(\Psi\circ\varphi_{t-\sigma})\cdot j_\sigma=\int\nabla\Psi\cdot\Pi_{t-\sigma}j_\sigma$ by (ii), and integrating over $\sigma\in[0,t]$ gives (10.22).

(iv) *Size of the current.* Where $\eta(\theta-\varphi_sy_i)\ne0$, $|v(\varphi_sy_i)-v(\theta)|\le \varkappa r_\eta$, so $|j_s(\theta)|\le\|\eta\|_\infty \varkappa r_\eta\,N_{B(\theta,r_\eta)}(\Phi_sY)$, and $j_s=0$ outside $B(c,R'+r_\eta)$. If $\varphi_sy_i\in B(\varphi_{s-t}\theta,r_\eta)$ then $y_i\in B(\varphi_{-t}\theta,e^{\varkappa|s|}r_\eta)\subset B(\varphi_{-t}\theta,2r_\eta)$, because $\varphi_{-s}$ is $e^{\varkappa|s|}$-Lipschitz. With $|(\Pi_{t-s}j_s)(\theta)|\le e^{\varkappa|t-s|}|j_s(\varphi_{s-t}\theta)|$ and $\varkappa|t|\le\varepsilon$ this gives
$$
|p(\theta)|\le2\varepsilon\|\eta\|_\infty r_\eta\,N_{B(\varphi_{-t}\theta,2r_\eta)}(Y),
$$
and $p=0$ outside $B(c,R'+r_\eta)$. Changing variables $\theta\mapsto\varphi_t\theta$, $\|p\|^2\le4\varepsilon^2\|\eta\|_\infty^2r_\eta^2\,Q$.

(v) *The trial field.* Let $E'=\Pi_tE_Y-4\pi p$. By (ii), $\int\nabla\Psi\cdot\Pi_tE_Y=\int\nabla(\Psi\circ\varphi_t)\cdot E_Y=-4\pi\int(\Psi\circ\varphi_t)\mu_Y$, and the background term is unchanged because $\varphi_t$ preserves volume. Adding $-4\pi$ times (10.22) gives $\int\nabla\Psi\cdot E'=-4\pi\int\Psi\,\mu_{\Phi_tY}$, so $E'$ has weak divergence $4\pi\mu_{\Phi_tY}$. By (i), (ii) and (iv),
$$
8\pi\,\mathcal E_\eta(\Phi_tY)\le\|E'\|^2\le\|E_Y\|^2+\big((1+\varepsilon)^2-1\big)F+8\pi(1+\varepsilon)\sqrt F\,\|p\|+16\pi^2\|p\|^2 ,
$$
the cross term being supported in $B(c,R'+r_\eta)$. This is the claim. $\square$

Lean: `smearEnergy_le` (MinimumField); `piola_test`, `movingCurrent_bound` (MovingSmearDeriv); `movingSmear_single`, `smearCorrection_test` (MovingSmearIdentity); `smearCorrection_bound`, `piola_energy` (MovingSmearBound); `trialField_admissible` (MovingSmearFieldDiv); `trialField_energy`, `movingSmear_comparison` (MovingSmearField). The Lean bound on $p$ goes through Cauchy–Schwarz in time; the pointwise bound in (iv) gives the same estimate.

**Lemma 10.36 (pair energy).** For $|\alpha|\le1$, $1\le\ell\le D$, $0\le t\le \bar t$ and every configuration $Y$ of distinct points,
$$
\mathcal W(\Phi_tY)-\mathcal W(Y)\le C\varepsilon_t\big(\mathcal F_{2D+r_\eta}+\mathcal N_{2D+r_\eta}+\mathcal P_{2D}\big)(Y).
$$

*Proof.* Since $\varphi_t$ is injective, $\Phi_tY$ is again a configuration of distinct points. Apply Lemma 10.34 at $Y$ and at $\Phi_tY$; the constants cancel. For the field energy use Lemma 10.35 with $R'=2D$: then $F=\mathcal F_{2D+r_\eta}$, and $Q\le\mathcal N_{2D+r_\eta}$ because $2r_\eta\le5r_\eta$; also $\sqrt{FQ}\le(F+Q)/2$ and $\varepsilon_t^2\le\varepsilon_t$. For the short pairs, consider $i<k$. If neither $y_i$ nor $y_k$ lies in $B(c,2D)$, both are fixed. If, say, $y_i\in B(c,2D)$ and $|y_i-y_k|\ge4r_\eta$, then $|\varphi_ty_i-\varphi_ty_k|\ge4r_\eta/(1+\varepsilon_t)\ge2r_\eta$ (by Lemma 10.29(b) when $y_k\in B(c,2D+4r_\eta)$, and because $y_k$ is fixed and $\varphi_ty_i\in B(c,2D)$ otherwise), so both kernel values vanish. If $r=|y_i-y_k|<4r_\eta$, then $|\varphi_ty_i-\varphi_ty_k|\ge r/(1+\varepsilon_t)$, and since $w_\eta$ and $u_\eta$ are nonincreasing,
$$
w_\eta(\varphi_ty_i-\varphi_ty_k)\le\frac{1+\varepsilon_t}r-u_\eta\Big(\frac r{1+\varepsilon_t}\Big)\le\frac{1+\varepsilon_t}r-u_\eta(r)=w_\eta(r)+\varepsilon_t\big(w_\eta(r)+u_\eta(r)\big)\le w_\eta(r)+\varepsilon_t\big(w_\eta(r)+B_\eta\big).
$$
Summing, the short pair sum grows by at most $\varepsilon_t(\mathcal P_{2D}+B_\eta\,\Pi)$, where $\Pi$ is the number of pairs with a member in $B(c,2D)$ at distance less than $4r_\eta$. For such a pair and every $v\in B(y_i-c,r_\eta)\subset B(0,2D+r_\eta)$ both members lie in $B(c+v,5r_\eta)$, and a ball containing $N$ points contains at most $N^2/2$ pairs; averaging over $v$ gives $\Pi\le\big(2|B(0,r_\eta)|\big)^{-1}\mathcal N_{2D+r_\eta}$. $\square$

Lean: `shortPair_transport`, `pairCount_le_countBudget` (ShortPairTransport); `pairEnergy_transport`, `pairEnergy_transport_of_greenSmear` (PairTransport); with Lemma 10.33, `column_transport` (TransportColumn).

#### The interaction with the electron at $c$

Since $Q_l=\mathbb R^3/l\Lambda$, the Green functions satisfy $G_l(x)=l^{-1}G(x/l)$: both sides have mean zero and the same Laplacian. Writing $G(x)=|x|^{-1}+h(x)$ with $h$ smooth on the ball of radius $r_Q$ (half the length of the shortest nonzero vector of $\Lambda$), we get
$$
|\nabla G_l(x)|\le|x|^{-2}+C\,l^{-2}\qquad(|x|\le lr_Q/2). \tag{10.23}
$$

**Lemma 10.37 (tag term).** Let $\|u\|=1$, let $u$ have no spectator in $B(c,b)$, and let $|\alpha|\le1$, $1\le\ell\le D$ and $0\le t\le \bar t$. Then
$$
\Big\langle\sum_k\big(G_l(\varphi_ty_k-c)-G_l(y_k-c)\big)\Big\rangle_u\le C\,t\Big(\big\langle\mathcal N_{2D+r_\eta}\big\rangle_u^{1/2}+l^{-2}\langle N_{2D}\rangle_u\Big).
$$

*Proof.* Only spectators in $B(c,2D)$ move. For such a spectator $|y_k-c|\ge b$ and $|\varphi_ty_k-y_k|\le Ct\le b/2$ by (10.17), so the segment from $y_k$ to $\varphi_ty_k$ stays at distance at least $|y_k-c|/2$ from $c$. It also lies in $\overline B(c,2D)$, which is convex and mapped onto itself by $\varphi_t$ (Lemma 10.29), and $2D<lr_Q/2$ because every nonzero vector of $l\Lambda$ is longer than $8D$. So by (10.23) the $k$-th term is at most $Ct\big(4|y_k-c|^{-2}+Cl^{-2}\big)$. For $|y-c|\ge b$ and $|v-(y-c)|<r_\eta$ we have $|y-c|^{-2}\le C(1+|v|)^{-2}$, with $C$ depending on $b$ and $r_\eta$. Averaging over $v\in B(y_k-c,r_\eta)\subset B(0,2D+r_\eta)$ and summing over $k$,
$$
\sum_{y_k\in B(c,2D)}|y_k-c|^{-2}\le C\int_{B(0,2D+r_\eta)}(1+|v|)^{-2}N_{B(c+v,5r_\eta)}(Y)\,dv\le C\,\big\|(1+|\cdot|)^{-2}\big\|_{L^2(\mathbb R^3)}\,\mathcal N_{2D+r_\eta}(Y)^{1/2}.
$$
The $L^2$ norm is finite. Take $\langle\cdot\rangle_u$ and use $\langle\mathcal N^{1/2}\rangle_u\le\langle\mathcal N\rangle_u^{1/2}$. $\square$

Lean: `tag_transport` (TransportColumnTag), `supercellGreen_fderiv_le` (TransportNuclearPotential).

#### Local neutrality

**Lemma 10.38 (local neutrality).** Let $D\ge1$, $\|u\|=1$, and let $\rho$ be a density of $u$. Then
$$
\int\chi_D^2\,\rho\ \ge\ \rho_{\rm ion}D^3\int\chi^2-C\Big(D^{1/2}\big\langle\mathcal F^{\rm res}_{2D+r_\eta}\big\rangle_u^{1/2}+D^{-1}\big\langle N_{2D+r_\eta}\big\rangle_u+D^2\Big).
$$

*Proof.* Fix a configuration $Y$ and add the electron at $c$. Let $\mu^{\rm res}=\sum_RZ_R\,\eta(\cdot-R)-\eta(\cdot-c)-\sum_k\eta(\cdot-y_k)$, the sum over the nuclei of one supercell, and $\Phi$ the periodic solution of $-\Delta\Phi=4\pi\mu^{\rm res}$; this is possible because $\int_{Q_l}\mu^{\rm res}=ql^3-N=0$, and $\mathcal F^{\rm res}_{2D+r_\eta}=\int_{B(c,2D+r_\eta)}|\nabla\Phi|^2$. Let $\psi=\chi_D^2$, supported in $B(c,2D)$, with $|\nabla\psi|\le C/D$ and $\|\nabla\psi\|_{L^2}=D^{1/2}\|\nabla\chi^2\|_{L^2}$. Gauss' law and Cauchy–Schwarz give
$$
\Big|\int\psi\,\mu^{\rm res}\Big|=\frac1{4\pi}\Big|\int\nabla\psi\cdot\nabla\Phi\Big|\le C D^{1/2}\big(\mathcal F^{\rm res}_{2D+r_\eta}\big)^{1/2}.
$$
Replacing a smeared unit charge at $x$ by a point charge changes its $\psi$-weight by at most $r_\eta\|\nabla\psi\|_\infty\le C/D$, and only if $x\in B(c,2D+r_\eta)$. That ball contains at most $CD^3$ nuclei, so
$$
\sum_k\psi(y_k)+\psi(c)\ \ge\ \sum_RZ_R\,\psi(R)-CD^{1/2}\big(\mathcal F^{\rm res}_{2D+r_\eta}\big)^{1/2}-\frac CD\big(N_{2D+r_\eta}(Y)+1\big)-CD^2 .
$$
For the nuclear sum, choose a fundamental domain $Q_0$ of $\Lambda$ containing the motif. For each $\gamma\in\Lambda$, $\sum_aZ_a\psi(R_a+\gamma)$ and $\rho_{\rm ion}\int_{\gamma+Q_0}\psi$ are both $q$ times an average of $\psi$ over $\gamma+\overline Q_0$, so they differ by at most $q\operatorname{diam}(Q_0)C/D$; at most $CD^3$ cells meet $B(c,2D)$. Hence $\sum_RZ_R\psi(R)\ge\rho_{\rm ion}\int\psi-CD^2=\rho_{\rm ion}D^3\int\chi^2-CD^2$. Finally $\psi(c)=1$, $\langle\sum_k\psi(y_k)\rangle_u=\int\psi\rho$, and $\langle(\mathcal F^{\rm res})^{1/2}\rangle_u\le\langle\mathcal F^{\rm res}\rangle_u^{1/2}$. $\square$

Lean: `column_local_neutrality` (TransportColumnTag); `local_neutrality_of_margin_budgets`, `nuclear_cutoff_sum` (LocalNeutrality); `cutoffCharge_gauss_ball` (LocalNeutralityGauss).

#### The endpoint comparison

Lemma 10.32 averages the nuclear potential at the reference endpoints $T_\alpha(\theta)=\theta+t\chi_D(\theta)Z_\alpha(\theta)$; the energy bound concerns the actual endpoints $\varphi_{\alpha,t}(\theta)$. By Lemma 10.29(c) they are at distance at most $\delta_t$.

**Lemma 10.39 (endpoints).** Let $1\le\ell\le D$, $r_0\le D$, $0<t\le \bar t$, and let $\rho\ge0$ satisfy $\rho\le C_2$ on $B(R,r_0)$ for every nucleus $R\in\overline B(c,2D+r_0)$ and $\int_{B(c,2D)}\rho\le M$. Then
$$
\int\!\!\int\rho(\theta)\,\big|V(\varphi_{\alpha,t}\theta)-V(T_\alpha\theta)\big|\,d\theta\,d\varsigma(\alpha)\le C\,\delta_t\,(M+1+D^3).
$$

*Proof.* Let $\vartheta$ be a smooth cutoff with $0\le\vartheta\le1$, equal to $1$ on $B(0,r_0/4)$ and supported in $B(0,r_0/2)$. Then
$$
V(\theta)=\sum_RZ_R\frac{\vartheta(\theta-R)}{|\theta-R|}+V_{\rm reg}(\theta),
$$
the sum over all nuclei of the crystal, where $V_{\rm reg}=\sum_aZ_a\big(G(\cdot-R_a)-\sum_{\lambda\in\Lambda}\vartheta(\cdot-R_a-\lambda)/|\cdot-R_a-\lambda|\big)$ is $\Lambda$-periodic and smooth: the inner sum is locally finite, each of its terms is singular only at its own nucleus, and near a nucleus $R\in R_a+\Lambda$ all terms are smooth except those belonging to $R$, which combine to $Z_a\big(G(\cdot-R)-|\cdot-R|^{-1}\big)+Z_a(1-\vartheta(\cdot-R))|\cdot-R|^{-1}$ (as $G$ is $\Lambda$-periodic), smooth because $G(x)-|x|^{-1}$ is smooth near $0$ (§2.1) and $\vartheta=1$ near $0$. Hence $V_{\rm reg}$ is Lipschitz with a constant $L$ independent of $l$. For $|u-u'|\le r_0/4$,
$$
\Big|\frac{\vartheta(u)}{|u|}-\frac{\vartheta(u')}{|u'|}\Big|\le|u-u'|\big(\varpi(u)+\varpi(u')\big),\qquad \varpi(u)=C\,\mathbf 1\{|u|<3r_0/4\}\,|u|^{-2}:
$$
both terms vanish if $|u|,|u'|\ge r_0/2$; otherwise $|u|,|u'|<3r_0/4$, and the difference is at most $|u-u'|\big(\|\nabla\vartheta\|_\infty|u|^{-1}+|u|^{-1}|u'|^{-1}\big)$, with $|u|^{-1}\le\tfrac34r_0|u|^{-2}$ and $|u|^{-1}|u'|^{-1}\le\tfrac12(|u|^{-2}+|u'|^{-2})$.

Fix $\alpha$ and $\theta$ and put $X=\varphi_{\alpha,t}\theta$, $Y=T_\alpha\theta$. Both equal $\theta$ unless $\theta\in B(c,2D)$, and $|X-Y|\le\delta_t\le r_0/4$ by (10.17). Hence
$$
|V(X)-V(Y)|\le\delta_t\,\mathbf 1_{B(c,2D)}(\theta)\Big(L+\sum_RZ_R\big(\varpi(X-R)+\varpi(Y-R)\big)\Big),
$$
and only nuclei $R\in\overline B(c,2D+r_0)$ contribute; there are at most $C(1+D^3)$ of them. The term $L$ contributes $\delta_tLM$. For the $X$ terms: $\varpi(\varphi_{\alpha,t}\theta-R)\ne0$ forces $|\theta-R|<3r_0/4+Ct\le r_0$, where $\rho\le C_2$, so $\int\rho(\theta)\varpi(\varphi_{\alpha,t}\theta-R)\,d\theta\le C_2\int \varpi=Cr_0C_2$ because $\varphi_{\alpha,t}$ preserves volume. For the $Y$ terms, Lemma 10.30 gives, with $s=t\chi_D(\theta)$,
$$
\int \varpi(T_\alpha\theta-R)\,d\varsigma(\alpha)=\int\nu(z)\varpi(\theta-R+sz)\,dz\le C\,\mathbf 1\{|\theta-R|<r_0\}\int_{|z|<1}|\theta-R+sz|^{-2}dz\le C\,\mathbf 1\{|\theta-R|<r_0\}\,|\theta-R|^{-2},
$$
since $\int_{|z|<1}|y+sz|^{-2}dz\le48\pi|y|^{-2}$ for all $y$ and $s\ge0$ (if $|y|\ge2s$ the integrand is at most $4|y|^{-2}$; if $|y|<2s$ the integral is at most $s^{-2}\int_{|u|<3}|u|^{-2}du=12\pi s^{-2}$). By Tonelli and $\rho\le C_2$ on $B(R,r_0)$, the $Y$ terms contribute at most $C\,C_2r_0$ per nucleus. $\square$

Lean: `endpoint_comparison` (TransportEndpoint), `nuclearPotential_regular_lipschitz_uniform` (TransportNuclearPotential).

#### Proof of Proposition 10.27

Let $A_0=\rho_{\rm ion}^2m_2(\nu)\int\chi^2$ and $c_*=A_0/2$. Let $C_Z$ be such that the nuclear charge in $\overline B(c,3D)$ is at most $C_ZD^3$ for $D\ge1$. Fix $t\in(0,\bar t]$ so small that
$$
\tfrac3{2\pi}\,c_\beta C_2C_Z\,t^\beta\le A_0/4 . \tag{10.24}
$$
For $D\ge\max(1,r_0)$ put $\ell=\sqrt D$, so $1\le\ell\le D$ and, by (10.17), $\varepsilon_t\le Ct/\sqrt D$ and $\delta_t\le C(t+t^2)D^{-1/2}$. Assume the hypotheses of Proposition 10.27, use $1+D^3\le2D^3$, and recall that $l$ satisfies the chart condition: every nonzero vector of $l\Lambda$ is longer than $8D$, so $l^{-2}\le CD^{-2}$.

*Step 1: one coefficient vector.* Let $|\alpha|<1$ and $w_t=w\circ\Phi_{\alpha,-t}$. By (10.17) and the hole of $w$, $w_t$ has no spectator in $B(c,b/2)$, so hypothesis 3 gives $q[w_t]\ge-C_b$. In (10.21), $q[w]\le C_H$; Lemma 10.33 and hypothesis 4 bound the kinetic change by $C\varepsilon_tD^3$; Lemma 10.36, integrated against $|w|^2$ (configurations with two coinciding points form a null set), bounds the pair change by $C\varepsilon_tD^3$; Lemma 10.37 bounds the tag change by $Ct(D^{3/2}+D^3l^{-2})\le CtD^{3/2}$. Hence
$$
\int\rho\,(V\circ\varphi_{\alpha,t})\le\int\rho\,V+E_1,\qquad E_1=C_b+C_H+CtD^{5/2}+CtD^{3/2}. \tag{10.25}
$$
Here $\int\rho\,|V|=\langle\sum_k|V(y_k)|\rangle_w$ is finite because $V$ is $\Delta$-bounded with relative bound zero ((S1) of Section 2.7), hence form-bounded by the kinetic energy.

*Step 2: average over $\alpha$.* The set $|\alpha|=1$ is $\varsigma$-null. Average (10.25) over $\varsigma$ and apply Lemma 10.39, whose hypotheses hold by (10.15) (since $2D+r_0\le3D$) with $M=\langle N_{2D}\rangle_w\le2C_PD^3$:
$$
\int\!\!\int\rho\,(V\circ T_\alpha)\,d\varsigma(\alpha)\le\int\rho\,V+E_1+E_2,\qquad E_2=C\delta_tD^3\le C(t+t^2)D^{5/2}.
$$

*Step 3: the isotropic gain.* Integrate (10.19) against $\rho$ (Tonelli; the nuclei form a null set) and use (10.20) for each nucleus of $\overline B(c,3D)$:
$$
\frac{2\pi}3\rho_{\rm ion}m_2(\nu)\,t^2\int\chi_D^2\rho\ \le\ E_1+E_2+\frac{2\pi}3t^2\sum_{R\in\overline B(c,3D)}Z_R\rho(R)+c_\beta C_2C_Z\,t^{2+\beta}D^3 .
$$

*Step 4: local neutrality.* By Lemma 10.38 and hypothesis 4, $\int\chi_D^2\rho\ge\rho_{\rm ion}D^3\int\chi^2-CD^2$. Insert this, divide by $\tfrac{2\pi}3t^2$, and use (10.24):
$$
A_0D^3\le\sum_{R\in\overline B(c,3D)}Z_R\rho(R)+\frac{A_0}4D^3+CD^2+\frac{3}{2\pi t^2}(E_1+E_2).
$$

*Step 5: choice of $D_0$.* With $t$ fixed, $CD^2+\tfrac3{2\pi t^2}(E_1+E_2)\le C_t(1+D^{5/2})$, with $C_t$ independent of $D$, $l$, $\Gamma$, $c$ and $w$. Choose $D_0\ge\max(1,r_0)$ with $C_t(1+D^{5/2})\le\tfrac{A_0}4D^3$ for $D\ge D_0$. Then $\sum_{R\in\overline B(c,3D)}Z_R\rho(R)\ge\tfrac{A_0}2D^3=c_*D^3$. $\square$

The order of choices is: the fixed constants of Proposition 10.27; then $\bar t$ and $t$; then $\ell=\sqrt D$ and $D\ge D_0$; then $l$, $\Gamma$, $c$ and $w$. All error terms are $O(D^{5/2})$ against the gain $A_0D^3$; the gain constant $c_*$ depends only on the motif.

Lean: `signed_transport_of_inputs` (SignedTransport), with the one-vector bound `signedTransport_coeff_bound` and the averaged inequality `signedTransport_lintegral_core` (SignedTransportCore).

#### The contradiction

**Proof of [CONTACT].** Suppose a bad sequence exists, and take the data of [RETAINED] (§10.1). Fix $D\ge D_0$ from Proposition 10.26; the closed ball $\overline B(c,3D)$ contains finitely many nuclei. For each such nucleus $R\ne c$ and each $0<\rho\le r_0/2$, Lemma 10.25 and (10.1) give
$$
\rho_{w_j}(R)=\frac{\kappa_j(R)}{\|z_j\|^2}\le\frac{\tau_j(R,\rho)+C\rho^{1/7}}{\kappa_*^2},
$$
and $\tau_j(R,\rho)\to0$ by Proposition 10.1. Letting $j\to\infty$ and then $\rho\to0$ gives $\rho_{w_j}(R)\to0$; the term at $c$ vanishes. So the finite sum of Proposition 10.26 tends to zero, which contradicts the lower bound $c_*D^3>0$. Hence there is no bad sequence, and [CONTACT] follows by Lemma 4.2. $\square$

Lean: `contact_contradiction_modulus` (ContactModulus), `cold_contact_from_inputs` (ContactFromInputs).

