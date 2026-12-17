# Ideal crystals at positive temperature

We prove Theorem 1, stated in Section 1. The proof is self-contained apart from standard results of analysis, which are named where they are used and listed in Section 13. Selected Lean declarations are given for comparison. Where the Lean proof takes a different route through a step, the text says so. All Lean names are in the namespace `ThermalCrystals`, which is omitted below; `PhysicalBoundary.` and `ContinuumTarget.` are written in full where they occur.

## Contents

1. Theorem
2. Relation to prior work
3. Setting and notation
4. Plan of the proof
5. One-body facts
6. The supercell Gibbs states
7. A positive floor for the density
8. Local particle counts have an exponential moment
9. The tagged Hessian
10. The signed Ward equation and the limit density
11. The inverse problem for a positive $W^{2,2}$ density
12. Proof of Theorem 1
13. Standard results used

## 1. Theorem

Units are atomic (Hartree): the kinetic energy of one electron is $\tfrac12|\nabla\psi|^2$.

**Theorem 1 (positive temperature).** Fix a Bravais lattice $\Lambda\subset\mathbb R^3$, a neutral motif (finitely many point nuclei at sites $R_a$ distinct modulo $\Lambda$, with charges $Z_a>0$ and $q=\sum_aZ_a$ a positive integer) and an inverse temperature $\beta>0$.

1. A density limit of the supercell Gibbs states exists.
2. Let $\nu$ be any density limit. Then $\nu=n\,dx$ for a continuous function $n$ on the primitive cell $Q$ with $\min_Q n>0$, $\int_Qn\,dx=q$ and $n\in W^{2,2}(Q)$.
3. There exists a real periodic potential $v$ such that $n$ is the Brillouin-zone average of the Fermi–Dirac densities, with both spins, of the Bloch Hamiltonians $-\tfrac12\Delta+v$ at inverse temperature $\beta$ and chemical potential $0$.
4. This $v$ lies in $L^2(Q)$, in the Kato class and in weak $L^3(Q)$. Its fibre forms have form domain $H^1(Q)$. Moreover $v-\Delta n/(4n)\in L^3(Q)$ and $v+V\in L^3(Q)$, where $V$ is the periodic potential of the nuclei.
5. For every $\mu\in\mathbb R$, no potential in $L^3(Q)$ represents $n$ at $(\beta,\mu)$.

The Lean statement of the whole theorem is `PhysicalBoundary.positive_temperature_representation` in the module `PositiveTemperature`. Its only hypotheses are the lattice, the finite neutral motif and $0<\beta$. It proves Part 1, the passage to the limit of Section 10 (`PhysicalBoundary.GibbsWardPassage`), and Parts 2–5 for every density limit and every square-integrable periodic Green function $G$ used to write $V$. The mean-zero $G$ is unique up to null sets, so this is one potential $V$. Two corollaries quantify over every crystal and keep less. `PhysicalBoundary.positive_temperature_weakL3_boundary` states, for every density limit, that it has a continuous density with a positive lower bound and $q$ electrons per cell, that a potential in weak $L^3$ represents it at $(\beta,0)$, and that no potential in $L^3$ represents it at any chemical potential. `PhysicalBoundary.positive_temperature_weakL3_boundary_with_residual` adds that the Laplacian of the density is in $L^2$ and that $v-\Delta n/(4n)\in L^3$.

Constants written $C,c$ may depend on $\Lambda$, the motif and $\beta$, and change from line to line. They never depend on the supercell size $l$. Symbols introduced inside a proof are local to that proof.

## 2. Relation to prior work

Duboscq and Pinaud ([J. Funct. Anal. 281 (2021) 109169](https://doi.org/10.1016/j.jfa.2021.109169), Theorem 2.1 and the remarks after it) proved the following for one-body density operators on $L^2(\mathbb R^d)$ with Boltzmann entropy. Every density $n>0$ with $\sqrt n\in H^1$ and finite entropy is the density of a unique free-energy minimiser, whose logarithm is the operator of a density-relative quadratic form. They remark that the Fermi–Dirac case follows in the same way. The formula $v=\Delta n/(4n)+(e-\tau)/n$ of Corollary 5.5, which drives Section 11, is therefore known in substance, from their work and from the earlier quantum-hydrodynamic work of Méhats and Pinaud and of Degond, Méhats and Ringhofer. In a companion paper ([J. Stat. Phys. 185 (2021)](https://doi.org/10.1007/s10955-021-02824-z)), Duboscq and Pinaud proved existence and uniqueness of the many-body entropy minimiser with prescribed local density, current and energy on $\mathbb R^d$ with confinement.

Eschrig ([Phys. Rev. B 82 (2010) 205120](https://doi.org/10.1103/PhysRevB.82.205120)) proved that the density map of grand-canonical states on the three-torus is injective on its range for potentials in $L^{3/2}$. He identified the existence of a local exchange–correlation potential as an open question.

In one dimension, Sutter, Penz, Ruggenthaler, van Leeuwen and Giesbertz ([J. Phys. A 59 (2026) 055201](https://doi.org/10.1088/1751-8121/ae38a5), Theorem 1) solved the representability problem for canonical Gibbs states on the torus, for any interaction that satisfies a KLMN bound. Every strictly positive density in $H^1$ is the Gibbs density of a unique potential in $H^{-1}$, modulo constants, and the thermal functional is Gâteaux differentiable exactly there. Their method rests on the embedding $H^1\subset L^\infty$ of one dimension.

On lattices with a bounded kinetic operator, Chayes, Chayes and Ruskai ([J. Stat. Phys. 38 (1985) 497–518](https://doi.org/10.1007/BF01010474), Theorems 3.2 and 4.2) characterised the densities of Gibbs states by positivity, normalisation, the Pauli bound and finite entropy, and proved that the representing potential is unique.

For regularity, Fournais and Sørensen ([J. reine angew. Math. 775 (2021)](https://doi.org/10.1515/crelle-2020-0047), Theorem 1.10) proved pointwise derivative bounds for the densities of atomic and molecular eigenfunctions, with second derivatives in $L^p_{\rm loc}$ for $p<3$; the exponent is sharp at a nucleus where the density does not vanish. Form closure for form-small perturbations is standard (Albeverio and Ma, [J. Funct. Anal. 99 (1991) 332–356](https://doi.org/10.1016/0022-1236%2891%2990044-6), Theorem 4.3).

The present work treats the three-dimensional continuum with Coulomb interactions, through the thermodynamic limit of supercell Gibbs states. Many-body estimates that are uniform in the volume give limit densities with $\Delta n+4Vn\in L^3$, a periodic thermal counterpart of the sharp exponent $p=3$ for second derivatives at a nucleus (Fournais and Sørensen, above); the one-body inverse then gives a Kato-class potential that differs from $-V$ by a function in $L^3$, and this excludes every $L^3$ potential.

## 3. Setting and notation

**Cells.** $Q=\mathbb R^3/\Lambda$ is the primitive cell, with Lebesgue measure $dx$ and volume $|Q|$. For an integer $l\ge1$ the supercell is the torus $Q_l=\mathbb R^3/l\Lambda$. It holds the $l^3$ translates $R_a+\lambda$, $\lambda\in\Lambda/l\Lambda$, of the motif, and $N=ql^3$ electrons. Functions on $Q$ are identified with $\Lambda$-periodic functions on $\mathbb R^3$.

**Green function.** $G_l$ is the periodic Green function of $Q_l$ with mean zero: $\int_{Q_l}G_l=0$ and $-\Delta G_l=4\pi(\delta_0-|Q_l|^{-1})$ on $Q_l$. These two conditions fix every Fourier coefficient, so $G_l$ is unique; it exists in Lean as `periodicGreen_exists` (PeriodicGreenSymbol). Write $G=G_1$. Then $G_l(x)=l^{-1}G(x/l)$, since both sides have the same $-\Delta$ and mean zero. Hence near the origin $G_l(x)=1/|x|+O(1)$ uniformly in $l$ on fixed balls, and $G_l\ge-C/l$. The periodic nuclear potential is
$$
V(x)=\sum_aZ_aG(x-R_a).
$$
Summing $G_l$ over the $l^3$ translates gives $G$: $\sum_{\lambda\in\Lambda/l\Lambda}G_l(x-\lambda)=G(x)$. Hence the nuclei of the supercell create the potential $V$ at every electron. (Lean: `IsPeriodicGreen`, `PhysicalBoundary.nuclear`, `PhysicalBoundary.bare_nuclear_fold`.)

**Hamiltonian.** On $L^2(Q_l\times\{\uparrow,\downarrow\})^{\wedge N}$, or on one sector of fixed spin counts,
$$
H_l=\sum_{i=1}^N\Bigl(-\tfrac12\Delta_i-V(x_i)\Bigr)+\sum_{i<j}G_l(x_i-x_j).
$$
Write $T=-\frac12\sum_i\Delta_i$ for its kinetic part. This is the mean-zero (conducting Ewald) Coulomb energy of the neutral supercell, without the nuclear–nuclear energy, which is a constant and does not change the Gibbs state. (Lean: `PhysicalBoundary.coulomb`, `PhysicalBoundary.GibbsCell`.)

**Gibbs states.** The supercell Gibbs state is $\Gamma_l=e^{-\beta H_l}/\operatorname{Tr}e^{-\beta H_l}$, on the full antisymmetric space or on one fixed spin sector; the sector may depend on $l$. Section 6 shows that it exists. Concretely, $H_l$ has an orthonormal eigenbasis $\Psi_t$ with energies $E_t$, and $\Gamma_l=\sum_tw_t|\Psi_t\rangle\langle\Psi_t|$ with $w_t=e^{-\beta E_t}/\sum_se^{-\beta E_s}$. Expectations in $\Gamma_l$ are written $\langle\cdot\rangle_l$.

**Folded density.** The one-electron density of $\Gamma_l$ is a function on $Q_l$. Folding it onto $Q$ and dividing by the number of copies gives
$$
\rho_l(x)=\frac1{l^3}\sum_{\lambda\in\Lambda/l\Lambda}\ \sum_tw_t\sum_{i=1}^N\int|\Psi_t|^2\Big|_{x_i=x+\lambda}\,d(\text{other variables}),
\qquad \int_Q\rho_l\,dx=q .
$$
(Lean: `PhysicalBoundary.GibbsCell.primitiveMeasure`.)

**Density limits.** A finite measure $\nu$ on $Q$ is a *density limit* if there are strictly increasing sizes $l_1<l_2<\cdots$ and Gibbs states $\Gamma_{l_j}$ with $\int_Qf\rho_{l_j}\,dx\to\int_Qf\,d\nu$ for every continuous $f$ on $Q$. (Lean: `PhysicalBoundary.IsGibbsLimit`.)

**Tagged amplitude.** The proof works with one Hilbert-space-valued function whose squared norm is $\rho_l$. Let $\mathcal H$ be the Hilbert space of square-summable families indexed by an eigenstate $t$, an electron label $i$, a translate $\lambda$ and the spin of electron $i$, with values in $L^2$ of the other $N-1$ electrons. Define $F_l:\mathbb R^3\to\mathcal H$ by
$$
F_l(x)_{t,i,\lambda}=\sqrt{w_t/l^3}\ \Psi_t\big|_{x_i=x+\lambda},
$$
with $x+\lambda$ read in $Q_l$. A lattice shift of $x$ permutes the translate index, a unitary map of $\mathcal H$, so only scalar expressions such as $\|F_l\|^2$, $\|\nabla F_l\|^2$ and $\|D^2F_l\|^2$ descend to $Q$. Then $\rho_l(x)=\|F_l(x)\|^2$. Derivatives of $F_l$ in $x$ are derivatives of the eigenfunctions in the coordinate of the *tagged* electron $i$.

**Bloch representation.** Let $\Lambda^*=\{k:k\cdot\lambda\in2\pi\mathbb Z\text{ for all }\lambda\in\Lambda\}$ be the dual lattice and $B$ the Brillouin zone, the Voronoi cell of $\Lambda^*$ about $0$. For a real measurable periodic potential $v\in L^2(Q)$ and a quasi-momentum $k\in B$, the Bloch fibre is
$$
h_v(k)=\tfrac12(-i\nabla+k)^2+v\quad\text{on }L^2(Q),
$$
with eigenvalues $\varepsilon_1(k)\le\varepsilon_2(k)\le\cdots$ repeated with multiplicity and orthonormal eigenfunctions $\varphi_j(k)$ (Lemma 5.1). Write $D_k=\nabla+ik$ and $f_{\beta,\mu}(\varepsilon)=2/(1+e^{\beta(\varepsilon-\mu)})$, the Fermi–Dirac occupation with both spins. A density $n$ is *represented by $v$ at $(\beta,\mu)$* when
$$
n(x)=\frac1{|Q|}\,⨍_B\sum_jf_{\beta,\mu}(\varepsilon_j(k))\,|\varphi_j(k)(x)|^2\,dk
$$
for almost every $x$, where $⨍_B$ is the normalised integral over the zone and the eigenfunctions are normalised in $L^2(Q,dx/|Q|)$. Equivalently, $n=⨍_B\sum_jf_{\beta,\mu}(\varepsilon_j)|u_j|^2\,dk$ with $u_j=|Q|^{-1/2}\varphi_j$ normalised in $L^2(Q,dx)$, so $\int_Qn\,dx=⨍_B\sum_jf_{\beta,\mu}(\varepsilon_j(k))\,dk$. (Lean: `BlochFDRep`; the eigenbasis is `Eigenbasis`, the weak eigen-equation of the fibre form. Lean writes the zone in reduced coordinates $[0,1)^3$. The two zone averages agree, because $h_v(k+G)$ is unitarily equivalent to $h_v(k)$ for $G\in\Lambda^*$, through multiplication by $e^{-iG\cdot x}$, which leaves $|\varphi|^2$ unchanged.)

**Classes.** $v$ is in the Kato class if $\sup_x\int_{|y-x|<r}|v(y)|\,|x-y|^{-1}dy\to0$ as $r\to0$ (Lean: `Kato`). $v$ is in weak $L^3(Q)$ if $t^3|\{|v|>t\}|$ is bounded (Lean: `PhysicalBoundary.WeakCellL3`). $n\in W^{2,2}(Q)$ means $n\in L^2$ with distributional Laplacian in $L^2$ (Lean: `InW2p`, `IsLaplacian`).

## 4. Plan of the proof

The proof has a many-body half and a one-body half, joined by one equation.

**Many-body half (Sections 6–10).** All estimates hold for the actual Gibbs states $\Gamma_l$, with constants independent of $l$.

1. *Floor* (Section 7). Moving one electron at a time between nearby regions, and using detailed balance of the Gibbs state, shows that $\rho_l$ has a positive lower bound in the mean on every small ball.
2. *Counts* (Section 8). The number of electrons in a ball of fixed radius has an exponential moment $\langle e^{cn^{5/4}}\rangle_l\le C$. The proof compares the Gibbs state with a state in which a crowded ball is diluted.
3. *Hessian* (Section 9). The tagged amplitude satisfies $\int_Q\|D^2F_l\|^2dx\le C$. The proof transfers the tagged electron over a short distance, then absorbs the result with an integration by parts.
4. *Ward equation* (Section 10). The Gibbs state is stationary under smooth deformations of space. This gives an exact identity for $\nabla\Delta\rho_l$, which integrates (Sobolev–Poincaré) to an equation for $\Delta\rho_l$. With the Hessian bound, its right side is bounded in $L^3$ after the nuclear singularity is moved to the left:
$$
\|\Delta\rho_l+4V\rho_l\|_{L^3(Q)}\le C .
$$
Passing to a density limit gives a continuous $n\ge m>0$ with $\Delta n\in L^2$ and $\Delta n+4Vn\in L^3$.

**One-body half (Sections 5 and 11).**

5. *Inverse* (Section 11). Every continuous $n\ge m>0$ with $\Delta n\in L^2$ is represented at $(\beta,0)$ by some $v\in L^2$. The proof is a fixed-point argument for the orbital identity $\tfrac14\Delta n=vn+\tau-e$ of Section 5.
6. *Endpoint* (Section 12). The orbital identity gives $v-\Delta n/(4n)\in L^3$. With step 4, $v+V\in L^3$. A competitor $w\in L^3$ would give $\Delta n\in L^3$ by the same identity, hence $Vn\in L^3$. That is false at a nucleus, because $n$ has a positive floor and $V\sim Z_a/|x-R_a|$.

The Lean proof has the same shape. In the module `PositiveTemperature`: `PhysicalBoundary.gibbs_count_exp_moment` is step 2; `PhysicalBoundary.gibbsWeightedTaggedHessian_of_moment` is step 3; `PhysicalBoundary.gibbs_ward_passage` combines steps 1–4; `PhysicalBoundary.exists_gibbsLimit` gives existence of a limit; `PhysicalBoundary.direct_h2_residual_inverse` is step 5; `PhysicalBoundary.warm_endpoint_of_signed_limit` is step 6.

## 5. One-body facts

This section concerns a single fixed real potential $v\in L^2(Q)$. The proof of Theorem 2 in [ground-state.md](ground-state.md) also uses these lemmas.

**Lemma 5.1 (fibres of an $L^2$ potential).** Let $v\in L^2(Q)$ be real with $\|v\|_2\le b$.

1. For every $\delta>0$ there is $C_{\delta,b}$ with $\|vf\|_2\le\delta\|f\|_{H^2}+C_{\delta,b}\|f\|_2$ and $\int|v||f|^2\le\delta\|\nabla f\|_2^2+C_{\delta,b}\|f\|_2^2$ for all $f$.
2. Each fibre $h_v(k)$ is self-adjoint on $H^2(Q)$, its form domain is $H^1(Q)$, and its resolvent is compact.
3. Uniformly in $\|v\|_2\le b$ and $k\in B$: $\varepsilon_j(k)\ge cj^{2/3}-C$, and every normalised eigenfunction satisfies $\|\varphi\|_{H^2}\le C(1+|\varepsilon|)$.

*Proof.* (1) Split $f$ into Fourier modes with $|p|\le R$ and $|p|>R$. The low part has $\|f_{\le R}\|_\infty\le CR^{3/2}\|f\|_2$. The high part has $\|f_{>R}\|_\infty\le\sum_{|p|>R}|\hat f(p)|\le(\sum_{|p|>R}(1+|p|^2)^{-2})^{1/2}\|f\|_{H^2}\le CR^{-1/2}\|f\|_{H^2}$. Then $\|vf\|_2\le b\|f\|_\infty$. For the form, $\int|v||f|^2\le b\|f\|_4^2$ and $\|f\|_4^2\le\|f\|_2^{1/2}\|f\|_6^{3/2}\le\delta\|f\|_{H^1}^2+C_\delta\|f\|_2^2$ by Sobolev and Young. (2) follows from (1) by the Kato–Rellich and KLMN theorems; the resolvent is compact because $H^2\subset L^2$ is compact (Rellich). (3) By (1), $h_v(k)\ge\frac12h_0(k)-C$ as forms, so min–max and the free eigenvalue count (Weyl's law on the torus) give $\varepsilon_j(k)\ge cj^{2/3}-C$. From $h_v\varphi=\varepsilon\varphi$ and (1) with $\delta$ small, $\|\varphi\|_{H^2}\le C(\|\tfrac12D_k^2\varphi\|_2+\|\varphi\|_2)\le C(1+|\varepsilon|)$. $\square$

Lean: `formDom_iff_memH1_of_memLp_two` (form domain), `ForwardRegularity.weak_eigen_ball_bound` (graph bound), `ForwardRegularity.fd_polynomial_moment_ball` (the eigenvalue growth in the form used below).

**Lemma 5.2 ($L^2$ potentials are Kato).** If $v\in L^2(Q)$ then $\int_{|y-x|<r}|v(y)||x-y|^{-1}dy\le C\sqrt r\,\|v\|_{L^2(Q)}$ for $r\le1$ and all $x$. In particular $v$ is in the Kato class.

*Proof.* Cauchy–Schwarz with $\int_{|y|<r}|y|^{-2}dy=4\pi r$, and a ball of radius $r\le1$ meets a bounded number of translates of $Q$. $\square$

Lean: `kato_of_memLp` (for every $L^s$, $s>3/2$).

**Forward fields.** Fix $\beta>0$ and $\mu\in\mathbb R$. With $f_j=f_{\beta,\mu}(\varepsilon_j(k))$, define on $Q$
$$
r=\tfrac1{|Q|}⨍_B\sum_jf_j|\varphi_j|^2,\qquad
e=\tfrac1{|Q|}⨍_B\sum_jf_j\varepsilon_j|\varphi_j|^2,\qquad
\tau=\tfrac1{2|Q|}⨍_B\sum_jf_j|D_k\varphi_j|^2 .
$$
These sums depend only on the spectral projections of $h_v(k)$, not on the choice of eigenbasis inside degenerate eigenvalues. The density $r$ is the density *represented by $v$*.

**Lemma 5.3 (regularity of the forward fields).** $r$ and $e$ are bounded and continuous, and $\tau\in L^3(Q)$. On a ball $\|v\|_2\le b$ these bounds are uniform.

*Proof.* By Lemma 5.1(3), $f_j\le2e^{-\beta(cj^{2/3}-C-\mu)}$ and $\|\varphi_j\|_{H^2}\le C(1+|\varepsilon_j|)$. Since $H^2(Q)\subset C^0(Q)$ and $\|\nabla\varphi\|_6\le C\|\varphi\|_{H^2}$, the series for $r$ and $e$ converge uniformly and the series $\sum_jf_j|D_k\varphi_j|^2$ converges in $L^3$; here $(1+|\varepsilon|)^df_{\beta,\mu}(\varepsilon)\le C_de^{-\beta\varepsilon/2}$ on the spectrum, which is bounded below. The bounds are uniform in $k$. The fibre sums are measurable in $k$ by Lemma 5.3a below, so the bounds survive the zone integral. $\square$

**Lemma 5.3a (continuity in $k$).** At fixed $v$, the fibre sums $\sum_jf_j|\varphi_j|^2$, $\sum_jf_j\varepsilon_j|\varphi_j|^2$ and $\sum_jf_j|D_k\varphi_j|^2$ are continuous in $k$, in $C^0$, $C^0$ and $L^{3/2}$ respectively.

*Proof.* The fibre forms satisfy $|q_k(f)-q_{k'}(f)|\le C|k-k'|\,\|f\|_{H^1}^2$ for $|k|,|k'|\le C$, so $k\mapsto h_v(k)$ is continuous in norm-resolvent sense. The cluster argument in the proof of Lemma 11.2, with $k_i\to k$ in place of $v_i\rightharpoonup v$, gives the claim. $\square$

Lean: `ContinuumTarget.kineticFibre_cubic_ball`, `ContinuumTarget.zone_kinetic_memLp_three`, `ContinuumOrbitals.orbital_cubic_bound`.

**Lemma 5.4 (orbital identity).** In the sense of distributions on $Q$,
$$
\tfrac14\Delta r=v\,r+\tau-e .
$$

*Proof.* For one eigenfunction, $\Delta|\varphi|^2=2\operatorname{Re}(\bar\varphi\,D_k^2\varphi)+2|D_k\varphi|^2$, and the eigen-equation gives $D_k^2\varphi=2(v-\varepsilon)\varphi$. So $\tfrac14\Delta|\varphi|^2=(v-\varepsilon)|\varphi|^2+\tfrac12|D_k\varphi|^2$. Multiply by $f_j$, sum over $j$ and integrate over $k$; the series converge in $L^1$ by Lemma 5.3. $\square$

Lean: `ContinuumTarget.fibre_orbitalMode`, `ContinuumTarget.zone_orbital_laplacian`, `ContinuumTarget.physical_forward_orbital_eq`.

**Corollary 5.5 (cubic residual).** If $v\in L^2$ represents a density $n$ at $(\beta,\mu)$ and $n\ge m>0$, then
$$
v-\frac{\Delta n}{4n}=\frac{e-\tau}{n}\in L^3(Q).
$$

*Proof.* Divide Lemma 5.4 by $n=r$ and use Lemma 5.3. $\square$

Lean: `ContinuumTarget.represented_cubic_residual`.

**Corollary 5.6 ($L^3$ potentials give $L^3$ Laplacians).** If $w\in L^3(Q)$ represents $n$ at $(\beta,\mu)$ for some $\mu$, then $\Delta n\in L^3(Q)$.

*Proof.* $w\in L^2$, so Lemma 5.4 applies: $\Delta n=4(wn+\tau-e)$. Here $n$ and $e$ are bounded, $w\in L^3$ and $\tau\in L^3$. $\square$

Lean: `ContinuumOrbitals.strong_potential_laplacian`.

**Lemma 5.7 (the nuclear potential).** $V\in L^2(Q)$, $V$ is in weak $L^3(Q)$, and $V\notin L^3(Q)$. More precisely, near each site $V(x)=Z_a|x-R_a|^{-1}+O(1)$ and $\nabla V=O(|x-R_a|^{-2})$, and $V$ is smooth away from the sites. In particular $V\in W^{1,1}(Q)$. The Lean main theorem takes $G\in L^2$ as a hypothesis and quantifies over every square-integrable periodic Green function; by uniqueness that is this $G$, and this lemma proves the hypothesis.

*Proof.* $G(x)-1/|x|$ is harmonic near $0$ up to the constant source $4\pi/|Q|$, hence smooth there, and $G$ is smooth away from $\Lambda$. The function $|x|^{-1}$ is in $L^2$ and weak $L^3$ near $0$, and $\int_{|x|<1}|x|^{-3}dx=\infty$. $\square$

Lean: `PhysicalBoundary.nuclear_weak_not_strong_cubic`.

## 6. The supercell Gibbs states

**Lemma 6.1 (existence).** For every $l\ge1$, every spin sector and every $\beta>0$, $H_l$ is self-adjoint on the $H^2$ functions of the sector and bounded below. It has a complete orthonormal eigenbasis, every normalised eigenfunction satisfies $\|\Psi_t\|_{H^2}\le C_l(1+|E_t|)$, and $\operatorname{Tr}e^{-\beta H_l}<\infty$.

*Proof.* Each Coulomb term is multiplication by $g(x_i-y)$ with $g\in L^2(Q_l)$, where $y$ is a nucleus or another electron. Apply the analogue of Lemma 5.1(1) on $Q_l$, with constants depending on $l$, in the variable $x_i$ with the other variables fixed. This gives $\|g(x_i-y)\Psi\|\le\delta\|\Psi\|_{H^2}+C_{\delta,\|g\|_2}\|\Psi\|$ for every $\delta>0$. Summing over the finitely many terms, the Coulomb energy is relatively bounded with respect to the kinetic energy $T=-\frac12\sum_i\Delta_i$ with bound $<1$. By the Kato–Rellich theorem $H_l$ is self-adjoint on $H^2$, its graph norm is equivalent to the $H^2$ norm, which gives the bound on eigenfunctions, and $H_l\ge\frac12T-C_l$. The free heat sum $\operatorname{Tr}e^{-\beta T/2}$ is finite on the torus, so $\operatorname{Tr}e^{-\beta H_l}\le e^{\beta C_l}\operatorname{Tr}e^{-\beta T/2}<\infty$. In particular the resolvent is compact. $\square$

Lean: `GibbsNonvacuity.exists_gibbsCell`, `GibbsNonvacuity.coulomb_kato_nonempty`, `free_mode_heat_bound`.

**Symmetry.** $H_l$ commutes with the translations of all electrons by a vector of $\Lambda$, and with the spin rotations that preserve the sector. The Gibbs state is a function of $H_l$, so it is invariant under these translations. Consequently every local expectation in $\Gamma_l$, for example the expected kinetic energy of the electrons in a region, is the same for a region and for its $\Lambda$-translates. An extensive bound $\le Cl^3$ on the whole supercell therefore gives the bound $C$ on every region of fixed size. This is how all bounds below become independent of $l$.

**Gibbs variational principle.** For a density matrix $\gamma$ on the same sector with finite kinetic energy, let $\mathcal F(\gamma)=\operatorname{Tr}(H_l\gamma)-\beta^{-1}S(\gamma)$ with $S(\gamma)=-\operatorname{Tr}\gamma\log\gamma$. Then $\Gamma_l$ is the unique minimiser of $\mathcal F$, and for every $\gamma$
$$
\mathcal F(\gamma)-\mathcal F(\Gamma_l)=\beta^{-1}S(\gamma\,\|\,\Gamma_l)\ge0, \tag{6.1}
$$
where $S(\gamma\|\Gamma)=\operatorname{Tr}\gamma(\log\gamma-\log\Gamma)$ is the relative entropy. Section 8 uses (6.1) with a trial state that differs from $\Gamma_l$ only near one region. Section 7 uses the Gibbs weights $w_t$ directly.

**Smeared charges.** Let $\varepsilon_Q>0$ be the radius of the largest ball that projects injectively onto $Q$; it projects injectively onto every $Q_l$ as well. Fix once and for all a radius $0<\varepsilon\le\varepsilon_Q/8$ and a smooth radial probability density $\sigma_\varepsilon$ supported in the closed ball of radius $\varepsilon$. Replace every electron and every nucleus of a configuration $X$ by its charge smeared with $\sigma_\varepsilon$. The potential of this smeared configuration is
$$
\phi_X=G_l*\sigma_\varepsilon*\Bigl(\sum_{\text{nuclei }R}Z_R\,\delta_R-\sum_i\delta_{x_i}\Bigr),
$$
its field is $E_\varepsilon=-\nabla\phi_X$, and $G_l^\varepsilon=G_l*\sigma_\varepsilon*\sigma_\varepsilon$ is the interaction of two smeared unit charges. The sum runs over the $l^3$ translates of the motif in $Q_l$.

For a radial probability density $\xi$ supported in the ball of radius $s<l\varepsilon_Q$, which projects injectively onto $Q_l$, put
$$
w_\xi=|\cdot|^{-1}-|\cdot|^{-1}*\xi\ \text{ on }\mathbb R^3,\qquad m_\xi=|Q_l|^{-1}\int_{\mathbb R^3}w_\xi .
$$
Newton's theorem gives $0\le w_\xi(x)\le1/|x|$, and $w_\xi=0$ outside the ball of radius $s$. Hence $0\le m_\xi\le Cs^2/|Q_l|$. Writing $w_\xi^{\rm per}$ for the periodisation, we have off the pole
$$
G_l-G_l*\xi^{\rm per}=w_\xi^{\rm per}-m_\xi . \tag{6.2}
$$
Indeed $-\Delta$ of both sides equals $4\pi(\delta_0-\xi^{\rm per})$ in distributions, and both sides have the same mean, so they agree by uniqueness for Poisson's equation on the torus. Both sides are continuous off the pole, so the equality holds pointwise there. With $\xi=\sigma_\varepsilon*\sigma_\varepsilon$, (6.2) says that $G_l-G_l^\varepsilon$ is the constant $-m_\xi=O(\varepsilon^2l^{-3})$ outside distance $2\varepsilon$ from the pole, and lies between $-m_\xi$ and $1/|x|$ inside. Only its gradient is supported within distance $2\varepsilon$. (Lean: `greenPointSplitRep_exists`, `pointShortMass_pair`.)

**Lemma 6.2 (extensive bounds).** There is a constant $C$ such that for all $l$ and all Gibbs states $\Gamma_l$
$$
\Bigl\langle\sum_i\tfrac12|\nabla_i|^2\Bigr\rangle_l\le Cl^3,\qquad
\Bigl\langle\tfrac1{8\pi}\int_{Q_l}|E_\varepsilon|^2\Bigr\rangle_l\le Cl^3 .
$$

*Proof.* *Upper bound on $\mathcal F(\Gamma_l)$.* Take as trial state a Slater determinant of plane waves of the supercell. In a fixed spin sector, fill the required number of distinct momenta for each spin. Choose a radius $\kappa_0$, independent of $l$, such that for every $l$ the ball $|p|\le\kappa_0$ contains at least $ql^3$ reciprocal vectors of $Q_l$; this is possible because these vectors form the lattice $\Lambda^*/l$, whose points in the ball number at least $c\kappa_0^3l^3$ for $\kappa_0$ large. So the kinetic energy is $O(l^3)$, even for complete polarisation. The density of a plane-wave determinant is constant. Because $\int G_l=0$, the direct electron–electron energy and the electron–nucleus energy of a constant density vanish. The exchange energy is $-\frac12\iint G_l(x-y)|\gamma(x,y)|^2$. Since $G_l\ge-C/l$ it is at most $CN/l=O(l^2)$. The trial has entropy zero, so $\mathcal F(\Gamma_l)\le Cl^3$.

*Lower bound on the energy.* Split each Coulomb kernel as $G_l=G_l^\varepsilon+(G_l-G_l^\varepsilon)$ and use (6.2).

- The electron–electron remainder is at least $-m_\xi$ per pair, hence at least $-CN^2l^{-3}=-Cl^3$ in total.
- The electron–nucleus remainder is at least $-Z_R|x_i-R|^{-1}$ on the ball of radius $2\varepsilon$ about each nucleus $R$, and zero up to the constant $m_\xi$ outside. Let $\chi_R$ be a smooth cutoff equal to one within $2\varepsilon$ of $R$ and supported within $3\varepsilon$, and let $n_0$ bound the number of these supports that contain any one point, so $\sum_R\chi_R^2\le n_0$. Hardy's inequality for $\chi_Rf$ gives, for one electron, $Z_R|x-R|^{-1}\mathbf 1_{|x-R|<2\varepsilon}\le\frac1{16n_0}\,\chi_R(-\Delta)\chi_R+C\mathbf 1_{|x-R|<3\varepsilon}$ as forms. By the IMS identity, $\sum_R\chi_R(-\Delta)\chi_R=\sum_R\frac12\bigl(\chi_R^2(-\Delta)+(-\Delta)\chi_R^2\bigr)+\sum_R|\nabla\chi_R|^2\le n_0(-\Delta)+C$. Summing over nuclei and electrons, this remainder is at least $-\frac18T-Cn_0N$.
- The smeared terms equal $\frac1{8\pi}\int_{Q_l}|E_\varepsilon|^2$ minus two constants. The first is the self-energy of the smeared electrons, $\frac N2G_l^\varepsilon(0)=O(l^3)$. The second is the smeared nucleus–nucleus interaction, self-energies included, which $H_l$ does not contain. By folding it equals $\frac12l^3\sum_{a,b}Z_aZ_b\,(G*\sigma_\varepsilon*\sigma_\varepsilon)(R_a-R_b)=O(l^3)$.

Hence
$$
H_l\ge\tfrac78T+\tfrac1{8\pi}\int_{Q_l}|E_\varepsilon|^2-Cl^3 .
$$

*Entropy.* Fix $s=\beta/8$. For a state $\gamma$ on the sector with finite kinetic energy, the Gibbs variational principle for $sT$ gives $S(\gamma)\le s\operatorname{Tr}(T\gamma)+\log\operatorname{Tr}e^{-sT}$, the trace taken on the sector. Fermi statistics makes the last term extensive. The trace on the sector is at most the grand-canonical trace on the fermionic Fock space, so
$$
\log\operatorname{Tr}e^{-sT}\le\sum_{p}2\log\bigl(1+e^{-s|p|^2/2}\bigr)\le C(1+s^{-3/2})l^3 ,
$$
where $p$ runs over the reciprocal lattice of $Q_l$. The last bound compares the sum with a Gaussian integral; the term $p=0$ is at most $2\log2$. This gives $\beta^{-1}S(\gamma)\le\frac18\operatorname{Tr}(T\gamma)+Cl^3$.

Combining the three bounds gives $\frac34\langle T\rangle_l+\langle\frac1{8\pi}\int|E_\varepsilon|^2\rangle_l\le\mathcal F(\Gamma_l)+Cl^3\le Cl^3$. $\square$

Lean: `PhysicalBoundary.physical_mean_kinetic`, `PhysicalBoundary.physical_canonical_field_of_weyl`. By the symmetry above, both bounds hold with a constant $C$ on every region of fixed size. Lean: `PhysicalBoundary.UniformGibbsCollarEnergy`.

## 7. A positive floor for the density

To test the density near $x$, we remove an electron from an occupied orbital and insert one of the same spin near $x$. A factor depending on the other electrons, the *spectators*, damps configurations with many electrons nearby. We compare two insertions, one spread over a fixed region and one concentrated near $x$.

**Lemma (finite supercells).** There is a smooth nonnegative radial $\eta$ of integral one supported in the unit ball of $\mathbb R^3$ and there are constants $p_0,B,r_0>0$ and $A,D\ge0$ with the following property. Write $\eta_r(y)=r^{-3}\eta(y/r)$ and
$$
z_l(x,r)=\int_{\mathbb R^3}\eta_r(x-y)\rho_l(y)\,dy
$$
using the periodic extension. For every $x\in Q$, $0<r<r_0$ and $R\ge1$, all sufficiently large $l$ and all $\Gamma_l$ satisfy
$$
p_0\le (A+B e^{\beta R/2})\sqrt{z_l(x,r)}+D R^{-1/4}. \tag{7.1}
$$

*Proof.* Fix such a mollifier and take $r_0=1$. Represent $Q$ by a bounded primitive parallelepiped. We work on fixed balls about the origin, identified with their images in $Q_l$ for large $l$. Write $n(B)$ for the number of electrons in $B$. Use the smear $\sigma_\varepsilon$, the potential $\phi_X$ and the field $E_\varepsilon$ of Section 6. By Section 6 the mean particle count, kinetic energy and integral of $|E_\varepsilon|^2$ on each such ball are bounded uniformly in $l$.

**An occupied orbital.** Let $a(u)$ and $a^\dagger(u)$ denote fermionic annihilation and creation. On $d$ electrons put $\psi_x=\sqrt d\,\psi(x,\cdot)$, so $a(u)\psi=\int\overline{u(x)}\psi_x\,dx$ with spin summed in this integral. The canonical anticommutation relations bound both operator norms by $\|u\|_2$. Write $p(u)=\sum_t w_t\|a(u)\Psi_t\|^2$. We first find a smooth unit orbital $u$ of a single spin, supported in a fixed ball, with $p(u)\ge p_*>0$ and $\|\Delta u\|_2\le C$.

For the normalised plane waves $e_{k,s}$ of momentum $k$ and spin $s$, Parseval gives
$$
\sum_{k,s}p(e_{k,s})=N,\qquad
\sum_{k,s}\tfrac12|k|^2p(e_{k,s})\le Cl^3
$$
by Lemma 6.2. Thus a fixed cutoff $|k|\le k_0$ retains at least $N/2$. Choose a nonnegative smooth unit $L^2$ bump $b$ of sufficiently small support about zero that $\widehat b(k)=\int e^{-ik\cdot y}b(y)\,dy$ has modulus bounded below on this ball of momenta. Indeed we can take $\cos(k\cdot y)\ge1/2$ throughout the support. Let $b_{z,s}$ be its translate to $z$ in spin $s$, periodised on $Q_l$. Parseval in the centre $z$ gives
$$
\sum_s\int_{Q_l}p(b_{z,s})\,dz
=\sum_{k,s}|\widehat b(k)|^2p(e_{k,s})\ge cN .
$$
Here each plane-wave coefficient of the translate has modulus $|\widehat b(k)|/\sqrt{|Q_l|}$. Averaging gives the required occupation since $N/|Q_l|=q/|Q|$. Primitive translation symmetry moves the centre into $Q$. We use this translate directly, omitting the further restriction to a fixed finite net of centres in `PhysicalBoundary.uniform_localized_donor` based on $|p(u)-p(v)|\le2\|u-v\|_2$ for unit orbitals.

**Damping and insertion.** Choose $L>4\varepsilon$ so large that $B_L$ contains the support of $u$ and every $B_1(x)$ with $x\in Q$. Write
$$
K=B_{3L},\qquad U=\overline B_{7L/2},\qquad W=B_{4L}.
$$
Take smooth cutoffs $\omega,\vartheta$ between zero and one. Let $\omega=1$ on $B_L$ with support in $B_{2L}$, and $\vartheta=1$ on $B_{2L}$ with support in $W$ and $\inf_U\vartheta>0$. Put
$$
\Theta(Y)=\sum_{j}\vartheta(y_j)^4,\qquad J(Y)=e^{-\kappa\Theta(Y)}
$$
on any spectator configuration $Y$. For all one-electron tests we use the spin of $u$.

We will use that removal of $u$ cannot increase local mass or kinetic energy, with the resulting vector left unnormalised. Indeed $(a(u)\psi)_x=-a(u)\psi_x$ by antisymmetry, with slice factors $\sqrt{N-1}$ on the left and $\sqrt N$ on the right. The same identity holds for the derivative in $x$. Apply the contraction bound for $a(u)$ and integrate over the region in question. In particular, $1-J^2\le2\kappa\Theta$ gives
$$
p_J:=\sum_t w_t\|Ja(u)\Psi_t\|^2
\ge p_*-2\kappa\Big\langle\sum_i \vartheta(x_i)^4\Big\rangle_l
\ge p_*/2=:p_0
$$
for a fixed small $\kappa>0$. (Lean: `PhysicalSpectator.oneModeRemovalLocal`, `PhysicalBoundary.GibbsCell.thermal_donor_damping_loss`.)

Define $B_g=a^\dagger(g)Ja(u)$ and $\mathcal T g=B_g\Gamma_l^{1/2}$ for $g\in L^2(K)$ extended by zero. The replacement preserves both spin counts. With the Hilbert–Schmidt norm on the range, $\|\mathcal T g\|_{\rm HS}\le\|g\|_2$. Take $f(y)=\eta_r(x-y)$ in the chosen spin. Cauchy–Schwarz with the probability measure $f(y)\,dy$ in the annihilation integral gives
$$
\sum_t w_t\|a(f)\Psi_t\|^2\le
\Big\langle\sum_i f(x_i)\Big\rangle_l=z_l(x,r),
$$
where the middle expression counts both spins. The equality follows from primitive translation symmetry and the definition of $\rho_l$.

Since $\langle f,\omega\rangle=1$, the anticommutation relations give, with $\xi_t=Ja(u)\Psi_t$,
$$
\langle \mathcal T f,\mathcal T \omega\rangle_{\rm HS}
=p_J-\sum_t w_t\langle a(\omega)\xi_t,a(f)\xi_t\rangle .
$$
On the support of $f$ we have $\vartheta=1$, so $a(f)J=e^{-\kappa}Ja(f)$ with one fewer spectator on the right. Anticommuting $a(f)$ past $a(u)$ and applying Cauchy–Schwarz now gives
$$
|\langle \mathcal T f,\mathcal T \omega\rangle_{\rm HS}-p_J|\le\|\omega\|_2\sqrt{z_l(x,r)}. \tag{7.2}
$$

**Detailed balance.** In the eigenbasis of Section 3 let $\mathcal L$ multiply a matrix entry $(s,t)$ by $E_s-E_t$ on the domain where the result is Hilbert–Schmidt. Let $P_R$ keep the entries with $E_s-E_t>R$. The Gibbs weights of Section 3 give $w_t=e^{\beta(E_s-E_t)}w_s$. Thus
$$
\|(1-P_R)\mathcal T f\|_{\rm HS}^2
=\sum_{E_s-E_t\le R} w_t|\langle\Psi_s,B_f\Psi_t\rangle|^2
\le e^{\beta R}\sum_s w_s\|B_f^*\Psi_s\|^2
\le e^{\beta R}z_l(x,r),
$$
since $B_f^*=a^\dagger(u)Ja(f)$. By Cauchy–Schwarz this gives $|\langle \mathcal T f,(1-P_R)\mathcal T \omega\rangle_{\rm HS}|\le e^{\beta R/2}\|\omega\|_2\sqrt{z_l(x,r)}$. (Lean: `PhysicalBoundary.GibbsCell.measured_overlap`, `PhysicalBoundary.GibbsCell.measured_low_window`.)

**The commutator.** For the remaining entries we first estimate $\mathcal L \mathcal T g$ for $g\in C_c^\infty(K)$. Let $\mathcal U_l$ be the potential energy in $H_l$, let $T_1=-\Delta/2$ and define
$$
v_K(y)=-\sum_{P\in U}\frac{Z_P}{|y-P|},\qquad h_K=T_1+v_K ,
$$
where $P$ runs over nuclear sites including translates. This is a fixed finite sum. We claim
$$
\|\mathcal L \mathcal T g-\mathcal T(h_Kg)\|_{\rm HS}\le C\|g\|_2. \tag{7.3}
$$
In this way all derivatives of $g$ and all nuclear poles at the insertion point enter through $\mathcal T(h_Kg)$.

For fixed $l$, $B_g$ preserves $H^2$ by integration in the removed variable and multiplication by smooth functions. Hence multiplying the entries in column $t$ of $\mathcal T g$ by the energy differences gives $\sqrt{w_t}[H_l,B_g]\Psi_t$. Commuting the kinetic energy through creation and removal gives
$$
[H_l,B_g]-B_{h_Kg}
=-a^\dagger(g)Ja(T_1u)
+a^\dagger(g)[T_{\rm sp},J]a(u)
+[\mathcal U_l,B_g]-B_{v_Kg},
$$
where $T_{\rm sp}$ is the spectator kinetic energy. The first term has operator norm at most $C\|g\|_2$.

For the second term, $|\nabla\Theta|^2\le C\Theta$ and $|\Delta\Theta|\le C\sqrt{n(W)\Theta}$ in the spectator variables, by differentiation of $\vartheta^4$ and Cauchy–Schwarz. Thus $|\nabla J|^2\le C$ and $|\Delta J|^2\le C(1+n(W))$, since the exponential absorbs powers of $\Theta$. The product rule gives
$$
|[T_{\rm sp},J]\xi|^2
\le C(1+n(W))|\xi|^2+C\sum_{j:y_j\in W}|\nabla_j\xi|^2 .
$$
For $\xi=a(u)\Psi_t$ the weighted integral summed with $w_t$ is bounded by the removal estimate and Lemma 6.2. Creation contributes at most a factor $\|g\|_2$ in norm. (Lean: `PhysicalSpectator.dampedTransfer_residual`, `PhysicalSpectator.dampingCommutatorSq_local`.)

**The change of Coulomb energy.** For a configuration $X$, let $X_{\hat i}$ omit electron $i$ and $X^{i\to y}$ replace its position by $y$. Set
$$
d_i(y,X)=\mathcal U_l(X^{i\to y})-\mathcal U_l(X)-v_K(y).
$$
The squared Hilbert–Schmidt norm of $([\mathcal U_l,B_g]-B_{v_Kg})\Gamma_l^{1/2}$ is at most
$$
\int_K |g(y)|^2
\Big\langle\sum_{i:x_i\in B_L}
(1+n_K(X_{\hat i}))J(X_{\hat i})^2 |d_i(y,X)|^2\Big\rangle_l\,dy, \tag{7.4}
$$
where $n_K$ counts electrons in $K$. Indeed on an output configuration $(y_1,\ldots,y_N)$ the operator before $\Gamma_l^{1/2}$ acts by the sum over $i$ of
$$
(-1)^{i-1}g(y_i)J(Y)
\int\overline{u(t)}\,[\mathcal U_l(y_i,Y)-\mathcal U_l(t,Y)-v_K(y_i)]\,\Psi(t,Y)\,dt ,
$$
where $Y$ omits $y_i$ and the variables include spin. The creation factor $1/\sqrt N$ cancels the removal factor $\sqrt N$. Only terms with $y_i\in K$ contribute. Cauchy–Schwarz in the sum costs the number of such terms, $1+n_K(Y)$. Cauchy–Schwarz in $t$ costs $\|u\|_2^2=1$ on $B_L$. Integration and relabelling give (7.4). (Lean: `PhysicalSpectator.damped_commutator_ket_bound`.)

We bound the expectation in (7.4) uniformly for almost every $y\in K$. Write $M=n(U)$ in $X$. For each contributing $i$ we have $J(X_{\hat i})^2\le e^{-c(M-1)}$ since $\inf_U\vartheta>0$. Thus any polynomial in $M$ multiplying this factor is bounded.

For charges in $U$ use $G_l(z)=1/|z|+O(1)$ on fixed balls, by $G_l(z)=l^{-1}G(z/l)$. At insertion the nuclear poles cancel $v_K(y)$. At removal their squares are controlled by
$$
\Big\langle\sum_{i:x_i\in U}|x_i-P|^{-2}\Big\rangle_l\le C .
$$
Indeed Hardy's inequality in $x_i$ applied after a smooth cutoff equal to one on $U$ and supported in $W$ bounds the sum by the local kinetic energy and mass.

For the nearby electron pairs, Cauchy–Schwarz in the spectator sum leaves, apart from bounded terms, at most
$$
C(1+M)^2 e^{-c(M-1)}
\sum_{i:x_i\in B_L}\ \sum_{j\ne i:x_j\in U}
\left(|x_j-y|^{-2}+|x_j-x_i|^{-2}\right).
$$
To use Hardy in $x_j$, first replace $M$ in the prefactor by $1+M_j$, where $M_j$ counts the other electrons in $U$. This is exact on $x_j\in U$ and the prefactor is now independent of $x_j$. With the same cutoff, Hardy at either centre bounds the $x_j$ integral against $|\Psi_t|^2$ by
$C\int_W (|\nabla_j\Psi_t|^2+|\Psi_t|^2)\,dx_j$
for fixed other variables. There are at most $M_j$ choices of $i$, and $M_j(2+M_j)^2 e^{-cM_j}$ is bounded. Summing over $j,t$ with weights $w_t$ again uses only local kinetic energy and mass.

For the charges outside $U$, both positions are farther than $2\varepsilon$ from these charges. There $G_l^\varepsilon-G_l$ is the same constant by (6.2). Hence replacing $G_l$ by $G_l^\varepsilon$ preserves the remote potential difference.

Up to sign, the change in the remote potential equals the difference of $\sigma_\varepsilon*\phi_X$ at the two positions with the contributions from $U$ subtracted. The latter cost at most $C(1+M)$, since $G_l^\varepsilon$ is uniformly bounded at bounded distances by local integrability of $1/|z|$ and the fixed smear. On the segment in $K$ joining $x_i$ to $y$,
$$
|\nabla(\sigma_\varepsilon*\phi_X)|\le\|\sigma_\varepsilon\|_2\|E_\varepsilon\|_{L^2(W)} .
$$
Thus the squared remote difference is at most $C((1+M)^2+\int_W|E_\varepsilon|^2)$. The damping absorbs the count factors in (7.4), including the sum over $i$. Lemma 6.2 bounds the field term. This proves (7.3) and, since $h_Kg\in L^2$, puts $\mathcal T g$ in the domain of $\mathcal L$. (Lean: `PhysicalBoundary.collarNearPairCost_of_budget`, `PhysicalBoundary.collarFarFieldCost_proved`, `PhysicalBoundary.collarRelocationCost_of_far_hardy`.)

**Large energy increases.** Applying (7.3) to $\omega$ gives $\|\mathcal L \mathcal T \omega\|_{\rm HS}\le C$ because $v_K\omega\in L^2$. Set
$$
Y_R=P_R \mathcal T \omega,\qquad u_R=\mathcal T^*Y_R\in L^2(K).
$$
Then $\|u_R\|_2\le\|Y_R\|_{\rm HS}\le C/R$ and $\|\mathcal L Y_R\|_{\rm HS}\le C$. For any $g\in C_c^\infty(K)$,
$$
\langle h_Kg,u_R\rangle
=\langle \mathcal T g,\mathcal L Y_R\rangle_{\rm HS}
-\langle\mathcal L \mathcal T g-\mathcal T(h_Kg),Y_R\rangle_{\rm HS}.
$$
By (7.3) this is bounded in modulus by $C\|g\|_2$. The Riesz representation theorem gives $h_Ku_R=b_R$ in distributions on $K$, with $\|b_R\|_2\le C$.

To obtain regularity through the nuclear sites, take $\chi\in C_c^\infty(K)$ equal to one on $B_{2L}$. Hardy gives $\|v_K\varphi\|_2\le C\|\nabla\varphi\|_2$ on $\mathbb R^3$, so $\chi v_Ku_R$ is bounded in $H^{-1}$ by duality. The derivative terms in $\Delta(\chi u_R)$ from the cutoff are also bounded in $H^{-1}$, since $\nabla\chi\cdot\nabla u_R=\operatorname{div}(u_R\nabla\chi)-u_R\Delta\chi$. Thus $\chi u_R$ is bounded in $H^1$ by the Fourier multiplier $(1-\Delta)^{-1}$. Now Hardy gives $v_K\chi u_R$ bounded in $L^2$. With the inner cutoff $\omega$ the equation therefore bounds $\Delta(\omega u_R)$ in $L^2$, hence $\omega u_R$ in $H^2(\mathbb R^3)$. (Lean: `AdjointCoulomb.adjoint_cutoff_h2`.) The three-dimensional Gagliardo–Nirenberg inequality gives
$$
\|\omega u_R\|_\infty\le C\|\omega u_R\|_2^{1/4}\|\omega u_R\|_{H^2}^{3/4}\le D R^{-1/4}.
$$
Since $\omega=1$ on the support of the probability density $f$,
$$
|\langle \mathcal T f,P_R \mathcal T \omega\rangle_{\rm HS}|=|\langle f,u_R\rangle|\le D R^{-1/4}
$$
uniformly in $r$. Combining this with detailed balance and (7.2) proves (7.1) with $A=\|\omega\|_2$ and $B=A+1$. $\square$

Lean: `PhysicalBoundary.EventualSpectatorReadouts`, `PhysicalBoundary.eventualSpectatorReadouts_of_relocationCost`, `PhysicalBoundary.collarRelocationCost_closed`, `PhysicalBoundary.collarDampedHighTransferTail_of_graphEstimate`, `PhysicalBoundary.eventualSpectatorReadouts_of_highTransferTail`.

**Proposition 7.1 (floor).** There is $m>0$ such that every density limit $\nu=n\,dx$ with $n$ continuous satisfies $n\ge m$ on $Q$.

*Proof.* Fix $R=\max\{1,(4D/p_0)^4\}$. For fixed $x\in Q$ and $0<r<r_0$, the periodisation of $\eta_r(x-\cdot)$ is a continuous test on $Q$. Along the sequence defining $\nu$, (7.1) gives
$$
\int_{\mathbb R^3}\eta_r(x-y)n(y)\,dy
\ge \left(\frac{p_0/2}{A+B e^{\beta R/2}}\right)^2=:m>0 .
$$
Let $r$ tend to zero. Continuity gives $n(x)\ge m$ at every point, including the nuclei. This direct use of continuity skips the intermediate almost everywhere bound in `PhysicalBoundary.spectator_floor_of_weak_readouts`. $\square$

Lean: `PhysicalBoundary.spectator_floor_of_weak_readouts`, `PhysicalBoundary.physical_readout_tendsto`, `floor_from_readout`.

## 8. Local particle counts have an exponential moment

Write $n(B)$ for the number of electrons in $B$, and $\Pr_l$ for the law of their positions and spins in $\Gamma_l$. For a fixed centre $z$ put $n_s=n(B_s(z))$. We select configurations with $n_r\ge K$ and a bound on the count in a larger ball. Spreading the electrons in the smaller ball saves energy of order $K^2/r$. We will arrange that the kinetic cost is at most $C K^2/r^2$, with $C$ fixed before we choose $r$. The cost of imposing the outer bound will involve only the probability of a large count in the larger ball.

**Lemma (cost of selection).** Let $0\le f\le1$ be a smooth symmetric function of the positions, $p=\langle f^2\rangle_l>0$ and $\gamma=f\Gamma_l f/p$. For every trial state $\sigma$ of finite energy in the same sector,
$$
 p\bigl(\mathcal F(\gamma)-\mathcal F(\sigma)\bigr)
 \le \beta^{-1}p\log(1/p)+\tfrac12\langle|\nabla f|^2\rangle_l ,
 \tag{8.1}
$$
where $|\nabla f|^2=\sum_i|\nabla_i f|^2$.

*Proof.* Testing the eigen-equation with $f^2\Psi_t$ gives
$$
 \langle f\Psi_t,H_l f\Psi_t\rangle
 = E_t\|f\Psi_t\|^2+\tfrac12\int|\nabla f|^2|\Psi_t|^2 .
$$
The Gibbs sum is finite by Lemmas 6.1 and 6.2. All finite-energy states here have finite entropy by the Gibbs entropy bound of Section 6. In an eigenbasis $e_j$ of $p\gamma$ its eigenvalues are $\sum_t w_t|\langle\Psi_t,f e_j\rangle|^2$. The squared overlaps sum over $t$ to at most one. Jensen's inequality for $-x\log x$, with the remaining weight at zero, and Parseval's identity give
$$
 pS(\gamma)-p\log p
 \ge \sum_t(-w_t\log w_t)\|f\Psi_t\|^2.
$$
Insert $-\log w_t=\beta(E_t-\mathcal F(\Gamma_l))$ and use $\mathcal F(\Gamma_l)\le\mathcal F(\sigma)$ from (6.1). $\square$

Lean: `PhysicalBoundary.GibbsCell.smooth_postselection`, `PhysicalBoundary.GibbsCell.smooth_gate_vs_trial`.

**The two counts.** Fix a real radial $u\in C_c^\infty(B_1(0))$ with $\int u^2=1$. Set $\eta=u^2$ and choose $W\ge8$ so large that
$$
 \sup_x (|\cdot|^{-1}*\eta*\eta)(x)\le W/8 .
$$
The supremum is finite since $\eta*\eta$ is bounded with compact support and $1/|x|$ is locally integrable and bounded away from the origin. Put $a=(2W+5)r$. A cover of the Euclidean ball of radius $2(2W+5)$ by $M$ unit balls gives a cover of $B_{2a}(z)$ by $M$ balls of radius $r$, by scaling, translating and projecting. Fix $A=2M$. In the local comparison take $r\ge1$ and $l$ large enough that $B_{2a}(z)$ is the injective projection of a Euclidean ball, even across a cell boundary. This is possible uniformly in $z$ since the injectivity radius scales with $l$. Write $C_A$ for constants independent of $r$ and $C_{A,r}$ when dependence on $r$ is allowed. Both are independent of $K$, $l$, $z$ and $\Gamma_l$, and every threshold "for all sufficiently large $l$" below depends only on $r$ and the fixed data, not on $K$.

For $K\ge4$ set
$$
 H=\{n_r\ge K,\ n_{2a}\le AK\},\qquad
 U=\{n_{2a}\ge AK\},\qquad \delta=e^{-K^{5/4}/2}.
$$

**Lemma (count cutoff).** There are $t\in[(2W+2)r,(2W+3)r]$ and a smooth symmetric cutoff $0\le f\le1$ such that, for $p=\langle f^2\rangle_l$,
$$
 \tfrac34\Pr_l(H)\le p+\delta,\qquad
 \langle f^2\mathbf1_{\{n_{2r}\le K/2\}}\rangle_l\le\delta,\qquad
 \langle|\nabla f|^2\rangle_l
 \le C_A\frac{K^2}{r^2}(p+\delta)+\frac{C_A}{Kr^2}\Pr_l(U).
 \tag{8.2}
$$
Where $f\ne0$ there is an empty strip about $\partial B_t(z)$ of width at least $c_A r/K$ on each side, and $2\le n_t<2AK$. For the inside positions $y_i$ put
$$
 a_i=\min\{Wr,(t-|y_i-z|)/2\},\qquad
 J=\sum_i a_i^{-6/5}.
$$
Then $J\le C_A(K/r)^{6/5}$ and $\sum_i a_i^{-1}\le C_A K^{7/6}/r$.

*Proof.* Take a smooth even cutoff $\chi$ between zero and one, equal to one on $[-1,1]$ and zero outside $(-2,2)$. For $s=r,a$, let $N_s=\sum_i\chi(|x_i-z|/s)^2$. Then $n_s\le N_s\le n_{2s}$ and $|\nabla N_s|^2\le C N_s/s^2$. Choose a smooth decreasing cutoff $b$ equal to one up to $1$ and zero from $2$ on, and let $h$ be the integral from zero of a smooth increasing step from zero to one on $[0,1]$. Thus $h(v)=0$ for $v\le0$, $h(v)\ge v-1$ and $0\le h'\le1$. Put
$$
 L=\exp[-K^{1/4}h(K-N_r)],\qquad w=L\,b(N_a/(AK)).
$$
Then $w=1$ on $H$. On $\{n_{2r}\le K/2\}$ we have $h(K-N_r)\ge K/4$, so $w^2\le\delta$.

For a candidate radius $t$ in the given interval write $d_i=|x_i-z|-t$ and set
$$
 \psi(v)=(1+v^2)^{-3/5},\qquad
 \ell=\frac{r}{32(1+AK)(1+\int_{\mathbb R}\psi)},\qquad
 D_t=\sum_i\chi(d_i/r)^2\psi(d_i/\ell) .
$$
The summands vanish near $z$ and outside $B_a(z)$. When $w\ne0$, fewer than $2AK$ electrons can contribute. Each contributes at most $\ell\int\psi/r$ to the uniform average over $t$, so the average of $D_t$ is at most $1/16$. By Markov's inequality $D_t\le1/4$ on at least three quarters of the interval. Fubini's theorem gives a single $t$ for which
$$
 \langle w^2 b(4D_t)^2\rangle_l\ge\tfrac34\langle w^2\rangle_l .
$$
Use $f=w b(4D_t)\mathbf1_{\{n_t\ge2\}}$. If any $|d_i|\le\ell$, then $D_t\ge2^{-3/5}>1/2$. Thus the product vanishes across every jump of the indicator and $f$ is smooth. The empty strip has half-width $\ell\ge c_A r/K$, and $n_t\le N_a<2AK$ where $f\ne0$. The restriction removes at most $\delta$ in squared mass since $n_t<2$ implies $n_{2r}\le K/2$. This proves the mass bounds and $\langle w^2\rangle_l\le4(p+\delta)/3$.

For an inside electron of depth $|d_i|\le r$ on $\{f\ne0\}$ we have $2a_i=|d_i|>\ell$ and $(\ell/(2a_i))^{6/5}\le 2^{3/5}\psi(d_i/\ell)$. All deeper electrons have $a_i\ge r/2$. Hence $J\le C(\ell^{-6/5}+AKr^{-6/5})$, and Hölder gives $\sum_i a_i^{-1}\le (2AK)^{1/6}J^{5/6}$.

Finally $|\psi'|^2\le C\psi$ gives $|\nabla D_t|^2\le C\ell^{-2}D_t$ by the product rule. In differentiating $f$, the squared contributions from $L$ and $b(4D_t)$ are bounded together by
$$
 C\bigl(K^{1/2}(2AK)/r^2+\ell^{-2}\bigr)w^2 ,
$$
since $|\nabla L|\le K^{1/4}L|\nabla N_r|$, $N_r\le N_a$, and $D_t\le1/2$ wherever the last cutoff varies. The outer derivative contributes at most $C(AK)^{-2}N_a/a^2$ on $AK\le N_a\le2AK$, a subset of $U$, and zero elsewhere. Squaring the sum costs at most a factor three. Taking expectations proves (8.2). $\square$

Lean: `RadialCountGate.physical_radius_retention`, `RadialCountGate.selected_gate_kinetic`, `PhysicalBoundary.collarProfile_clipped_widths`, `RadialCountGate.inverse_width_costs`, `BlobBudget.physical_calibrated_count_trial`.

**Lemma (fixed particle number).** For each inside list of $j=n_t$ positions and spins where $f\ne0$, there is a measurably chosen mixed state $\tau_y$ of $j$ electrons in $B_t(z)$ with the same spin counts. Its kinetic energy is at most $C_A K^2/r^2$. Its spatial density and ordered spatial pair density satisfy
$$
 \rho_y(x)=\sum_{i=1}^j u_i(x)^2,\qquad
 \rho_y^{(2)}(x,x')\le\rho_y(x)\rho_y(x'),\qquad
 u_i(x)=a_i^{-3/2}u((x-y_i)/a_i).
$$

*Proof.* The supports stay at least $\ell/2$ from the boundary. To allow arbitrary overlap take
$$
 B=\max(1,64\|u\|_\infty^2),\qquad m_i=\lceil B J a_i^{6/5}\rceil .
$$
Choose $m_i$ distinct integer frequencies $k$ in $\{0,\ldots,\lceil m_i^{1/3}\rceil-1\}^3$. For each take the two functions
$$
 m_i^{-1/2}u_i\cos\phi_{ik},\quad m_i^{-1/2}u_i\sin\phi_{ik},
 \qquad \phi_{ik}(x)=2\pi k\cdot(x-y_i)/(4a_i).
$$
Let $P_i$ be the sum of the operators $|v\rangle\langle v|$ for these functions. Its diagonal is $u_i^2$. For a real test function $v$, extend $u_i v$ by zero to the cube of side $4a_i$ centred at $y_i$. The two squared overlaps with $v$ for each $k$ add up to $(4a_i)^3/m_i$ times the squared modulus of the $k$th Fourier coefficient of $u_i v$ in the orthonormal cube basis. Bessel's inequality gives $\|P_i\|\le(4a_i)^3\|u_i\|_\infty^2/m_i\le B/m_i$, also for complex tests by splitting real and imaginary parts. Thus $P=\sum_iP_i$ satisfies $0\le P\le1$ since $\sum_i B/m_i\le1$, and $\operatorname{Tr}P=j$.

The two squared gradients add to $m_i^{-1}(|\nabla u_i|^2+u_i^2|\nabla\phi_{ik}|^2)$. As $J a_i^{6/5}\ge1$, the kinetic trace of $P$ is at most
$$
 C\sum_i a_i^{-2}(1+m_i^{2/3})
 \le C J^{2/3}\sum_i a_i^{-6/5}
 \le C_A K^2/r^2 .
$$

Diagonalise the Gram matrix of all these functions. The rotated functions are orthogonal, with squared norms $\lambda_h\in[0,1]$. Discard zero functions and normalise the others to get orbitals $v_h$ with $P=\sum_h\lambda_h|v_h\rangle\langle v_h|$. Choose random occupations $I_h\in\{0,1\}$ with
$$
 \sum_h I_h=j,\qquad \mathbb E I_h=\lambda_h,\qquad
 \mathbb E I_h I_k\le\lambda_h\lambda_k\quad(h\ne k).
$$
Indeed, whenever two entries are fractional, change them by $s,-s$ to one of the two endpoints allowed by $[0,1]^2$, choosing probabilities with conditional mean of $s$ zero. The expected product of this pair falls by $\mathbb E(s^2)$ conditionally, and other pair products keep their conditional means. Each step removes at least one fractional entry and the integer total rules out a single one. The choices can be made Borel. For each of the countably many choices of mode counts the Gram entries are measurable by integration. Orthogonal diagonalisers and laws satisfying the displayed finite constraints have closed graphs in the respective matrix and occupation parameters and values in the compact orthogonal group and probability simplex, respectively. The Arsenin–Kunugui measurable selection theorem for Borel sets with nonempty compact sections applies, including at repeated eigenvalues.

Mix the normalised Slater determinants of the occupied orbitals. Multiply each by the normalised spin function constant on strings with the old number of up spins and zero elsewhere. It is symmetric, so the product is antisymmetric. The first moments give $P$ as spatial one-body matrix. By the Slater determinant formula the ordered pair density is
$$
 \sum_{h<k}\mathbb E(I_h I_k)
 |v_h(x)v_k(x')-v_k(x)v_h(x')|^2 .
$$
Replacing the coefficients by $\lambda_h\lambda_k$ gives $\rho_y(x)\rho_y(x')-|P(x,x')|^2$, proving the claim. $\square$

Lean: `BlobBudget.blob_mode_allocation`, `BlobBudget.GatedRadii.window_contraction`, `BlobBudget.window_energy_from_allocation`, `BlobBudget.measurable_gram_basis`, `CanonicalOccupations.exists_pauli_law`, `CanonicalOccupations.measurable_pauli_law`, `CanonicalOccupations.PauliLaw.determinant_pair_bound_on_masks`, `PhysicalBoundary.fixedSpinTrial_antisymmetric`.

**Replacing the inside electrons.** Assume $p>0$ and take $\gamma$ as in (8.1). Let $T_{\rm in}$ denote its expected kinetic energy inside $B_t(z)$, with the factor $1/2$. Embed any fixed spin sector in the full antisymmetric space and split this space as the orthogonal sum over $j$ of the tensor products of the $j$-electron inside and $(N-j)$-electron exterior spaces. Indeed, restrict to the first $j$ labels inside and the others outside, multiplying by $\binom Nj^{1/2}$. Antisymmetry determines the function on all $\binom Nj$ placements with equal squared norm. The empty strip allows restriction and extension by zero in $H^1$, so the diagonal blocks give the entire kinetic and potential energies.

Write the $j$th diagonal block of $\gamma$ as $\sum_s |g_s\rangle\langle g_s|$ where, on the indicated placement of labels,
$$
 g_s(y,Y)=\sqrt{\binom Nj\,w_s/p}\,(f\Psi_s)(y,Y).
$$
Here $y$ and $Y$ are the old inside and exterior lists, including spins. To keep the exterior state intact, set
$$
 dB_j(y)=\sum_s |g_s(y,\cdot)\rangle\langle g_s(y,\cdot)|\,dy,\qquad
 B_j=\int dB_j(y),\qquad
 \sigma=\bigoplus_j\int \tau_y\otimes dB_j(y).
$$
Here $dy$ includes spin summation. The integrals converge in trace norm since the positive integrands have total integrated trace one. Only lists with $f\ne0$ for some exterior configuration contribute.

In a fixed spin sector each exterior vector has the complementary spin counts, so the inverse of the above identification gives a trial in the original sector. Both states have exterior marginal $B_j$ in block $j$, as follows by taking the inside trace. Thus the exterior kinetic energy is unchanged, by spectral truncation of the exterior Dirichlet kinetic operator and monotone convergence. The same holds for all purely exterior potentials.

The trial has finite kinetic energy by the preceding lemma. All Coulomb terms in either state are absolutely integrable by Hardy's inequality in one coordinate at a time, with localisation on the fixed torus. This justifies integration of the signed terms below.

**Lemma (entropy cost).** The replacement satisfies
$$
 \beta^{-1}\bigl(S(\gamma)-S(\sigma)\bigr)
 \le \tfrac12 T_{\rm in}+C_{A,r}K .
 \tag{8.3}
$$

*Proof.* Put $B_{\rm out}=\bigoplus_j B_j$. Since $\tau_y\le I$,
$\sigma\le D_{\rm out}=\bigoplus_j I\otimes B_j$. Consequently $S(\sigma)\ge S(B_{\rm out})$. To see this in a product basis diagonalising $D_{\rm out}$, take a unit eigenvector $v$ of $\sigma$ of eigenvalue $\lambda>0$. From $\lambda|v\rangle\langle v|\le D_{\rm out}$ its coordinates vanish at zero diagonal entries $b_k$. Testing on finite truncations of $(v_k/b_k)_{b_k>0}$ gives $\sum_{b_k>0}|v_k|^2/b_k\le1/\lambda$. Jensen's inequality for $\log$ gives $\sum_{b_k>0}|v_k|^2\log(1/b_k)\le\log(1/\lambda)$. Multiply by $\lambda$ and sum. The marginal identity gives the assertion, in particular finiteness of the exterior entropy.

To bound $S(\gamma)$, embed each inside space by zero extension into the space of $j$ distinguishable electrons with spin on the periodic cube of side $2a$ centred at $z$. This direct sum of isometries preserves the spectrum up to zeros. The old restricted vectors vanish on the strip, so their zero extensions are in the $H^1$ form domain and retain their full inside gradient integrals. Write $T_j$ for the free kinetic operator on the cube for $j$ electrons. The Gaussian Fourier sum gives $Z=\operatorname{Tr}e^{-\beta T_1/2}<\infty$ and the product trace is $Z^j$. This embedding replaces the compression of the cube resolvent to the inside space in `Compression.InsideBasis.exists`.

Apply Klein's inequality to the embedded state against the trace-one operator $\bigoplus_j Z^{-j}e^{-\beta T_j/2}\otimes B_j$. The state has no mass on the kernel of this operator by the marginal identity. The exterior part of the logarithm contributes $S(B_{\rm out})$ and $j<2AK$ on every contributing block, so
$$
 S(\gamma)\le S(B_{\rm out})+\tfrac{\beta}{2}T_{\rm in}+2AK\log Z .
$$
This includes the entropy of the block weights even if $\gamma$ has off-diagonal blocks. Combining the two bounds proves (8.3). $\square$

Lean: `PhysicalBoundary.CalibratedWindow.exterior_chart_fields`, `Compression.InsideBasis.exists`, `PhysicalBoundary.CalibratedWindow.region_inside_chart`, `PhysicalBoundary.calibratedEntropyChart`, `PhysicalBoundary.exterior_entropy_le_prepared_fiber`, `PhysicalBoundary.entropy_le_exterior_add_inside`, `PhysicalBoundary.entropyAt_of_chart`.

**Lemma (free energy saved).** For all sufficiently large $l$ at fixed $r$,
$$
 p\bigl(\mathcal F(\gamma)-\mathcal F(\sigma)\bigr)
 \ge \frac{K^2}{256r}(p-\delta)
      -p\left(C_A\frac{K^2}{r^2}+C_{A,r}K^{3/2}\right).
 \tag{8.4}
$$

*Proof.* The change in kinetic energy, new minus old, is at most $C_A K^2/r^2-T_{\rm in}$. For the Coulomb change we can work at fixed old inside and exterior coordinates and then average with $f^2\,d\Pr_l/p$. Indeed the exterior diagonal of $dB_j(y)$ gives exactly this joint distribution in the restricted coordinates. For terms involving a single inside electron use the density $\rho_y$. For inside pairs use the pair bound with the nonnegative kernel $G_l+C/l$ of Section 3. The ordered pair mass is $j(j-1)$ and the product density has mass $j^2$, so the inside repulsion is at most
$$
 \tfrac12\iint G_l(x-x')\rho_y(x)\rho_y(x')\,dx\,dx'
 +\frac{Cj}{2l}.
$$
Thus we can bound the new energy by replacing each inside point by its radial unit charge $u_i^2$ and including its self energy and the correction $Cj/(2l)$.

We use $w_\xi$, $m_\xi$ and the identity (6.2) of Section 6 for smooth radial probability densities $\xi$. The identity holds pointwise off the pole for all radii, including those chosen from the configuration, and point collisions have probability zero. For two smeared points use $\xi*\xi'$ by radial symmetry. The identity $w_{\xi*\xi'}=w_\xi+w_{\xi'}*\xi$ gives $m_{\xi*\xi'}=m_\xi+m_{\xi'}$.

Write $\xi_i(x)=a_i^{-3}\eta(x/a_i)$. First set aside pairs with both electrons in $B_{2r}(z)$, retaining their full energy change. For all remaining electron pairs drop the nonpositive short terms. The coefficient of each $m_{\xi_i}$ in the remaining mean terms, including the attraction to all nuclei, is at most
$$
 (j-1)+(N-j)-\sum_{a,\lambda} Z_a=-1 .
$$
Omitting the reserved pairs can only decrease the coefficient. This cancellation controls even the interactions with distant charges.

For a reserved pair the old distance is at most $4r$, and both radii equal $Wr$. The bare smeared pair potential is at most $1/(8r)$ by scaling and the choice of $W$, while the bare point potential is at least $1/(4r)$. Thus the periodised short term is at least $1/(8r)$ from this lift alone. The mean correction for the pair is $O((Wr)^2/|Q_l|)$ by integrating the bound on $w_{\xi_i}$ over its support. Increase the lower bound on $l$ at fixed $r$ so that each pair saves at least $1/(16r)$. When $n_{2r}>K/2$, there are at least $K^2/16$ such pairs since $K\ge4$. Elsewhere the saving is nonnegative. After multiplication by $p$, (8.2) gives the saving $K^2(p-\delta)/(256r)$.

The self energy of each charge is bounded above by $C/a_i+C$ by dilation of the bare integral and the bounded regular part of $G_l$. The latter bound is uniform for $|x|\le2Wr$ and large $l$ by $G_l(x)=l^{-1}G(x/l)$ and Section 3. Thus the sum costs at most $C_{A,r}K^{3/2}$ by the inverse-radius estimate. This bound also covers the pair mass correction $Cj/(2l)$.

It remains to bound the loss of nuclear attraction. For each old inside electron the positive short terms are bounded by the sum of $Z_a/|x-R_a-\lambda|$ over nuclei within $Wr$ in the lift. Only a bounded number, depending on $r$ and the motif, can occur anywhere in $B_t(z)$, by lattice discreteness. For any pole $b$ and any inside slice $v$ extended by zero to $\mathbb R^3$, Cauchy–Schwarz and Hardy give
$$
 \int\frac{|v(x)|^2}{|x-b|}\,dx
 \le 2\|v\|_2\|\nabla v\|_2 .
$$
Apply this to the old restricted vectors, choosing Young's inequality after summing the pole charges so the gradient cost is at most $\tfrac14\|\nabla v\|_2^2$ per inside coordinate. Summing and integrating costs at most $T_{\rm in}/2+C_{A,r}K$ since $j<2AK$. Together with (8.3) this uses at most the old inside kinetic energy. The remaining terms give (8.4). $\square$

Lean: `CanonicalOccupations.signed_pair_energy`, `PhysicalBoundary.calibrated_ket_kinetic`, `PhysicalBoundary.calibrated_ket_coulomb`, `greenPointSplitRep_exists`, `pointShortMass_pair`, `PhysicalBoundary.calibrated_coulomb_gain`, `PhysicalBoundary.calibrated_self_energy`, `PhysicalBoundary.calibrated_hardy_loss_closed`, `PhysicalBoundary.netGain_of_window`.

**Proposition 8.1 (counts).** There are $r,c,D>0$ such that for all $l$, all Gibbs states $\Gamma_l$, all centres $z$ and all $K\ge0$,
$$
 \Pr_l\bigl(n(B_r(z))\ge K\bigr)\le D e^{-cK^{5/4}},\qquad
 \left\langle e^{(c/2)n(B_r(z))^{5/4}}\right\rangle_l
 \le \frac{D}{1-e^{-c/2}} .
$$

*Proof.* Combine (8.1), (8.2) and (8.4). Choose $r$ large enough that the combined coefficient $C_A/r^2$ of $K^2p$ is at most $1/(1024r)$. Then choose $K_0\ge4$ so that $C_{A,r}K^{3/2}\le K^2/(1024r)$ for $K\ge K_0$. For such $K$ and all sufficiently large $l$, with $g=1/(512r)$, we obtain
$$
 g K^2p\le \beta^{-1}p\log(1/p)+C K^2\delta+\frac C K\Pr_l(U).
$$
At $p=0$ this holds trivially, taking $p\log(1/p)=0$. Maximising $x\log(1/x)-b x$ over $x\ge0$ gives $e^{-1-b}$. Use $b=\beta g K^2/2$ to absorb half the left side, divide by $K^2$ and use the first bound in (8.2). For some $c>0$,
$$
 \Pr_l(H)\le C K^{-3}\Pr_l(U)+C e^{-c K^{5/4}} .
 \tag{8.5}
$$
We can extend (8.5) to all $K\ge4$ and all $l$ by increasing the exponential prefactor. Below $K_0$ the probability is at most one, and in the excluded supercells $N=ql^3$ is bounded and the event is empty for $K>N$.

Fix one finite supercell and Gibbs state and put $P(K)=\sup_z\Pr_l(n(B_r(z))\ge K)$. On $U$ some ball in the cover has count at least $2K$, since $A=2M$. Thus (8.5) and the union bound give
$$
 P(K)\le M(1+C K^{-3})P(2K)+C e^{-cK^{5/4}}\qquad(K\ge4).
$$
Choose $K_1\ge4$ so that $M(1+C)e^{-c(2^{5/4}-1)K^{5/4}}\le1/2$ for $K\ge K_1$. The recursion then carries $P(2K)\le2C e^{-c(2K)^{5/4}}$ to $P(K)\le2C e^{-cK^{5/4}}$. For each $K\ge K_1$ start above the particle number, where $P(2^jK)=0$, and induct back to $K$. All constants are independent of the starting index. Taking $D=\max(2C,e^{cK_1^{5/4}})$ also covers the smaller thresholds. Finally, summing over integer counts $k$ bounds the moment by $D\sum_{k\ge0}e^{-(c/2)k^{5/4}}\le D/(1-e^{-c/2})$. $\square$

Lean: `PhysicalBoundary.GibbsCell.netGain_transfer`, `RadialCountGate.upper_transition_of_restricted`, `PhysicalBoundary.gibbs_capped_of_large`, `local_count_exp_moment_of_upper_transition`, `PhysicalBoundary.gibbs_count_exp_moment_of_calibrated_chart`, `PhysicalBoundary.GibbsCountExpMoment`, `PhysicalBoundary.gibbs_count_exp_moment`.

## 9. The tagged Hessian

We move a tagged electron from a high momentum mode into a nearby orbital. The more electrons there are nearby, the shorter we make the move. This lets the field bound of Lemma 6.2 control the change in the smooth part of the potential without a count weight on the field. Proposition 8.1 controls the extra kinetic energy of localisation.

Let $W(y,R)$ be the projection of the closed ball of radius $2R$ about $y$ onto $Q_l$, and write $n_U=n(U)$. Let $\theta_{y,a}$ be the periodisation of a smooth radial cutoff between zero and one, equal to one on the ball of radius $a$ about $y$ and supported in the closed ball of radius $2a$. We take $l$ large enough that all fixed balls used below project injectively. We can then work in coordinates centred at $y$ even when a ball crosses a face of the supercell.

**Theorem 9.1 (weighted tagged Hessian).** For each integer $m\ge1$ and $a,R>0$ there is $H$ such that for all sufficiently large $l$, all Gibbs states $\Gamma_l$ and all centres $y$,
$$
\sum_t w_t\int\sum_i\theta_{y,a}(x_i)(1+n_{W(y,R)})^m
\left(|\Psi_t|^2+|\nabla_i\Psi_t|^2+|D_i^2\Psi_t|^2\right)\,dX\le H .
$$
Here $X$ includes all spatial and spin variables, and $|D_i^2 u|^2=\sum_{\alpha,\gamma=1}^3|\partial_{i,\alpha}\partial_{i,\gamma}u|^2$.

*Proof.* Write $[f]_J=\sum_{t<J}w_t\int f(\Psi_t,X)\,dX$, with $u$ standing for $\Psi_t$ inside the brackets. We retain this truncation until the last step. Let $A_J(y)$ be the Hessian term of the assertion with $t<J$. Its supremum over $y$ is finite at fixed $l,J$ by Lemma 6.1 and $n_U\le N$.

We first show how to bound $A_J(y)$ by a weighted first derivative on a larger ball. Choose a fixed $b$ large compared with $a,R$, the smear radius $\varepsilon$ of Section 6 and one unit of length. Put
$$
\chi=\theta_{y,b},\qquad U=W(y,b),\qquad n=n_U,\qquad
N_\chi=\sum_i\chi(x_i),\qquad Y(u)=\sum_{x_i\in U}|\nabla_i u|^2 .
$$
For $k=\max(4m+9,5m+8)$ and $p=k+2$ we will prove
$$
 A_J(y)\le C\big(1+[(1+n)^p Y(u)]_J\big). \tag{9.1}
$$
Here and below $C$ may depend on $m,a,R,b$ and the fixed cutoffs, but not on $y$, $J$, $l$ or the spin sector. Every term $[(1+n)^d|u|^2]_J$ with fixed $d\ge0$ is bounded by Proposition 8.1. Indeed, cover $U$ by a fixed number of balls of the radius in that proposition, bound $n$ by the sum of their counts and use the exponential moment on each ball, since a finite sum is bounded by the number of terms times their maximum. This also applies to any fixed enlargement of $U$.

**Localising the count and the tag.** For $j=0,1,\ldots$ set
$$
 K=4\cdot 2^j,\qquad G_K=g((1+N_\chi)/2^j),\qquad h=K^{-(m+2)/2},
$$
where $0\le g\le1$ is smooth, one on $[1,2]$ and zero off $[1/2,4]$. At every configuration some $G_K$ equals one. The count cutoff and its derivatives vanish outside
$$
 I_K=\{K/8\le 1+N_\chi\le K\}.
$$
By dyadic spacing at most five of these sets meet at any configuration, and only finitely many occur at fixed $N$. On $I_K$ the ball $B_b(y)$ contains at most $K$ electrons, and $K\le8(1+n)$.

Cover the support of $\theta_{y,a}$ by cubes of side $h$ on a Cartesian grid. Use smooth cutoffs $P_c$, one on a neighbourhood of each cube $c$, obtained by rescaling a fixed cutoff supported within distance $2h$ of the cube centre. There are at most $Ch^{-3}$ cubes, their enlarged supports have bounded overlap and $|D^rP_c|\le Ch^{-r}$ for $r=1,2$. We take $b$ large enough that $W(y,R)$, the balls of radius $4h$ about the cube centres and their fixed smearing neighbourhoods lie inside $B_b(y)$ for all $h\le1$.

Use the annihilation and creation operators $a(f),a^\dagger(f)$ of Section 7. For a reciprocal vector $\kappa$ of $Q_l$ and spin $s$ put
$$
 e_{\kappa,s}(x,\sigma)=|Q_l|^{-1/2}e^{i\kappa\cdot x}\mathbf1_{\sigma=s},
 \qquad f=P_c e_{\kappa,s},\qquad \lambda=|\kappa|^2/2 .
$$
For $v=G_Ku$, Parseval and antisymmetry give
$$
 \sum_{\kappa,s}\lambda^2\|a(f)v\|^2
 =\tfrac14\sum_i\int |D_i^2(P_c(x_i)v)|^2\,dX .
$$
Indeed, the Fourier multiplier after summing all second derivative squares is $|\kappa|^4$. The same sum thus controls mixed derivatives as well as the diagonal ones retained in `PhysicalBoundary.weighted_hessian_fourier_readout`. On each cube $P_c=1$ and $G_K$ is locally constant in the tag variable, since $\chi=1$ there. Selecting at each configuration a shell with $G_K=1$ gives $1+n_{W(y,R)}\le1+N_\chi\le K$. Summing the nonnegative integrals over all cubes and shells therefore gives
$$
 A_J(y)\le4\sum_K K^m\sum_c\sum_{\kappa,s}\lambda^2
 \sum_{t<J}w_t\|a(f)G_K\Psi_t\|^2 . \tag{9.2}
$$
For $\lambda\le K$, bound $\lambda^2$ by $K^2$. Parseval without derivatives gives $\int\sum_i P_c(x_i)^2|v|^2\,dX$ for the sum of removal norms squared. On $I_K$, $\sum_{c,i}P_c(x_i)^2\le CK$ by overlap. The contribution of these modes is at most $C[(1+n)^{m+3}|u|^2]_J$.

Lean: `PhysicalBoundary.window_count_moment`, `PhysicalBoundary.TaggedHessian.shellGate_covers`, `PhysicalBoundary.TaggedHessian.padded_sum_le`, `PhysicalBoundary.weighted_shell_low_modes`.

**Moving an electron.** For each cube and spin choose $2K$ normalised smooth orbitals $z$ of spin $s$, with disjoint supports in the ball of radius $4h$ about the centre. Use rescaled copies of a single bump in balls of radius comparable to $hK^{-1/3}$, obtained by subdividing an inscribed cube into $\lceil(2K)^{1/3}\rceil^3$ equal cubes. With $\operatorname{av}_z$ denoting the arithmetic mean and $T_1=-\tfrac12\Delta$, scaling and disjointness give
$$
 \|T_1z\|^2\le Ch^{-4}K^{4/3},\qquad
 \operatorname{av}_z |z(x,s)|^2\le Ch^{-3}. \tag{9.3}
$$
Set $B=a^\dagger(z)a(f)$ and $L=BG_K$. This replacement preserves the spin sector and commutes with $G_K$ because the old and new positions have $\chi=1$. For $v'=a(f)G_Ku$ the canonical anticommutation relations give
$$
 \operatorname{av}_z\|Lu\|^2=\|v'\|^2-\operatorname{av}_z\|a(z)v'\|^2
 \ge\tfrac12\|v'\|^2 .
$$
In fact Bessel's inequality on the union of the supports bounds $\sum_z\|a(z)v'\|^2$ by the integral of the number there against $|v'|^2$. At most $K$ remaining electrons lie there on the support of $v'$, by the count cutoff.

Write $H_l=T+\mathcal V$ with $T=\sum_i-\tfrac12\Delta_i$, and set $D=[H_l,L]+\lambda L$. For $\lambda>K$ we use
$$
 \lambda^2\sum_{t<J}w_t\|L\Psi_t\|^2
 \le 2\sum_{t<J}w_t\|D\Psi_t\|^2
 +\frac{2\lambda}{e\beta}e^{-\beta\lambda/4}\sum_r w_r\|L^*\Psi_r\|^2 . \tag{9.4}
$$
Indeed, give each transition $t\to r$ with $t<J$ mass $w_t|\langle\Psi_r,L\Psi_t\rangle|^2$. Its total mass $M$ is the sum on the left without $\lambda^2$. If $M>0$, normalise to a probability and write $d=E_r-E_t$. Then $M\mathbb E[(d+\lambda)^2]$ is the first sum on the right without the factor two. These identities use Lemma 6.1, since multiplication by $G_K$ and contraction and insertion of smooth orbitals preserve $H^2$ by differentiation in the remaining variables. By Jensen's inequality and $w_te^{-\beta d}=w_r$,
$$
 M e^{-\beta\mathbb E d}\le M\mathbb E e^{-\beta d}\le\sum_r w_r\|L^*\Psi_r\|^2 .
$$
Now $2(d+\lambda)^2-\lambda^2\ge2\lambda(d+\lambda/4)$ by completing the square. Take expectations and use $x\le e^{\beta x}/(e\beta)$ with $x=-\mathbb E d-\lambda/4$ to get (9.4). The case $M=0$ is immediate.

The reverse sum in (9.4) uses the full Gibbs state. We have $L^*=B^*G_K$, $\|B^*\|\le\|f\|\|z\|$ by the anticommutation relations and $\|f\|^2=|Q_l|^{-1}\int P_c^2\le C|Q_l|^{-1}$. Thus the sum is bounded by $C|Q_l|^{-1}\langle G_K^2\rangle_l$. In summing (9.4) with weight $K^m$, the factor $K^mh^{-3}$ from the weight and the cube count is bounded by $Ce^{\beta\lambda/8}$ for $\lambda>K$. Thus the total reverse contribution is bounded, since
$$
 \sum_K\langle G_K^2\rangle_l\le5,\qquad
 |Q_l|^{-1}\sum_\kappa\lambda e^{-\beta\lambda/8}\le C .
$$
For the latter bound, the reciprocal lattice is a fixed invertible linear image of $\mathbb Z^3/l$. Absorb $\lambda$ in half the exponential and use $\sum_{j\in\mathbb Z}e^{-cj^2/l^2}\le1+Cl$ by integral comparison.

Lean: `PhysicalBoundary.weighted_shell_banks_exist`, `PhysicalBoundary.shell_replacement_vacancy`, `PhysicalBoundary.GibbsCell.tagged_transfer_partial_coefficients`, `PhysicalBoundary.weighted_shell_spectral_transfer`, `PhysicalBoundary.weighted_gibbs_high_reverse_heat`.

**The kinetic terms.** Averaging (9.4) over $z$ controls the high modes in (9.2), by the lower bound on $\operatorname{av}_z\|Lu\|^2$. It remains to estimate the average of $\|Du\|^2$, summed as in (9.2). We may include all Fourier modes. With $v=G_Ku$ we have
$$
 Du=a^\dagger(T_1z)a(f)v-a^\dagger(z)a((T_1-\lambda)f)v
       +B[T,G_K]u+[\mathcal V,B]v .
$$
The identity follows by differentiating the inserted orbital and integrating by parts in the removed variable. Derivatives on the other variables cancel. We bound the square by four times the sum of the squares.

For the first term, (9.3) and the Parseval identity for removal norms (stated before (9.2)) give a bound after summing over modes of $Ch^{-4}K^{4/3}\int n|v|^2\,dX$ per cube. Even counting every cube, the factor with the shell weight is
$$
 K^m h^{-7}K^{4/3}=K^{m+7(m+2)/2+4/3}\le K^k .
$$
Bounded overlap of $I_K$ thus gives a pure moment of order $k+1$.

For the second term, integrate by parts to move $T_1$ from $f$ onto $v$. Since $T_1e_{\kappa,s}=\lambda e_{\kappa,s}$, the negative contraction $-a((T_1-\lambda)f)v$ takes the same Fourier coefficients as in (9.2), now of
$$
 T_{1,i}(P_c(x_i)v)-P_c(x_i)T_{1,i}v
 =-\tfrac12(\Delta P_c)(x_i)v-\nabla P_c(x_i)\cdot\nabla_i v ,
$$
where $T_{1,i}=-\tfrac12\Delta_i$. Here $\nabla_i v=G_K\nabla_i u$ on the support of the cutoff derivatives. By Parseval and $\|a^\dagger(z)\|\le1$ the squared sum per cube is at most
$$
 C\int G_K^2\big(h^{-4}n|u|^2+h^{-2}Y(u)\big)\,dX .
$$
Both $K^mh^{-7}$ and $K^mh^{-5}$ are at most $K^k$. This gives a pure moment plus $C[(1+n)^kY(u)]_J$.

For the third term the product rule gives
$$
 [T,G_K]u=-\sum_i\left(\tfrac12(\Delta_iG_K)u+\nabla_iG_K\cdot\nabla_i u\right).
$$
Each differentiated multiplier is bounded by $C\mathbf1_{I_K}\mathbf1_U(x_i)$ by the chain rule. Hence $|[T,G_K]u|^2$ is at most $C\mathbf1_{I_K}(n^2|u|^2+nY(u))$ by Cauchy–Schwarz. Parseval for removal from this commutator and the bound $\sum_{c,i}P_c(x_i)^2\le CK$ on $I_K$ give a pure moment of order $m+3$ and $C[(1+n)^{m+2}Y(u)]_J$.

Lean: `PhysicalBoundary.weighted_gibbs_anchor_kinetic`, `PhysicalBoundary.weighted_gibbs_cutoff_kinetic`, `PhysicalBoundary.weighted_gibbs_gate_kinetic`.

**The Coulomb difference.** Write $X^{i\to r}$ for replacement of $x_i$ by $r$ with unchanged spin, and $\delta_i(r)=\mathcal V(X^{i\to r})-\mathcal V(X)$. For a fixed cube, spin and orbital $z$,
$$
 \sum_\kappa\|[\mathcal V,B]v\|^2
 \le K\int |v(X)|^2\sum_i P_c(x_i)^2
      \int |z(r,s)|^2|\delta_i(r)|^2\,dr\,dX . \tag{9.5}
$$
Indeed, the action of $B$ on an output configuration $X'$ is a sum over labels $i$ of spin $s$ of
$$
 z(x'_i,s)\int\overline{f(x,s)}\,v((X')^{i\to x})\,dx .
$$
This follows from antisymmetry, which cancels the insertion signs against the permutations returning each label to its place. The commutator inserts $\mathcal V(X')-\mathcal V((X')^{i\to x})$ in the integral. There are at most $K$ nonzero summands since $N_\chi$ is unchanged and $z$ lies where $\chi=1$. Apply Cauchy–Schwarz to the sum, then Parseval in $x$ and exchange the old and new positions in the integration. Dropping the spin restriction on the old label gives (9.5). The bounds below give square integrability of the kernels by Tonelli's theorem, justifying this use of Parseval.

Use the smear $\sigma_\varepsilon$ and $G_l^\varepsilon=G_l*\sigma_\varepsilon*\sigma_\varepsilon$ of Section 6. By (6.2) with $\xi=\sigma_\varepsilon*\sigma_\varepsilon$, $G_l-G_l^\varepsilon=w_\xi^{\rm per}-m_\xi$. The first term vanishes beyond distance $2\varepsilon$ and lies between zero and $1/|x|$ inside. The constant cancels in $\delta_i$. Thus $\delta_i$ is the increment for $G_l^\varepsilon$ plus a short-range increment bounded in absolute value by $\Pi_i(x_i)+\Pi_i(r)$, where
$$
 \Pi_i(x)=\sum_\alpha c_\alpha\,
       \frac{\mathbf1_{\{|x-b_\alpha|\le2\varepsilon\}}}{|x-b_\alpha|}.
$$
Here $b_\alpha$ are nuclei and electrons other than the tag in $U$, and $c_\alpha$ are their absolute charges. For $x$ in either orbital support, all poles within distance $2\varepsilon$ lie in $U$ since $b>2\varepsilon$. We take distances in the chart about $y$. The total charge in the sum is bounded by $C(1+n)$ since a fixed ball meets only boundedly many nuclear translates.

**The smeared increment.** Let $\phi_X$ and $E_\varepsilon=-\nabla\phi_X$ be the potential and field of the smeared configuration (Section 6). The increment for $G_l^\varepsilon$ is
$$
 -(\sigma_\varepsilon*\phi_X)(r)+(\sigma_\varepsilon*\phi_X)(x_i)+G_l^\varepsilon(0)-G_l^\varepsilon(r-x_i).
$$
The last two terms subtract the contribution of the old tag. By Parseval, with $\widehat\sigma_\varepsilon(\kappa)=\int\sigma_\varepsilon(x)e^{-i\kappa\cdot x}\,dx$,
$$
 0\le G_l^\varepsilon(0)-G_l^\varepsilon(r-x_i)
 =\frac{4\pi}{|Q_l|}\sum_{\kappa\ne0}|\widehat\sigma_\varepsilon(\kappa)|^2
       \frac{1-\cos(\kappa\cdot(r-x_i))}{|\kappa|^2}
 \le 2\pi\|\sigma_\varepsilon\|_2^2|r-x_i|^2 .
$$
The segment from $x_i$ to $r$ has length at most $Ch$ and its $\varepsilon$-neighbourhood lies in $U$. Along it, $|\nabla(\sigma_\varepsilon*\phi_X)|\le\|\sigma_\varepsilon\|_2\|E_\varepsilon\|_{L^2(U)}$. The squared increment is therefore at most $Ch^2(1+\int_U|E_\varepsilon|^2)$.

In (9.5), sum the squares of the input cutoffs over cubes and tags before integrating in $X$. The sum is at most $CK$ on $I_K$, and each output orbital has mass one. Together with the factor $K$ already in (9.5), the coefficient of the field energy is bounded by
$$
 CK^{m+2}h^2=C .
$$
This is the reason for the choice of $h$. Since $\sum_K G_K^2\le5$, the resulting bound is $C(1+\langle\int_U |E_\varepsilon|^2\rangle_l)\le C$ by Lemma 6.2 and translation symmetry.

**The two short-range terms.** For the new position, $\int_{B_b(y)}\Pi_i(r)^2\,dr\le C(1+n)^2$ by the triangle inequality in $L^2$, since each truncated inverse distance has bounded $L^2$ norm. The average density bound in (9.3) costs $Ch^{-3}$, and counting all cubes costs another $Ch^{-3}$. The resulting coefficient including the shell weight is $K^{m+1}h^{-6}=K^{4m+7}\le K^k$. There are at most $n$ old tags in the input supports. Summing the shells therefore costs at most a pure moment of order $k+3$.

For the old position the output integral has mass one. Choose a fixed smooth $\xi$ supported in $B_b(y)$ and equal to one on all input supports. By bounded cube overlap, $\sum_cP_c^2\le C\xi^2$. Sum $K^{m+1}G_K^2$ first, obtaining at most $C(1+n)^{m+1}$. For each $i$ freeze the other variables and let $n_-$ count the other electrons in $U$. Then $1+n\le2(1+n_-)$ and $\sum_\alpha c_\alpha\le C(1+n_-)$. By the triangle inequality and Hardy's inequality at each pole, applied to the zero extension in the tag variable,
$$
 \int \Pi_i(x_i)^2|\xi(x_i)u|^2\,dx_i
 \le C(1+n_-)^2\int|\nabla_i(\xi(x_i)u)|^2\,dx_i .
$$
Thus the sharp counts stay outside the differentiation. Restoring the other variables and summing over tags gives
$$
 C[(1+n)^{m+3}Y(u)+(1+n)^{m+4}|u|^2]_J .
$$
All kinetic exponents are at most $p$. This proves (9.1).

Lean: `PhysicalBoundary.uniform_restoredSelf_drop`, `PhysicalBoundary.weighted_gibbs_smearedCoulomb_bank`, `PhysicalBoundary.weighted_gibbs_short_anchor`, `PhysicalBoundary.weighted_gibbs_short_tag`, `PhysicalBoundary.weighted_gibbs_coulomb_columns`, `PhysicalBoundary.weightedShellTransfer_physical`.

**Absorption.** Set $\zeta=\theta_{y,2b}$, $U'=W(y,2b)$, $n'=n_{U'}$, and
$$
 b_i=\zeta(x_i)(1+\textstyle\sum_j\zeta(x_j))^p,\qquad
 X_J=\left[\sum_i b_i|\nabla_i u|^2\right]_J,\qquad
 D_J=\left[\sum_{x_i\in U'} |D_i^2u|^2\right]_J .
$$
As $\zeta=1$ on $U$, $X_J$ dominates the weighted kinetic term in (9.1). Integrating by parts twice on the torus gives
$$
 X_J=\left[-\sum_i b_i\operatorname{Re}(\overline u\,\Delta_i u)
             +\tfrac12\sum_i(\Delta_i b_i)|u|^2\right]_J .
$$
Only the $i$th summand in the smooth count depends on $x_i$. Hence $\sum_i b_i^2\le n'(1+n')^{2p}$ and $\sum_i|\Delta_i b_i|\le Cn'(1+n')^p$. By Cauchy–Schwarz, $|\Delta_i u|^2\le3|D_i^2u|^2$ and the pure moment bound of order $2p+1$, we have $X_J\le C(1+\sqrt{D_J})$.

Write $S_J=\sup_y A_J(y)$. A fixed number of balls of radius $a$ covers $U'$. Each lies where the corresponding translated tag cutoff is one, and every count weight is at least one. Thus $D_J\le CS_J$, uniformly in the centre. From (9.1),
$$
 S_J\le C(1+\sqrt{S_J}) .
$$
Young's inequality absorbs the square root, bounding $S_J$ and then $X_J$ independently of $l,J$ and the sector. Since $p\ge m$ and $U$ contains both the tag support and the count window, $X_J$ also bounds the required gradient term. The mass term costs only the moment of order $m+1$. Monotone convergence as $J\to\infty$ proves the theorem. $\square$

Lean: `PhysicalBoundary.GibbsCell.gibbs_count_energy`, `PhysicalBoundary.weightedTagHessBound_of_preAbsorption`, `PhysicalBoundary.gibbsWeightedTaggedHessian_of_moment_transfer`, `PhysicalBoundary.gibbsWeightedTaggedHessian_of_moment`, `PhysicalBoundary.GibbsWeightedTaggedHessian`.

**Corollary 9.2.** The tagged amplitude of Section 3 satisfies, uniformly for all sufficiently large $l$,
$$
 \int_Q\|D^2 F_l(x)\|^2\,dx\le C .
$$

*Proof.* Take $m=1$ and any fixed $a,R>0$ in Theorem 9.1. Drop the count weight and integrate in $y$ over $Q_l$. The integral of each tag cutoff is the same fixed positive number and the right side becomes $H|Q_l|$. Thus $l^{-3}\sum_t w_t\sum_i\|D_i^2\Psi_t\|_2^2\le C$. This sum equals the displayed integral by the definition of $F_l$ and the tiling of $Q_l$ by translates of $Q$. Changing the local lift of $x$ permutes the translate indices by a locally constant permutation, so the derivative norms agree on overlaps. In the diagonal formulation of `PhysicalBoundary.UniformTaggedHessian` the same conclusion follows by Parseval on $Q_l$, since $|\kappa|^4\le3\sum_\alpha \kappa_\alpha^4$. $\square$

Lean: `PhysicalBoundary.taggedShellTransfer_of_weightedHessian`, `PhysicalBoundary.taggedHessianLocalAbsorption_of_shellTransfer`, `PhysicalBoundary.uniformTaggedHessian_of_local_absorption`, `PhysicalBoundary.GibbsCell.tagHessianCost`, `PhysicalBoundary.UniformTaggedHessian`.

## 10. The signed Ward equation and the limit density

This section turns the three estimates of Sections 7–9 into an equation for $\Delta\rho_l$ whose right side is bounded in $L^3(Q)$ after the nuclear singularity is moved to the left. It then passes to the limit $l\to\infty$. Throughout, $l$ is large and $\Gamma_l$ is any Gibbs state of the supercell, in any spin sector.

### 10.1 Regularity of the density

Recall from Section 3 that $F_l:\mathbb R^3\to\mathcal H$ is the tagged amplitude, $\rho_l=\|F_l\|^2$, and the functions $\|F_l\|$, $\|\nabla F_l\|$ and $\|D^2F_l\|$ are $\Lambda$-periodic. Write the kinetic stress as
$$
\mathcal S_{jk}(x)=\operatorname{Re}\langle\partial_jF_l(x),\partial_kF_l(x)\rangle,\qquad (\operatorname{div}\mathcal S)_k=\sum_j\partial_j\mathcal S_{jk}.
$$

**Lemma 10.1.** For all large $l$:

1. $\rho_l\le C$ on $Q$;
2. $\|\nabla\rho_l\|_{L^6(Q)}\le C$ and $\|\Delta\rho_l\|_{L^2(Q)}\le C$;
3. $\|\operatorname{div}\mathcal S\|_{L^{3/2}(Q)}\le C$.

*Proof.* $\int_Q\|F_l\|^2=q$. The kinetic bound of Lemma 6.2 gives $\int_Q\|\nabla F_l\|^2\le C$, and Corollary 9.2 gives $\int_Q\|D^2F_l\|^2\le C$. So $F_l$ is bounded in $H^2$ of a fixed neighbourhood of $Q$, with values in $\mathcal H$. The Sobolev embeddings $H^2\subset C^0$ and $H^1\subset L^6$ in three dimensions hold for Hilbert-space-valued functions with the same constants. Hence $\|F_l\|\le C$ and $\|\nabla F_l\|\in L^6$ with bounded norm.

(1) is $\rho_l=\|F_l\|^2$. For (2), $\nabla\rho_l=2\operatorname{Re}\langle F_l,\nabla F_l\rangle$ is bounded by $2\|F_l\|\,\|\nabla F_l\|$, and
$$
\Delta\rho_l=2\operatorname{Re}\langle F_l,\Delta F_l\rangle+2\|\nabla F_l\|^2 ,
$$
where the first term is in $L^2$ and the second in $L^3\subset L^2$. For (3), $(\operatorname{div}\mathcal S)_k=\operatorname{Re}\langle\Delta F_l,\partial_kF_l\rangle+\sum_j\operatorname{Re}\langle\partial_jF_l,\partial_j\partial_kF_l\rangle$, a sum of products of a function in $L^2$ and a function in $L^6$, hence in $L^{3/2}$ by Hölder's inequality. $\square$

Lean: `PhysicalBoundary.folded_nuclear_force_of_intensive_hessian` (the ceiling and $V\nabla\rho_l\in L^{3/2}$), `PhysicalBoundary.uniformStressDivergence_of_hessian`.

### 10.2 The Ward identity

The Gibbs state is stationary under smooth deformations of space. Let $X$ be a smooth $\Lambda$-periodic vector field on $\mathbb R^3$, viewed also on $Q_l$. Deforming each electron along $X$ gives the identity of the next lemma. Write the potential energy of $H_l$ as $\mathcal U_l=\sum_i-V(x_i)+\sum_{i<j}G_l(x_i-x_j)$, and define the *pair force density*
$$
P_l(x)=\frac1{l^3}\sum_{\lambda}\sum_tw_t\sum_i\int|\Psi_t|^2\sum_{j\ne i}\nabla G_l(x_i-x_j)\,\Big|_{x_i=x+\lambda}\,d(\text{other variables}),
$$
the folded expectation of the gradient of the electron–electron energy at the tagged electron.

**Lemma 10.2 (Ward identity).** For every $l$, in the sense of distributions on $Q$,
$$
\tfrac14\nabla\Delta\rho_l=\operatorname{div}\mathcal S-\rho_l\nabla V+P_l . \tag{10.1}
$$

*Proof.* Let $A=\sum_iA_i$ with $A_i=X(x_i)\cdot\nabla_i+\tfrac12(\operatorname{div}X)(x_i)$, the generator of the unitary group that moves every electron along the flow of $X$. Each $A_i$ is skew-adjoint on the space of labelled electrons and maps $H^2$ into $H^1$. The individual $A_i$ need not preserve antisymmetry, but $A$ does, and $A$ preserves the spin sector because it acts only on spatial coordinates. We first take $\Psi_t$ replaced by smooth functions and pass to $\Psi_t$ by $H^2$ approximation, using the bounds below. For an eigenfunction, $H_l\Psi_t=E_t\Psi_t$ with $E_t$ real and $\langle\Psi_t,A\Psi_t\rangle$ imaginary, so $\operatorname{Re}\langle H_l\Psi_t,A\Psi_t\rangle=0$. The cross terms $\operatorname{Re}\langle-\frac12\Delta_i\Psi_t,A_j\Psi_t\rangle$ with $i\ne j$ vanish: integrate by parts once in $x_i$, and use that $\nabla_i$ commutes with $A_j$ and that $A_j$ is skew. Integrating by parts on $Q_l$, for one electron with kinetic energy $\tfrac12|\nabla\psi|^2$,
$$
2\operatorname{Re}\langle-\tfrac12\Delta\psi,A\psi\rangle=\sum_{j,k}\int\partial_jX_k\operatorname{Re}(\overline{\partial_j\psi}\,\partial_k\psi)-\tfrac14\int\Delta(\operatorname{div}X)\,|\psi|^2 ,
$$
because the terms $X_k\operatorname{Re}(\overline{\partial_j\psi}\,\partial_j\partial_k\psi)=\tfrac12X\cdot\nabla|\nabla\psi|^2$ and $\tfrac12(\operatorname{div}X)|\nabla\psi|^2$ cancel after one integration by parts. For the potential, $2\operatorname{Re}\langle\mathcal U_l\Psi_t,A\Psi_t\rangle=\int\mathcal U_l\operatorname{div}(X|\Psi_t|^2)=-\int X\cdot\nabla\mathcal U_l\,|\Psi_t|^2$, with $X$ and $\nabla$ acting in all electron coordinates. This is legitimate because $\nabla_i\mathcal U_l$ is a sum of terms bounded by $C|x_i-y|^{-2}$. Let $\xi$ be a cutoff equal to one on a ball $B'$ about the pole $y$ and supported in a larger ball that projects injectively onto $Q_l$, with distances taken on the torus. Write $|\Psi_t|^2=\xi^2|\Psi_t|^2+(1-\xi^2)|\Psi_t|^2$. Euclidean Hardy's inequality for $\xi\Psi_t$ in $x_i$ bounds the first part, and $|x_i-y|^{-2}\le C$ on the support of $1-\xi^2$, which lies off $B'$, bounds the second. Together they give $\int|x_i-y|^{-2}|\Psi_t|^2\le C\int(|\nabla_i\Psi_t|^2+|\Psi_t|^2)$, uniformly in the pole. Multiply by $w_t$, sum over $t$, and fold over translates. The sums converge at fixed $l$: by Lemma 6.1, $\|\Psi_t\|_{H^2}\le C_l(1+|E_t|)$, and $(1+|E_t|)^2e^{-\beta E_t}\le Ce^{-\beta E_t/2}$ on the spectrum, which is bounded below, while $\operatorname{Tr}e^{-\beta H_l/2}<\infty$. With $\nabla_i\mathcal U_l=-\nabla V(x_i)+\sum_{j\ne i}\nabla G_l(x_i-x_j)$ the result is
$$
\int_Q\sum_{j,k}\partial_jX_k\mathcal S_{jk}-\tfrac14\int_Q\Delta(\operatorname{div}X)\,\rho_l+\int_QX\cdot\nabla V\rho_l-\int_QX\cdot P_l=0
$$
for every $X$, which is (10.1) tested against $X$. $\square$

Lean: `PhysicalBoundary.GibbsCell.canonical_ward_balance` (the identity on each Fourier mode of $X$). The nuclear-subtracted form of Section 10.4 is `PhysicalBoundary.GibbsCell.measured_signed_ward_mode`.

### 10.3 The pair force

Use the smear $\sigma_\varepsilon$ of Section 6 and split the pair kernel as
$$
G_l=G_l^\varepsilon+g,\qquad G_l^\varepsilon=G_l*\sigma_\varepsilon*\sigma_\varepsilon .
$$
By (6.2), $\nabla g$ is supported in $|z|\le2\varepsilon$, and $|\nabla g(z)|\le2|z|^{-2}$ there, since the field of a radial unit charge is at most the field of a point charge. This splits $P_l=P_l^{\rm short}+P_l^{\rm long}$.

**Lemma 10.3 (pair force).** For all sufficiently large $l$, $\|P_l^{\rm short}\|_{L^{3/2}(Q)}+\|P_l^{\rm long}\|_{L^{3/2}(Q)}\le C$.

*Proof of the short part.* Let $\mathcal H_2$ be the Hilbert space of square-summable families indexed by an eigenstate $t$, an ordered pair of distinct labels $(i,j)$, a translate $\lambda$ and the spins of electrons $i$ and $j$, with values in $L^2$ of the other $N-2$ electrons. The *pair amplitude* is the $\mathcal H_2$-valued function on $\mathbb R^3\times\mathbb R^3$
$$
\Phi_l(x,y)_{t,i,j,\lambda}=\sqrt{w_t/l^3}\ \Psi_t\big|_{x_i=x+\lambda,\ x_j=y+\lambda},
$$
with $x+\lambda$ and $y+\lambda$ read in $Q_l$. Then $\|\Phi_l(x,y)\|^2$ is the folded pair density, and
$$
P_l^{\rm short}(x)=\int_{\mathbb R^3}\nabla g(x-y)\,\|\Phi_l(x,y)\|^2\,dy ,
$$
where $\nabla g$ denotes its single compactly supported lift to $\mathbb R^3$, so the integral runs over $|x-y|\le2\varepsilon$, a ball that projects injectively onto $Q_l$. Let $\zeta$ be a smooth function of $x-y$, equal to one on $|x-y|\le2\varepsilon$ and supported in $|x-y|\le4\varepsilon$. Hardy's inequality $\int\|f(y)\|^2|y-x|^{-2}dy\le4\int\|\nabla f\|^2dy$ in the partner variable $y$, centred at the tagged position $x$, gives
$$
|P_l^{\rm short}(x)|\le2\int\frac{\|\zeta\Phi_l(x,y)\|^2}{|x-y|^2}\,dy\le8\int\|\nabla_y(\zeta\Phi_l)(x,y)\|^2\,dy . \tag{10.2}
$$

Let $\chi\in C_c^\infty(\mathbb R^3)$ be equal to one on a bounded fundamental domain of $\Lambda$, which we identify with $Q$, and supported in its unit neighbourhood. Put $\Omega(x,y)=\chi(x)\zeta(x-y)\Phi_l(x,y)$, a compactly supported $\mathcal H_2$-valued function on $\mathbb R^6$. We claim that
$$
\|\Omega\|_{L^2}+\|\Delta_x\Omega\|_{L^2}+\|\Delta_y\Omega\|_{L^2}+\|\nabla_x\Omega\|_{L^2}+\|\nabla_y\Omega\|_{L^2}\le C .\tag{10.3}
$$
Both $x$ and $y$ are positions of tagged electrons, and $\|\Phi_l(x,y)\|^2$ is symmetric under exchange of the two tags. Exchanging the tags turns $\chi(x)$ into $\chi(y)$; since $|x-y|\le4\varepsilon$ on the support of $\zeta$, the terms in $y$ obey the same estimate as the terms in $x$, with $Q$ replaced by a slightly larger neighbourhood. So it suffices to bound the terms in $x$. Expanding $\Delta_x\Omega$ by the product rule gives $\chi\zeta\Delta_x\Phi_l$ plus terms with derivatives of $\chi$ or $\zeta$ multiplying $\Phi_l$ or $\nabla_x\Phi_l$. Each term is bounded by the expression in Theorem 9.1 with $m=1$, as follows. The support of $\chi$ is covered by a fixed number of translates of $Q$. On the support of $\zeta$, the partner $j$ lies within $4\varepsilon$ of the tag $x_i$. Thus
$$
\int_{{\rm supp}\,\chi}\int_{|x-y|\le4\varepsilon}\|\partial^\alpha_x\Phi_l(x,y)\|^2\,dy\,dx\le\frac {C_1}{l^3}\sum_tw_t\int\sum_i n(B_{4\varepsilon}(x_i))\,|\partial^\alpha_i\Psi_t|^2\,dX
$$
for each derivative $\partial^\alpha$ of order at most two; the derivatives of $\zeta$ are bounded, so this also covers them. Here the integral over $x$ in the support of $\chi$ was unfolded over the translates $\lambda$, which cover $Q_l$ with bounded overlap. Take the cutoff radius of Theorem 9.1 equal to $\varepsilon$ and its window parameter equal to $3\varepsilon$. If $|y-x_i|\le\varepsilon$, then $\theta_{y,\varepsilon}(x_i)=1$ and $B_{4\varepsilon}(x_i)\subset W(y,3\varepsilon)$, the closed ball of radius $6\varepsilon$. Averaging over $y$ in the ball of radius $\varepsilon$ about $x_i$ therefore bounds the right side by
$$
\frac{C_1}{|B_\varepsilon|\,l^3}\int_{Q_l}\sum_tw_t\int\sum_i\theta_{y,\varepsilon}(x_i)\bigl(1+n_{W(y,3\varepsilon)}\bigr)|\partial^\alpha_i\Psi_t|^2\,dX\,dy\le\frac{C_1H|Q_l|}{|B_\varepsilon|\,l^3}=C ,
$$
by Theorem 9.1 and translation symmetry. This proves (10.3).

The mixed derivatives follow from the pure ones. By Plancherel on $\mathbb R^6$ in the variables $(\xi,\kappa)$ dual to $(x,y)$, and $|\xi|^2|\kappa|^2\le\tfrac12(|\xi|^4+|\kappa|^4)$,
$$
\|\nabla_x\nabla_y\Omega\|_{L^2}^2\le\tfrac12\bigl(\|\Delta_x\Omega\|_{L^2}^2+\|\Delta_y\Omega\|_{L^2}^2\bigr)\le C .
$$
Hence $u(x)=\|\nabla_y\Omega(x,\cdot)\|_{L^2_y}$ is in $H^1(\mathbb R^3)$, by Kato's inequality $|\nabla u|\le\|\nabla_x\nabla_y\Omega(x,\cdot)\|_{L^2_y}$, and Sobolev gives $\|u\|_{L^6}\le C$. On $Q$ we have $\chi=1$, so the right side of (10.2) is $8u(x)^2$, which is bounded in $L^3(Q)\subset L^{3/2}(Q)$.

*Proof of the long part.* Since $G_l^\varepsilon=G_l*\sigma_\varepsilon*\sigma_\varepsilon$, the force $\sum_{j\ne i}\nabla G_l^\varepsilon(x_i-x_j)$ on the tagged electron is the average, over the smear $\sigma_\varepsilon(\cdot-x_i)$, of the electric field of the other smeared electrons. Compare it with the field $E_\varepsilon$ of the whole smeared configuration (Section 6). The field of electron $i$ itself averages to zero over its own radial smear, because $\nabla G_l$ is odd. The field of the smeared nuclei is $-\nabla(V*\sigma_\varepsilon)$, which is bounded. Hence
$$
\Bigl|\sum_{j\ne i}\nabla G_l^\varepsilon(x_i-x_j)\Bigr|\le\|\sigma_\varepsilon\|_2\,\|E_\varepsilon\|_{L^2(B_\varepsilon(x_i))}+C .
$$
At each $x$, $P_l^{\rm long}(x)$ is the integral of these forces with respect to the measure $\sum_t w_t l^{-3}|\Psi_t|^2$ on the other variables, summed over $i$ and $\lambda$ with $x_i=x+\lambda$. This measure has total mass $\rho_l(x)$. By Hölder's inequality for this measure,
$$
|P_l^{\rm long}(x)|^{3/2}\le\rho_l(x)^{1/2}\times\bigl(\text{the integral of }|{\rm force}|^{3/2}\text{ against the same measure}\bigr).
$$
Integrate over $Q$ and use $\rho_l\le C$. Cover $Q_l$ by the $l^3$ translates $Q_\lambda$ of $Q$, and let $Q'_\lambda$ be the $\varepsilon$-neighbourhood of $Q_\lambda$. With $n_\lambda$ the number of electrons in $Q_\lambda$ and $\mathcal E_\lambda=\|E_\varepsilon\|_{L^2(Q'_\lambda)}$,
$$
\int_Q|P_l^{\rm long}|^{3/2}\le\frac C{l^3}\sum_\lambda\bigl\langle n_\lambda(1+\mathcal E_\lambda)^{3/2}\bigr\rangle_l\le\frac C{l^3}\sum_\lambda\langle n_\lambda^4\rangle_l^{1/4}\,\bigl\langle(1+\mathcal E_\lambda)^2\bigr\rangle_l^{3/4}\le C .
$$
The second inequality is Hölder's inequality with exponents $4$ and $4/3$. The fourth moment is bounded by Proposition 8.1, since $Q$ is covered by a fixed number of balls of radius $r$. The field moment is bounded by Lemma 6.2 and translation symmetry. $\square$

Lean: `PhysicalBoundary.uniformShortForceMajorant_of_weightedHessian` (from Theorem 9.1), `SharedWard.partner_hardy`, `PhysicalBoundary.uniformShortForceMajorant_of_pairLocalHessian`; `PhysicalBoundary.uniformLongPairForce_of_collar`, `SharedWard.longForceDensity_three_halves`; `PhysicalBoundary.uniformElectronicForce_of_pairForce`.

### 10.4 Moving the nuclear force to the left

**Proposition 10.4 (signed Ward bound).** For all large $l$ there is $R_l$ with $\|R_l\|_{L^3(Q)}\le C$ and
$$
\Delta\rho_l+4V\rho_l=R_l .
$$

*Proof.* Since $V\in W^{1,1}(Q)$ and $\rho_l\in W^{1,6}(Q)\cap L^\infty$, the product rule gives $\rho_l\nabla V=\nabla(V\rho_l)-V\nabla\rho_l$. Put $R_l=\Delta\rho_l+4V\rho_l$. It is in $L^2(Q)$, since $V\in L^2$ (Lemma 5.7) and $\rho_l$ is bounded. Then (10.1) reads
$$
\tfrac14\nabla R_l=Y_l,\qquad Y_l=\operatorname{div}\mathcal S+V\nabla\rho_l+P_l .
$$
Each term of $Y_l$ is bounded in $L^{3/2}(Q)$: the first by Lemma 10.1, the second by Hölder's inequality with $V\in L^2$ and $\nabla\rho_l\in L^6$, and the third by Lemma 10.3. The Sobolev–Poincaré inequality on $Q$ gives
$$
\Bigl\|R_l-⨍_QR_l\Bigr\|_{L^3(Q)}\le C\|\nabla R_l\|_{L^{3/2}(Q)}=4C\|Y_l\|_{L^{3/2}(Q)}\le C ,
$$
where $⨍_Q=|Q|^{-1}\int_Q$. The mean is $⨍_QR_l=4⨍_QV\rho_l$, because $\int_Q\Delta\rho_l=0$, and it is bounded by $C\|V\|_{L^1}\sup\rho_l$. $\square$

Lean: `PhysicalBoundary.eventual_signed_of_hessian_and_forces`, `PhysicalBoundary.signed_ward_divergence`.

### 10.5 The limit

**Proposition 10.5.** (1) Density limits exist. (2) Every density limit is $\nu=n\,dx$ with $n$ continuous on $Q$, $m\le n\le C$ for the constant $m>0$ of Proposition 7.1, $\int_Qn=q$, $\Delta n\in L^2(Q)$ and
$$
\Delta n+4Vn\in L^3(Q).
$$

*Proof.* (1) Each $\rho_l\,dx$ is a positive measure of mass $q$ on the compact space $Q$, so any sequence $l_j\to\infty$ has a weakly-$*$ convergent subsequence. (2) Let $\nu$ be the limit along $l_j$. By Lemma 10.1, $\rho_{l_j}$ is bounded in $L^\infty$ and $\Delta\rho_{l_j}$ in $L^2$, so $\rho_{l_j}$ is bounded in $H^2(Q)$. The embedding $H^2(Q)\subset C^0(Q)$ is compact, so a subsequence converges uniformly to a continuous $n$. Testing against continuous $f$ shows $\nu=n\,dx$; since $\nu$ determines $n$, the whole sequence converges uniformly to $n$. Then $n\le C$ and $\int_Qn=q$. Along a further subsequence $\Delta\rho_{l_j}\rightharpoonup\Delta n$ weakly in $L^2$ and $R_{l_j}\rightharpoonup R$ weakly in $L^3$, while $V\rho_{l_j}\to Vn$ in $L^2$. So $\Delta n+4Vn=R$ in distributions. The floor $n\ge m$ is Proposition 7.1. $\square$

Lean: `PhysicalBoundary.exists_gibbsLimit` (1); `PhysicalBoundary.gibbs_signed_density_limit_eventually`, `PhysicalBoundary.gibbsWardPassage_of_eventual_signed_and_spectator` and `PhysicalBoundary.gibbs_ward_passage` (2). The conclusion of (2) is the structure `PhysicalBoundary.WardLimit`.

## 11. The inverse problem for a positive $W^{2,2}$ density

This section is about one-body operators only. Fix $\beta>0$ and work at chemical potential $0$.

**Theorem 11.1.** Let $n$ be continuous on $Q$ with $n\ge m>0$ and $\Delta n\in L^2(Q)$. Then some real $v\in L^2(Q)$ represents $n$ at $(\beta,0)$, and $v-\Delta n/(4n)\in L^3(Q)$.

The second statement is Corollary 5.5. The first is proved by a fixed-point argument for the orbital identity of Lemma 5.4: the identity $\frac14\Delta r=vr+\tau-e$ says that a potential representing $n$ is a fixed point of $v\mapsto(\frac14\Delta n+e-\tau)/r$. Section 11.1 sets up the map, Section 11.2 proves the a priori bound that makes the fixed-point argument work, and Section 11.3 finishes the proof.

Lean: `PhysicalBoundary.direct_h2_residual_inverse`, `ContinuumTarget.direct_continuum_inverse`.

Notation. In this section $dx$ is the normalised measure on $Q$ (total mass one), $\operatorname{vol}(U)$ is the normalised volume of $U\subset Q$ (so $|Q|$ always denotes the physical volume of the cell), and eigenfunctions are normalised in $L^2(Q,dx)$, as in Section 3. This normalisation is used only in this section; Sections 3, 5 and 12 use the physical measure. Write $f_j(k)=f_{\beta,0}(\varepsilon_j(k))$. For a potential $v$ write $d_k(x)=\sum_jf_j(k)|\varphi_j(k)(x)|^2$ for the density of the fibre $k$, so the represented density is $r=|Q|^{-1}⨍_Bd_k\,dk$ (Section 3). The forward fields $r,e,\tau$ of $v$ are those of Section 5. A *fibred operator* is a measurable family $\gamma=(\gamma(k))_{k\in B}$ of trace-class operators on $L^2(Q)$ with $0\le\gamma(k)\le2$, finite integrated trace $⨍_B\operatorname{Tr}\gamma(k)\,dk$ and finite kinetic energy $⨍_B\operatorname{Tr}(\frac12D_k^*D_k\gamma(k))\,dk$. Its density is the function $\rho_\gamma$ with $\int_Q\phi\,\rho_\gamma\,dx=|Q|^{-1}⨍_B\operatorname{Tr}(\phi\,\gamma(k))\,dk$ for every bounded $\phi$, and its entropy is the fermionic entropy with spin,
$$
S(\gamma)=-⨍_B\operatorname{Tr}\bigl[\gamma\log(\gamma/2)+(2-\gamma)\log(1-\gamma/2)\bigr]dk\ \ge0 .
$$
The Fermi–Dirac state $\gamma_v(k)=f_{\beta,0}(h_v(k))$ minimises $\mathcal F_v(\gamma)=⨍_B\operatorname{Tr}(h_v(k)\gamma(k))\,dk-\beta^{-1}S(\gamma)$ over fibred operators (Gibbs variational principle, fibre by fibre).

### 11.1 The fixed-point map

**Lemma 11.2 (the forward map is compact).** If $v_i\rightharpoonup v$ weakly in $L^2(Q)$, then $r(v_i)\to r(v)$ and $e(v_i)\to e(v)$ uniformly on $Q$, and $\tau(v_i)\to\tau(v)$ in $L^2(Q)$.

*Proof.* The set $\{|f|^2:\|f\|_{H^1}\le1\}$ is precompact in $L^2$, because $H^1\subset L^4$ compactly (Rellich). Hence $\int v_i|f|^2\to\int v|f|^2$ uniformly for $\|f\|_{H^1}\le1$, so the fibre forms converge uniformly relative to the $H^1$ norm, and $h_{v_i}(k)\to h_v(k)$ in norm-resolvent sense for each $k$. Fix $k$ and an accuracy $\eta>0$. By Lemma 5.1(3) and the exponential decay of $f$, choose a cutoff $E_*$ in the resolvent set of $h_v(k)$ so large that the bands above $E_*$ contribute less than $\eta$ to each output norm, for every $i$. Then choose $\delta>0$, and around each distinct eigenvalue $\lambda_q<E_*$ of $h_v(k)$ choose an interval $I_q$ of length at most $\delta$, with endpoints in the resolvent set, the intervals disjoint. For large $i$ the spectral projections $\Pi_{i,q}$ of $h_{v_i}(k)$ onto $I_q$ are Riesz projections that converge in norm to the eigenprojection $\Pi_q$ of $h_v(k)$, and they have no spectrum below $E_*$ outside the $I_q$. Project an orthonormal basis of the range of $\Pi_q$ by $\Pi_{i,q}$ and orthonormalise. The resulting bases converge in $L^2$, and they are bounded in $H^2$ by the graph-norm bound $\|\psi\|_{H^2}\le C(\|h_{v_i}(k)\psi\|+\|\psi\|)\le C(1+\sup|I_q|)$ on the range of $\Pi_{i,q}$ (Lemma 5.1(1)–(2), uniformly for $\|v_i\|_2\le b$), and so converge in $C^0$ and in $W^{1,4}$, because $H^2$ embeds compactly in both. Within $I_q$, replace the occupations $f(\varepsilon)$ and the weights $f(\varepsilon)\varepsilon$ of $h_{v_i}(k)$ by their values at $\lambda_q$, with an error that tends to zero with $\delta$. The fibre contributions of each cluster to $d_k$, $e$ and $\tau$ therefore converge in $C^0$, $C^0$ and $L^2$. The bands above $E_*$ were handled by the choice of $E_*$. No common spectral gap over the zone is needed. The fibre contributions are bounded uniformly in $k$ and $i$, so we integrate in $k$ by dominated convergence. $\square$

Lean: `ContinuumTarget.forwardFields_tendsto_of_weak`; strong continuity is `ContinuumTarget.continuous_forwardFields`; the modules `ContinuumTargetForward*`.

**Lemma 11.3 (floor on bounded sets).** For every $b$ there is $m_b>0$ with $r(v)\ge m_b$ on $Q$ whenever $\|v\|_2\le b$.

*Proof.* For one $v$ and one $x$, $r(v)(x)>0$: at each $k$ the eigenfunctions span a dense subspace of $H^2\subset C^0$, which contains approximations of the constant function, so some eigenfunction is nonzero at $x$, and every occupation is positive. So $d_k(x)>0$ for every $k$, and $d_k(x)$ is measurable in $k$. The function $(v,x)\mapsto r(v)(x)$ is continuous on the product of the weakly compact ball $\{\|v\|_2\le b\}$ and $Q$, by Lemma 11.2. A positive continuous function on a compact set has a positive minimum. $\square$

Lean: `ContinuumTarget.trial_ball_density_floor`, which states the floor almost everywhere; continuity of $r(v)$ extends it to every point.

**The corrected map.** Let $n_0>0$ be the constant density of the free gas ($v=0$), and for $0\le s\le1$ let $n_s=(1-s)n_0+sn$. Fix a radius $b_0$ (chosen in Section 11.3), let $m_*=m_{b_0+1}$ from Lemma 11.3, and write $\bar r=\max(r,m_*)$, which equals $r$ when $\|v\|_2\le b_0+1$. Define
$$
\mathcal C_s(v)=\frac{\frac14\Delta n_s+e-\tau}{\bar r}+\kappa_s,\qquad \kappa_s(v)=\int_Q(r-n_s)\,dx .
$$
The constant $\kappa_s$ corrects the mass; without it a fixed point would represent $n_s$ only up to an additive constant in the density. By Lemma 11.2, $(s,v)\mapsto\mathcal C_s(v)$ is continuous from $[0,1]\times L^2$ to $L^2$ and maps bounded sets to precompact sets.

**Lemma 11.4 (fixed points).** Let $\|v\|_2\le b_0+1$.

1. If $\mathcal C_s(v)=v$, then $v$ represents $n_s$.
2. If $t\,\mathcal C_0(v)=v$ for some $0\le t<1$, then $v=0$.

*Proof.* (1) Multiply $v=\mathcal C_s(v)$ by $r$ and use Lemma 5.4: $\frac14\Delta(r-n_s)=\kappa_sr$. Integrating over $Q$ gives $\kappa_s\int_Qr=0$, so $\kappa_s=0$. Then $r-n_s$ is harmonic on the torus, hence constant, and the constant is $\kappa_s=0$.

(2) For $t=0$ there is nothing to prove. For $0<t<1$, since $\Delta n_0=0$, Lemma 5.4 gives $(1-t)v=-t\,\Delta r/(4r)+t\kappa_0$. Multiply by $r-n_0$ and integrate. Using $\int_Q\Delta r=0$ and $\int_Q\Delta r/r=\int_Q|\nabla\log r|^2$,
$$
(1-t)\int_Qv\,(r-n_0)=\frac{tn_0}4\int_Q|\nabla\log r|^2+t\kappa_0^2\ \ge0 .
$$
The left side is $\le0$ by monotonicity of the density in the potential: for two potentials $u,w$ at the same chemical potential, $\int_Q(u-w)(r_u-r_w)\le0$. (Use the Fermi–Dirac state of each potential as a trial state in $\mathcal F$ of the other and add the two inequalities.) Both sides therefore vanish, so $r$ is constant, $\kappa_0=0$ gives $r=n_0$, and then $v=0$. $\square$

Lean: `ContinuumTarget.free_leg_fixedPoint`, `ContinuumTarget.integrated_density_comparison`, `ContinuumTarget.reciprocal_laplacian_nonneg`. The truncated map is `ContinuumTarget.correctedInLp`; `ContinuumTarget.correctedPotential` uses the untruncated denominator. Lean writes the mass correction as $c$ times the physical mass error; any $c>0$ works in Lemma 11.4.

### 11.2 The a priori bound

This is the main estimate of the section. It says that potentials representing a density in a fixed class are bounded in $L^2$.

**Proposition 11.5.** Given $0<m\le M$ and $K$, there is $P$ such that every real $v\in L^2(Q)$ that represents at $(\beta,0)$ a continuous density $n$ with $m\le n\le M$ and $\|\Delta n\|_2\le K$ satisfies $\|v\|_2\le P$.

As throughout Section 11, $dx$ is the normalised measure on $Q$ and $|Q|$ the physical volume. All constants in this subsection depend only on $\Lambda,\beta,m,M,K$, never on $v$. The proof runs through six steps. Let $\gamma(k)=f_{\beta,0}(h_v(k))$ be the Fermi–Dirac state of $v$, $T=⨍_B\operatorname{Tr}(\frac12D_k^*D_k\gamma(k))\,dk$ its kinetic energy, and $\varepsilon_0$ the lowest eigenvalue of $h_v(0)$.

**Step 1 (energy).** $T\le C$, $|\varepsilon_0|\le C$, $⨍_B\sum_jf_j|\varepsilon_j|^p\le C_p$ for every $p\ge1$, and $\|e\|_{L^2}\le C$.

*Proof.* $\gamma$ minimises $\mathcal F_v$ over all fibred operators. The potential term of a fibred operator with density $t\,n$ is $t\,|Q|\int_Qvn$. Compare $\gamma$ with the $k$-independent trial
$$
\gamma'_t=\tfrac{|Q|}J\sqrt{tn}\,P_J\sqrt{tn},
$$
where $P_J$ projects onto the $J$ plane waves of smallest momentum. Its density is $tn$, it satisfies $0\le\gamma'_t\le2$ for $t\le\frac32$ and the integer $J=\lceil\frac34|Q|M\rceil$, its entropy is nonnegative, and its kinetic energy is at most $C(\int_Q|\nabla\sqrt n|^2+J^{2/3})$, with $\int_Q|\nabla\sqrt n|^2\le\int_Q|\nabla n|^2/(4m)\le MK/(4m)$. The free entropy bound $\beta^{-1}S(\gamma)\le\frac12T+C$ comes from the Gibbs variational principle for the free fibres at inverse temperature $\beta/2$. At $t=1$ the trial has the same density $n$ as $\gamma$, so the potential terms cancel in $\mathcal F_v(\gamma)\le\mathcal F_v(\gamma'_1)$, and the remaining terms give $T\le C$. With $t=\frac12$ and $t=\frac32$ they give $|\int_Qvn|\le C$.

*Occupation moments.* For $\frac35<\alpha<1$, $⨍_B\sum_jf_j^\alpha\le C$. Indeed, expand in the plane waves $e_p$, $p\in\Lambda^*$. Hölder's inequality in $j$ gives $\sum_jf_j^\alpha|\langle e_p,\varphi_j\rangle|^2\le\gamma_{pp}^\alpha$ with $\gamma_{pp}=\langle e_p,\gamma(k)e_p\rangle\le2$. For $p\ne0$ and $k$ in the Voronoi cell $B$, $|p+k|\ge|p|/2$. So, separating $p=0$ and applying Hölder's inequality to the rest,
$$
\sum_p\gamma_{pp}^\alpha\le2+\Bigl(\sum_p|p+k|^2\gamma_{pp}\Bigr)^\alpha\Bigl(\sum_{p\ne0}(|p|/2)^{-2\alpha/(1-\alpha)}\Bigr)^{1-\alpha},
$$
and the last sum is finite because $2\alpha/(1-\alpha)>3$. Average over $k$ and use Jensen's inequality for $x\mapsto x^\alpha$ to bound the result by $C(1+T^\alpha)$. Since $f(\varepsilon)\le2e^{-\beta\varepsilon}$, $f(\varepsilon)\varepsilon_+^p\le C_pf(\varepsilon)^\alpha$, so every positive moment is bounded.

*The bottom $\varepsilon_0$.* By the diamagnetic inequality $|D_k\varphi|\ge|\nabla|\varphi||$, every eigenvalue of every fibre is $\ge\varepsilon_0$. Upper bound: all $f_j\le2e^{-\beta\varepsilon_0}$, so the mass $⨍_B\sum_jf_j=|Q|\int_Qn\ge|Q|m$ is at most $(2e^{-\beta\varepsilon_0})^{1-\alpha}⨍_B\sum_jf_j^\alpha$, and $\varepsilon_0\le C$. Lower bound: the first moment $⨍\sum_jf_j\varepsilon_j=T+|Q|\int_Qvn$ is bounded, and so is its positive part, so $⨍_B\sum_jf_j(\varepsilon_j)_-\le C$. Suppose $\varepsilon_0\le-1$. Let $g$ be a real normalised ground state of $h_v(0)$. Since $g$ is real, $\langle g,h_v(k)g\rangle=\varepsilon_0+\frac12|k|^2$. Let $r_B\le1$ be the radius of a ball about $0$ contained in $B$. Each fibre with $|k|\le r_B$ then has an eigenvalue $\le\varepsilon_0+\frac12\le\varepsilon_0/2<0$, occupied with $f\ge1$. These fibres contribute at least $c|\varepsilon_0|$ to the negative moment. Hence $\varepsilon_0\ge-C$, and all absolute moments are bounded.

*Energy density.* At each $x$, apply Cauchy–Schwarz jointly in $(j,k)$, with respect to the measure $|Q|^{-1}f_j(k)|\varphi_j(k)(x)|^2dk$, whose total mass is $n(x)$: $e^2\le\bigl(|Q|^{-1}⨍_B\sum_jf_j\varepsilon_j^2|\varphi_j|^2dk\bigr)\,n$. Integrating, $\int_Qe^2\le M|Q|^{-1}⨍_B\sum_jf_j\varepsilon_j^2\,dk\le C$. $\square$

Lean: `ContinuumTarget.exact_target_physical_energy`, `ContinuumTarget.exact_target_ground_energy`.

**Step 2 (positive part of $v$).** $\|v_+\|_2\le C$.

*Proof.* Lemma 5.4 gives $vn=\frac14\Delta n-\tau+e\le\frac14|\Delta n|+|e|$, since $\tau\ge0$. Divide by $n\ge m$ and use Step 1. $\square$

Lean: `ContinuumTarget.positive_norm_of_product`.

**Step 3 (ground state floor).** The ground state $g$ of $h_v(0)$ can be taken $\ge0$ with $\int_Qg^2=1$, and then $g\ge c>0$.

*Proof.* If $\varphi$ is a ground state, so is $|\varphi|$, by the diamagnetic inequality and the variational characterisation of $\varepsilon_0$. The equation $-\frac12\Delta g+vg=\varepsilon_0g$ gives
$$
-\tfrac12\Delta g+(v-\varepsilon_0)_+\,g\ \ge0 ,
$$
and $\|(v-\varepsilon_0)_+\|_2\le C$ by Steps 1 and 2. We use Trudinger's weak Harnack inequality for nonnegative supersolutions with a zeroth-order coefficient in $L^p$, $p>\frac32$ (here $p=2$): on concentric balls of a fixed radius $\varrho$, $\inf_{B_\varrho}g\ge c\|g\|_{L^{q}(B_{2\varrho})}$ for every $q<3$ (here $q=2$). Cover the torus by finitely many balls $B_\varrho$ whose doubles project injectively onto the torus. Since $\int_Qg^2=1$, one double has $\|g\|_{L^2(B_{2\varrho})}\ge c$, so $g\ge c$ on the ball. If $g\ge c$ on one ball, then $\|g\|_{L^2}\ge c$ on the double of every overlapping ball. Following a chain of overlapping balls gives $\inf_Qg\ge c$. $\square$

Lean: `ContinuumTarget.exact_ground_floor_of_positive_norm`, `GridMinimizer.uniform_torus_ground_floor` (a Moser iteration on the torus with positive and inverse powers).

**The ground-state transform.** Let $a=g^2$ and $\omega=a\,dx$, a probability measure on $Q$. For fixed $v$, $g$ and $1/g$ are in $H^2$, by the floor of Step 3 and the chain rule, so multiplication by $g$ and by $1/g$ maps $H^1$ onto itself. For $z\in H^1$, $\langle gz,(h_v(k)-\varepsilon_0)gz\rangle=\frac12\int|D_kz|^2\,d\omega$, because the potential cancels against the equation of $g$; prove this for smooth $z$ and extend by density. So $h_v(k)-\varepsilon_0$ is unitarily equivalent, through $z\mapsto gz$, to the operator $A_k\ge0$ on $L^2(\omega)$ with form $\frac12\int|D_kz|^2d\omega$. At $k=0$, $A_01=0$. An eigenfunction $\varphi$ of $h_v(k)$ with eigenvalue $\varepsilon$ gives the *quotient* $\chi=\varphi/g$, which satisfies
$$
-\tfrac12\,a^{-1}D_k\cdot(a\,D_k\chi)=\lambda\chi,\qquad\lambda=\varepsilon-\varepsilon_0\ge0 . \tag{11.1}
$$

Lean: `WeakQuotientEquation`, `NearbyFullGroundForm` (modules).

**Step 4 (the weight is integrable).** For every measurable $U\subset Q$, $\omega(U)^{5/2}\le C\operatorname{vol}(U)$. Consequently $\|a\|_{L^{8/5}}\le C$, and for every real $z\in H^1(Q)$
$$
\Bigl(\int|z|^{9/4}d\omega\Bigr)^{8/9}\le C\int(|\nabla z|^2+z^2)\,d\omega . \tag{11.2}
$$

*Proof.* Fix $k$ and let $\Pi_k$ be the spectral projection of $h_v(k)$ onto $[\varepsilon_0,\varepsilon_0+1]$. Since $\langle g,(h_v(k)-\varepsilon_0)g\rangle=\frac12|k|^2$, $\|(1-\Pi_k)g\|^2\le\frac12|k|^2$. Let $C_0$ be the upper bound $\varepsilon_0\le C_0$ of Step 1. The occupations in that window are at least $f_*=f_{\beta,0}(C_0+1)>0$, so by Cauchy–Schwarz $d_k\ge f_*|\Pi_kg|^2$ pointwise. Integrating over $U$,
$$
\int_Ud_k\ \ge\ f_*\bigl(\omega(U)^{1/2}-|k|\bigr)_+^2\ \ge\ \tfrac{f_*}4\omega(U)\quad\text{for }|k|\le\tfrac12\omega(U)^{1/2}.
$$
Averaging over $k\in B$, the left side is at most $C M\operatorname{vol}(U)$. Since $B$ contains a ball about $0$ and $\omega(U)\le1$, the right side is at least $c\,\omega(U)\cdot\omega(U)^{3/2}$. So $a$ is in weak $L^{5/3}$ with bounded norm, hence in $L^{8/5}$. For (11.2), Hölder's inequality gives $\int|z|^{9/4}a\le\|z\|_6^{9/4}\|a\|_{8/5}$, and $\|z\|_6^2\le C\|z\|_{H^1}^2\le Cc^{-2}\int(|\nabla z|^2+z^2)d\omega$ by Sobolev and Step 3. $\square$

Lean: `GridMinimizer.canonical_ground_set_mass`, `GridMinimizer.strict_ground_nearby_Lp`, `Nearby.weighted_sobolev`.

**Step 5 (the ground state is bounded).** $g\le C$.

*Proof.* We show that $e^{-(\beta/2)A_k}1$ is uniformly close to $1$ for small $|k|$, and then compare with the density.

*(a) The resolvents contract the supremum norm.* Let $s>0$, $w=(1+sA_k)^{-1}u_0$ and $|u_0|\le L$. Test the equation of $w$ with $\eta=(1-L/|w|)_+w$. Pointwise, $\operatorname{Re}(D_kw\cdot\overline{D_k\eta})\ge0$ and $\operatorname{Re}(w\bar\eta)-\operatorname{Re}(u_0\bar\eta)\ge(|w|-L)(|w|-L)_+$. Hence $\int(|w|-L)_+^2d\omega\le0$, and $|w|\le L$.

*(b) The unit resolvent of $1$ is close to $1$.* Let $u=(1+A_k)^{-1}1$ and $w=u-1$. Since $D_k1=ik$, $w$ satisfies $\int w\bar\eta\,d\omega+\frac12\int D_kw\cdot\overline{D_k\eta}\,d\omega=-\frac12\int ik\cdot\overline{D_k\eta}\,d\omega$. For a level $L\ge0$ test with $\eta=(1-L/|w|)_+w$, with $\eta=0$ where $w=0$. Decomposing $D_kw$ into radial and tangential parts gives $\operatorname{Re}(D_kw\cdot\overline{D_k\eta})\ge|D_k\eta|^2\ge|\nabla|\eta||^2$ pointwise. Absorb the right side by Young's inequality. With $\zeta=|\eta|=(|w|-L)_+$ and $E_L=\{|w|>L\}$ this gives $\int(|\nabla\zeta|^2+\zeta^2)d\omega\le C|k|^2\omega(E_L)$. By (11.2), for $L'>L$,
$$
(L'-L)^2\,\omega(E_{L'})^{8/9}\le C|k|^2\,\omega(E_L) .
$$
Equivalently $\omega(E_{L'})\le\bigl(C|k|^2/(L'-L)^2\bigr)^{9/8}\omega(E_L)^{9/8}$. Because the exponent $9/8$ exceeds one, the elementary De Giorgi iteration lemma over the levels $L_i=\delta(1-2^{-i})$ shows $\omega(E_\delta)=0$ once $|k|\le c\delta$. So $|u-1|\le\delta$.

*(c) The heat flow of $1$ is close to $1$.* For an integer $I\ge1$ let $\mathcal R=(1+sA_k)^{-1}$ with $s=t/I$. Since $\mathcal Ru-u=-s\mathcal R(1-u)$ and $\mathcal R$ contracts the supremum norm, $|\mathcal R^Iu-u|\le Is\delta=t\delta$; also $|\mathcal R^I(1-u)|\le\delta$. Hence $|\mathcal R^I1-1|\le(t+2)\delta$, and letting $I\to\infty$ (Euler's formula for the semigroup), $|e^{-tA_k}1-1|\le(t+2)\delta$. Take $t=\beta/2$ and $\delta$ with $(\beta/2+2)\delta\le\frac12$.

*(d) Comparison with the density.* For $\varepsilon\ge\varepsilon_0$, $f_{\beta,0}(\varepsilon)\ge c\,e^{-\beta(\varepsilon-\varepsilon_0)}$, because $\varepsilon_0\le C_0$ (Step 1). Expanding $e^{-(\beta/2)(h_v(k)-\varepsilon_0)}g=g\,e^{-(\beta/2)A_k}1$ in eigenfunctions and using Cauchy–Schwarz with $\|g\|=1$,
$$
g(x)^2\,|e^{-(\beta/2)A_k}1(x)|^2\le\sum_je^{-\beta(\varepsilon_j-\varepsilon_0)}|\varphi_j(x)|^2\le C\,d_k(x).
$$
For $|k|\le c\delta$ the left side is at least $\frac14g(x)^2$. Averaging over these $k$ gives $g^2\le CM$. $\square$

Lean: `Nearby.ground_sq_le_of_nearby_heat`, `Nearby.ground_sq_le_four_heat`, `GridMinimizer.nearby_upper_of_sampled_steps`, `Nearby.magnetic_resolvent_bound`, `GridMinimizer.nearby_heat_close_of_resolvent_close` and the module `NearbyResolventLevels`.

**Step 6 (regularity of the quotients and the bound on $v$).** By Steps 3 and 5, (11.1) is a uniformly elliptic equation in divergence form: $c^2\le a\le C$. In the local gauge $\tilde\chi(x)=e^{ik\cdot x}\chi(x)$ on $\mathbb R^3$ it reads $-\operatorname{div}(a\nabla\tilde\chi)=2\lambda a\tilde\chi$, and its real and imaginary parts satisfy the same real equation. On a ball of radius $\rho_\lambda=c(1+\lambda)^{-1/2}$, rescaled to unit size, the zeroth-order term becomes $2\lambda\rho_\lambda^2a\tilde\chi$, whose coefficient $\lambda\rho_\lambda^2\le c^2$ is bounded independently of $\lambda$; in item 2 it is treated as a source, controlled by the bound of item 1. Since $\int_Q|\chi|^2\le c^{-2}$:

1. *Hölder bound.* By the De Giorgi–Nash–Moser theorem, which needs only bounded measurable coefficients, $|\chi|\le C(1+\lambda)^p$ and $\chi$ is Hölder continuous with exponent $\alpha>0$ and constant $C(1+\lambda)^p$, for fixed $\alpha,p$. So $\mathcal Q=⨍_B\sum_jf_j|\chi_j|^2dk$ is $\alpha$-Hölder with a bounded constant (Step 1 bounds the moments), and $\mathcal Q=|Q|n/a\ge c$. Since $n\in W^{2,2}\subset C^{1/2}$, the coefficient $a=|Q|n/\mathcal Q$ is Hölder continuous with a bounded constant.
2. *Gradient bound.* Weak solutions of divergence-form equations with Hölder continuous coefficients are $C^{1,\alpha'}$ in the interior, with an estimate of the gradient by the $L^2$ norm (Campanato's regularity theorem). On the rescaled balls, after undoing the scaling, this gives $|D_k\chi|\le C(1+\lambda)^{p+1/2}$.
3. *Conclusion.* $\nabla\mathcal Q=2⨍_B\sum_jf_j\operatorname{Re}(\bar\chi_jD_k\chi_j)\,dk$ is bounded. From $|Q|n=g^2\mathcal Q$, $\nabla g=(|Q|\nabla n-g^2\nabla\mathcal Q)/(2g\mathcal Q)$, so $|\nabla g|\le C(1+|\nabla n|)$, which is in $L^6$ because $n\in W^{2,2}$. Then $D_k\varphi=\chi\nabla g+gD_k\chi$ gives $\tau\le C(1+|\nabla n|)^2\in L^3$, and $|\varphi|=g|\chi|$ gives $|e|\le C$. By Corollary 5.5, $v=\Delta n/(4n)+(e-\tau)/n$, so $\|v\|_2\le K/(4m)+C$. $\square$

Lean: `Interior.selected_uniform_orbital_bound`, `QuotientThermal.coefficient_of_quotient_density`, `Interior.canonicalCampanatoGradient`, `Quotient.ground_gradient_L6`, `Interior.uniform_residual_of_campanato_of_continuous`, `Interior.potential_two_of_residual`. The Lean proof proves the De Giorgi and Campanato estimates on balls itself, and it proves Steps 1–6 for the averages over finite grids of $k$ that converge to the zone average; `ContinuumTarget.uniform_represented_bound` passes the bound to the zone integral.

### 11.3 Proof of Theorem 11.1

Let $M=\max_Qn$. The densities $n_s$, $0\le s\le1$, all lie in one class of Proposition 11.5: $\min(m,n_0)\le n_s\le\max(M,n_0)$ and $\|\Delta n_s\|_2\le\|\Delta n\|_2$. Let $P$ be the bound of Proposition 11.5 for this class and $b_0=P+1$.

Define the joined homotopy $\mathcal G(\sigma,v)$ for $0\le\sigma\le2$ by $\mathcal G(\sigma,v)=\sigma\,\mathcal C_0(v)$ for $\sigma\le1$ and $\mathcal G(\sigma,v)=\mathcal C_{\sigma-1}(v)$ for $\sigma\ge1$. Every fixed point with $\|v\|_2\le b_0+1$ has $\|v\|_2\le P$: for $\sigma<1$ it is $0$ by Lemma 11.4(2), and for $\sigma\ge1$ it represents $n_{\sigma-1}$ by Lemma 11.4(1), so Proposition 11.5 applies.

Let $\theta(v)$ be $2$ for $\|v\|_2\le b_0$, $0$ for $\|v\|_2\ge b_0+1$, and linear in $\|v\|_2$ in between, and put $\mathcal K(v)=\mathcal G(\theta(v),v)$. $\mathcal K$ is continuous, vanishes for $\|v\|_2\ge b_0+1$, and maps $L^2$ into a relatively compact set. By Schauder's fixed-point theorem, in the form for continuous maps of a Banach space with relatively compact range, $\mathcal K$ has a fixed point $v$. Then $v$ is a fixed point of $\mathcal G(\theta(v),\cdot)$ with $\|v\|_2\le b_0+1$, so $\|v\|_2\le P<b_0$, so $\theta(v)=2$, and $v=\mathcal C_1(v)$. By Lemma 11.4(1), $v$ represents $n_1=n$. $\square$

Lean: `ContinuumTarget.inverse_of_exact_target_bound`, `ContinuumTarget.hilbert_homotopy_endpoint`, `ContinuumTarget.fixedPoint_of_finite_sections`. Lean proves the fixed-point step from Brouwer's theorem, applied to the orthogonal projections onto the spans of finite nets of the compact range.

## 12. Proof of Theorem 1

Fix $\Lambda$, the motif and $\beta>0$.

*Part 1.* Density limits exist by Proposition 10.5(1).

*Part 2.* Let $\nu$ be a density limit. By Proposition 10.5(2), $\nu=n\,dx$ with $n$ continuous, $n\ge m>0$, $\int_Qn=q$ and $\Delta n\in L^2(Q)$. Since $n$ is continuous, $n\in L^2(Q)$, so $n\in W^{2,2}(Q)$ in the sense of Section 3.

*Part 3.* Theorem 11.1 applies to $n$ and gives a real $v\in L^2(Q)$ that represents $n$ at $(\beta,0)$.

*Part 4.* $v\in L^2$, so $v$ is in the Kato class by Lemma 5.2, and its fibre forms have form domain $H^1(Q)$ by Lemma 5.1(2). Corollary 5.5 gives $v-\Delta n/(4n)\in L^3(Q)$. With $R=\Delta n+4Vn\in L^3$ from Proposition 10.5(2) and $n\ge m$,
$$
v+V=\Bigl(v-\frac{\Delta n}{4n}\Bigr)+\frac{R}{4n}\in L^3(Q).
$$
Finally $v=(v+V)-V$ is the sum of a function in $L^3$ and the function $-V$, which is in weak $L^3$ by Lemma 5.7. So $v$ is in weak $L^3(Q)$.

*Part 5.* Suppose $w\in L^3(Q)$ represents $n$ at $(\beta,\mu)$ for some $\mu$. By Corollary 5.6, $\Delta n\in L^3(Q)$. Then $Vn=\frac14(R-\Delta n)\in L^3(Q)$, and since $n\ge m$, $V\in L^3(Q)$. This contradicts Lemma 5.7. $\square$

The positive and the negative statement use the same equation $\Delta n+4Vn\in L^3$. The positive statement adds it to the cubic residual of $v$; the negative one shows that an $L^3$ potential would force $\Delta n\in L^3$, which the nuclear singularity forbids because the density does not vanish at the nuclei.

Lean: `PhysicalBoundary.warm_endpoint_of_signed_limit` (Parts 2–5 for one density limit), `PhysicalBoundary.WardLimit.excludesStrong_by_orbital_equation` (Part 5), `PhysicalBoundary.positive_temperature_representation` (Theorem 1).

## 13. Standard results used

The proof uses the following results of analysis without proof. Each is in the standard references, for example Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*; Reed–Simon, *Methods of Modern Mathematical Physics*; Lieb–Loss, *Analysis*; Giaquinta–Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems, Harmonic Maps and Minimal Graphs*. The Lean proof takes each from Mathlib or proves the special case it needs.

- *Function spaces.* Sobolev embeddings on the three-dimensional torus, $H^1\subset L^6$, $W^{1,3/2}\subset L^3$, $H^2\subset C^{1/2}$, for scalar and for Hilbert-space-valued functions; the Sobolev–Poincaré inequality $\|u-⨍u\|_{L^3}\le C\|\nabla u\|_{L^{3/2}}$; the Gagliardo–Nirenberg inequality $\|u\|_\infty\le C\|u\|_2^{1/4}\|u\|_{H^2}^{3/4}$ in $\mathbb R^3$; Rellich–Kondrachov compactness of $H^1\subset L^p$ ($p<6$) and $H^2\subset C^0$; Plancherel's theorem; Kato's inequality $|\nabla\|u\||\le\|\nabla u\|$.
- *Inequalities.* Hölder's, Young's, Jensen's and Bessel's inequalities; Hardy's inequality $\int|f|^2|y|^{-2}dy\le4\int|\nabla f|^2$ in $\mathbb R^3$; Klein's inequality for relative entropy.
- *Operators.* The Kato–Rellich and KLMN theorems; norm-resolvent convergence from convergence of forms that is uniform relative to the $H^1$ norm; min–max; Weyl's law for the Laplacian on the torus; the diamagnetic inequality $|D_k\varphi|\ge|\nabla|\varphi||$; Euler's formula $e^{-tA}=\lim_I(1+tA/I)^{-I}$ strongly, for $A\ge0$ self-adjoint; the Riesz representation theorem; norm convergence of Riesz projections under norm-resolvent convergence; the canonical anticommutation relations.
- *Statistical mechanics.* The Gibbs variational principle and the nonnegativity of relative entropy; for fermions, the bound of the canonical partition function on a sector by the grand-canonical one, $\operatorname{Tr}e^{-sT}\le\prod_{p,\text{spin}}(1+e^{-s|p|^2/2})$.
- *Potential theory.* Newton's theorem for radial charge distributions; uniqueness for Poisson's equation on the torus up to constants.
- *Measure theory.* Weak-$*$ compactness of bounded sets of measures on a compact space; weak sequential compactness of bounded sets in $L^p$, $1<p<\infty$; Fubini–Tonelli, monotone and dominated convergence; the Arsenin–Kunugui measurable selection theorem for Borel sets with compact sections.
- *Elliptic regularity.* Trudinger's weak Harnack inequality for nonnegative supersolutions with a zeroth-order coefficient in $L^p$, $p>3/2$ (N. S. Trudinger, Comm. Pure Appl. Math. 20 (1967) 721–747); the De Giorgi–Nash–Moser theorem for divergence-form equations with bounded measurable coefficients (Gilbarg–Trudinger, Theorems 8.17, 8.22 and 8.24); the elementary De Giorgi iteration lemma (if $\varphi(L')\le A(L'-L)^{-\alpha}\varphi(L)^{\theta}$ for $L'>L$ with $\theta>1$, then $\varphi$ vanishes beyond an explicit level); Campanato's interior $C^{1,\alpha}$ regularity of weak solutions of divergence-form equations with Hölder continuous coefficients (Giaquinta–Martinazzi, Chapter 5).
- *Fixed points.* Schauder's fixed-point theorem for continuous maps of a Banach space with relatively compact range.

