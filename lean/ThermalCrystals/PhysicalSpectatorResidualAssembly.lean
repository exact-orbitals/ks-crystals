import ThermalCrystals.PhysicalSpectatorTransferResidual
import ThermalCrystals.PhysicalSpectatorChartKinetic

/-! # The pathwise residual estimate from the two commutator bounds

`CollarDampedResidualEstimate` asks, for the actual transfer kets
`v_j = B_φ ψ_j` of the collar-damped probe, for H² membership, a residual
`r_j` with `E_j v_j + r_j = K v_j + V v_j`, and a Gibbs-weighted bound on
`r_j − B_{h_K φ} ψ_j`. This file proves it from two narrower inputs, one per
term of the many-body commutator `[H, B_φ]` that is not already proved:

* `CollarSpectatorCommutatorBound`: the Gibbs-weighted square of the
  spectator kinetic commutator `[K, J] a(u) ψ_j` of the quartic damping
  (the physical `correction` vector of `periodicDamping`) is bounded
  uniformly in the supercell;
* `CollarCoulombCommutatorBound`: the Coulomb commutator
  `V B_φ ψ_j − B_φ (V ψ_j)` is square integrable and differs from
  `B_{v_K φ} ψ_j` by at most `C ‖φ‖` in the Gibbs-weighted square sum, for a
  fixed finite set of bare nuclear Coulomb poles `v_K`.

The remaining two terms are proved here: the kinetic leading term is exactly
`B_{−Δφ/2} ψ_j` (`chartMode_kinetic_graph`), and the removed-donor term
`a†(φ) J a(Ku) ψ_j` costs at most `‖φ‖ Kd`. The commutator identity itself is
`dampedTransfer_residual`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ContDiff Laplacian
namespace ThermalCrystals.PhysicalSpectator
open GateKinetic PhysicalBoundary
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

/-- Squared norm of the spectator kinetic commutator `[K, J] a(u) ψ` of the
damping, written as the physical correction vector of the damping multiplier
(zero on the vacuum). -/
def dampingCommutatorSq (S : Lattice) (u : Mode S) (hu : ‖u‖ = 1) (ε : ℝ) (g : WardPilot.Profile S) :
    {N : ℕ} → FermionSpace S N → ℝ
  | 0, _ => 0
  | n+1, ψ => ‖correction S (periodicDampingDerivatives (n := n) ε g) (annihilate S n u hu ψ).val‖^2

/-- The commutator identity of `dampedTransfer_residual`, in every particle
sector, with the removed-donor and spectator terms bounded. -/
theorem column_residual (S : Lattice) {N : ℕ} (f u : Mode S) (hu : ‖u‖ = 1)
    (hf : sectorMemH2 S (oneElectron S f)) (hku : sectorMemH2 S (oneElectron S u))
    (g : WardPilot.Profile S) {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (profile : ∀ x, g.val x = h (pos x))
    (ψ : FermionSpace S N) (hψ : sectorMemH2 S ψ.val) (hψ1 : ‖ψ‖ ≤ 1) (E : ℂ) (Vψ : FermionSpace S N)
    (eigen : sectorKinOp S ψ.val hψ = E • ψ.val - Vψ.val) :
    let J := fun n => sectorDamping S n hε hh hp
    ∃ hv : sectorMemH2 S (allProbeColumn S u hu J ψ f).val, ∃ D W : SpaceSpinL2 S N,
      ‖D‖ ≤ ‖f‖ * ‖probeKinOp S u hku‖ ∧ ‖W‖^2 ≤ ‖f‖^2 * dampingCommutatorSq S u hu ε g ψ ∧
      sectorKinOp S (allProbeColumn S u hu J ψ f).val hv =
        (allProbeColumn S u hu J ψ (probeKinOp S f hf)).val + E • (allProbeColumn S u hu J ψ f).val
          - (allProbeColumn S u hu J Vψ f).val - D + W := by
  intro J
  cases N with
  | zero =>
    obtain ⟨hz, ez⟩ := graph_of_coeff S (0 : SpaceSpinL2 S 0) 0 (by intro s k; simp [sectorCoeff])
    refine ⟨hz, 0, 0, by simp; positivity, by simp [dampingCommutatorSq], ?_⟩
    change sectorKinOp S 0 hz = 0 + E • 0 - 0 - 0 + 0
    rw [ez]
    simp
  | succ n =>
    obtain ⟨w, hw, hv, ev⟩ := dampedTransfer_residual S f u hu hf hku g hε hh hp profile ψ hψ E Vψ eigen
    refine ⟨hv, (createMode f (J n ((createMode (probeKinOp S u hku)).adjoint ψ))).val,
      (createMode f w).val, ?_, ?_, ev⟩
    · change ‖createMode f (J n ((createMode (probeKinOp S u hku)).adjoint ψ))‖ ≤ _
      calc _ ≤ ‖f‖ * ‖J n ((createMode (probeKinOp S u hku)).adjoint ψ)‖ :=
            ((createMode f).le_opNorm _).trans (mul_le_mul_of_nonneg_right (createMode_norm_le f) (norm_nonneg _))
        _ ≤ ‖f‖ * ‖(createMode (probeKinOp S u hku)).adjoint ψ‖ := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
            exact ((J n).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
              (sectorDamping_norm_le S n hε hh hp) (norm_nonneg _)).trans_eq (one_mul _))
        _ ≤ ‖f‖ * ‖probeKinOp S u hku‖ := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
            refine (((createMode (n := n) (probeKinOp S u hku)).adjoint.le_opNorm ψ)).trans ?_
            rw [ContinuousLinearMap.adjoint.norm_map]
            calc _ ≤ ‖probeKinOp S u hku‖ * 1 :=
                  mul_le_mul (createMode_norm_le _) hψ1 (norm_nonneg _) (norm_nonneg _)
              _ = _ := mul_one _
    · change ‖createMode f w‖^2 ≤ ‖f‖^2 * ‖correction S (periodicDampingDerivatives ε g)
        (annihilate S n u hu ψ).val‖^2
      rw [← hw, ← mul_pow]
      have : ‖w.val‖ = ‖w‖ := rfl
      rw [this]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (((createMode f).le_opNorm w).trans (mul_le_mul_of_nonneg_right (createMode_norm_le f) (norm_nonneg _))) 2

end ThermalCrystals.PhysicalSpectator

namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator GateKinetic AdjointCoulomb

/-- The smooth periodic profile of the outer collar bump, whose quartic
exponential is the spectator damping of the floor probe. -/
def residualCollarProfile (S : Lattice) {R : ℝ} (hR : 0 < R) : WardPilot.Profile S :=
  compactPhysicalProfile S (collarBump (mul_pos two_pos hR)).contDiff
    (collarBump (mul_pos two_pos hR)).hasCompactSupport

/-- **The spectator kinetic commutator of the quartic damping.**
For the collar damping `J = exp(−ε Σ_i c(x_i)^4)` and every donor of the floor
class, the Gibbs-weighted square of `[K, J] a(u) ψ_j` (the physical correction
vector of the damping multiplier at `a(u) ψ_j`) is bounded uniformly in the
supercell. The bounds `|∇c^4|² ≤ C c^4`,
`|Δc^4|² ≤ C c^4` and `s e^{−2εs} ≤ C_ε` reduce it to the local kinetic energy
and count of the Gibbs state. -/
def CollarSpectatorCommutatorBound (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ), 0 < ε → ∀ (Kd : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl)
      (s : Fin 2) (u : Lp ℂ 2 (spaceSpinMeasure (Λ.supercell l hl))) (hu : ‖u‖ = 1), modeSpin s u →
      (∀ᵐ t ∂spaceSpinMeasure (Λ.supercell l hl),
        t.1 ∉ greenProjection (Λ.supercell l hl) '' closedBall 0 R → u t = 0) →
      (∃ g : sectorMemH2 (Λ.supercell l hl) (oneElectron (Λ.supercell l hl) u),
        ‖probeKinOp (Λ.supercell l hl) u g‖ ≤ Kd) →
      Summable (fun j => canonicalGibbs B.levels j *
        dampingCommutatorSq (Λ.supercell l hl) u hu ε (residualCollarProfile (Λ.supercell l hl) hR) (B.fermionKet j)) ∧
      (∑' j, canonicalGibbs B.levels j *
        dampingCommutatorSq (Λ.supercell l hl) u hu ε (residualCollarProfile (Λ.supercell l hl) hR) (B.fermionKet j))
        ≤ C^2

/-- **The Coulomb commutator estimate.** There is a
fixed finite set of bare nuclear Coulomb poles `v_K = finiteCoulomb a Rn` such
that, uniformly in the supercell, the Coulomb commutator
`V B_φ ψ_j − B_φ (V ψ_j)` of the actual transfer at the actual Gibbs
eigenkets is square integrable, and its Gibbs-weighted square distance from
`B_{v_K φ} ψ_j` is at most `(C ‖φ‖)²` for every smooth test `φ` in the
ball of radius `3R`. Here `V` is the actual configuration Coulomb energy
`coulomb M l hl B.green` and `V ψ_j` is `B.wardCoulombKet j`. This is the
near-Coulomb Hardy, remote smeared-field oscillation and count part. -/
def CollarCoulombCommutatorBound (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) (Kd : ℝ),
    ∃ (m : ℕ) (a : Fin m → ℝ) (Rn : Fin m → Phys) (C : ℝ), 0 ≤ C ∧
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl)
      (pos : Cell → Phys) (hp : Measurable pos),
      (∀ θ, collarBump (mul_pos two_pos hR) (pos θ) =
        collarField (Λ.supercell l hl) (mul_pos two_pos hR) θ) →
      ∀ (s : Fin 2) (u : Lp ℂ 2 (spaceSpinMeasure (Λ.supercell l hl))) (hu : ‖u‖ = 1), modeSpin s u →
      (∀ᵐ t ∂spaceSpinMeasure (Λ.supercell l hl),
        t.1 ∉ greenProjection (Λ.supercell l hl) '' closedBall 0 R → u t = 0) →
      (∃ g : sectorMemH2 (Λ.supercell l hl) (oneElectron (Λ.supercell l hl) u),
        ‖probeKinOp (Λ.supercell l hl) u g‖ ≤ Kd) →
      ∀ φ : Phys → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (3*R) →
        let hb := (collarBump (mul_pos two_pos hR)).continuous.measurable
        let f := chartMode (Λ.supercell l hl) (4*R) s φ
        ∃ P : ℕ → SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3),
          (∀ j, P j =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)] fun x =>
            (coulomb M l hl B.green x : ℂ) * B.dampedTransferKet u hu hε.le hb hp f j x -
              (allProbeColumn (Λ.supercell l hl) u hu
                (fun n => sectorDamping (Λ.supercell l hl) n hε.le hb hp)
                (⟨B.wardCoulombKet j, B.wardCoulombKet_fermionic j⟩ :
                  FermionSpace (Λ.supercell l hl) (M.q*l^3)) f).val x) ∧
          Summable (fun j => canonicalGibbs B.levels j * ‖P j - B.dampedTransferKet u hu hε.le hb hp
            (chartMode (Λ.supercell l hl) (4*R) s (fun x => (finiteCoulomb a Rn x : ℂ) * φ x)) j‖^2) ∧
          (∑' j, canonicalGibbs B.levels j * ‖P j - B.dampedTransferKet u hu hε.le hb hp
            (chartMode (Λ.supercell l hl) (4*R) s (fun x => (finiteCoulomb a Rn x : ℂ) * φ x)) j‖^2) ≤
            (C * ‖f‖)^2

private theorem sq_sum_five {a b c d e : ℝ} :
    (a+b+c+d+e)^2 ≤ 5*(a^2+b^2+c^2+d^2+e^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d), sq_nonneg (a-e), sq_nonneg (b-c),
    sq_nonneg (b-d), sq_nonneg (b-e), sq_nonneg (c-d), sq_nonneg (c-e), sq_nonneg (d-e)]

private theorem sq_sum_three {a b c : ℝ} : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

/-- **The pathwise residual estimate from the spectator and Coulomb
commutator bounds.** -/
theorem collarDampedResidualEstimate_of_commutators {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (spec : CollarSpectatorCommutatorBound Λ M β) (coul : CollarCoulombCommutatorBound Λ M β) :
    CollarDampedResidualEstimate Λ M β := by
  intro R hR ε hε0 Kd
  have hε : 0 ≤ ε := hε0.le
  obtain ⟨m, a, Rn, C3, hC3, h3⟩ := coul R hR ε hε0 Kd
  obtain ⟨C2, hC2, h2⟩ := spec R hR ε hε0 Kd
  refine ⟨m, a, Rn, 2 * (|Kd| + C2 + C3), by positivity, ?_⟩
  filter_upwards [h3, h2, eventually_chart_fits Λ (R := R)] with l h3l h2l fitl
  intro hl B pos hp hpos s u hu hus hsupp hkin φ hφ hc hsφ
  let S := Λ.supercell l hl
  have fit := fitl hl
  have hA : (0:ℝ) ≤ 4*R := by positivity
  let hb := (collarBump (mul_pos two_pos hR)).continuous.measurable
  let f := chartMode S (4*R) s φ
  let Jf := fun n => sectorDamping S n hε hb hp
  let p := canonicalGibbs B.levels
  have p0 (j : ℕ) : 0 ≤ p j := (canonicalGibbs_pos _ _).le
  have psum : Summable p := canonicalGibbs_summable _
  have pone : ∑' j, p j = 1 := canonicalGibbs_sum_one _
  obtain ⟨P, hPe, hPs, hPb⟩ := h3l hl B pos hp hpos s u hu hus hsupp hkin φ hφ hc hsφ
  obtain ⟨hWs, hWb⟩ := h2l hl B s u hu hus hsupp hkin
  obtain ⟨hku, hKd⟩ := hkin
  have hsupp' : tsupport φ ⊆ closedBall 0 (4*R) :=
    hsφ.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  obtain ⟨hf, hKf⟩ := chartMode_kinetic_graph S hA fit s hφ hc hsupp'
  have profile : ∀ x, (residualCollarProfile S hR).val x = collarBump (mul_pos two_pos hR) (pos x) :=
    fun x => (hpos x).symm
  -- the eigen data of each Gibbs ket
  have col (j : ℕ) := column_residual S f u hu hf hku (residualCollarProfile S hR) hε hb hp profile
    (B.fermionKet j) (B.graph j) (le_of_eq (B.ortho.norm_eq_one j)) (B.levels.energy j : ℂ)
    ⟨B.wardCoulombKet j, B.wardCoulombKet_fermionic j⟩
    (by change _ = _ • B.ψ j - ((B.levels.energy j : ℂ) • B.ψ j - _); rw [sub_sub_cancel]; rfl)
  choose hv D W hD hW eqn using col
  -- the local operator splits into its kinetic and potential parts
  obtain ⟨hΔ, hΔc, _⟩ := laplacian_complex_test hφ hc
  have hL : MemLp (fun x => -(1/2 : ℂ) * Δ φ x) 2 (volume.restrict (closedBall (0:Phys) (4*R))) :=
    test_memLp (continuous_const.mul hΔ) hΔc.mul_left _
  have hV : MemLp (fun x => (finiteCoulomb a Rn x : ℂ) * φ x) 2
      (volume.restrict (closedBall (0:Phys) (4*R))) := by
    have := (coulombTest_memLp a Rn (A := 4*R) hφ hc).sub hL
    convert this using 1
    funext x
    simp [coulombTest]
  have split : chartMode S (4*R) s (coulombTest a Rn φ) =
      probeKinOp S f hf + chartMode S (4*R) s (fun x => (finiteCoulomb a Rn x : ℂ) * φ x) := by
    rw [hKf, ← chartMode_add S hA fit s hL hV]
    rfl
  let fv := chartMode S (4*R) s (fun x => (finiteCoulomb a Rn x : ℂ) * φ x)
  let v (j : ℕ) := B.dampedTransferKet u hu hε hb hp f j
  let Bk (j : ℕ) := B.dampedTransferKet u hu hε hb hp (probeKinOp S f hf) j
  let Bv (j : ℕ) := B.dampedTransferKet u hu hε hb hp fv j
  let Bh (j : ℕ) := B.dampedTransferKet u hu hε hb hp (chartMode S (4*R) s (coulombTest a Rn φ)) j
  have hBh (j : ℕ) : Bh j = Bk j + Bv j := by
    change (allProbeColumn S u hu Jf (B.fermionKet j) (chartMode S (4*R) s (coulombTest a Rn φ))).val = _
    rw [split, map_add]
    rfl
  let r (j : ℕ) : SpaceSpinL2 S (M.q*l^3) := Bk j - D j + W j + P j
  have diff (j : ℕ) : r j - Bh j = (W j - D j) + (P j - Bv j) := by
    rw [hBh]; simp only [r]; abel
  have hDb (j : ℕ) : ‖D j‖ ≤ ‖f‖ * |Kd| :=
    (hD j).trans (mul_le_mul_of_nonneg_left (hKd.trans (le_abs_self _)) (norm_nonneg _))
  have hWj (j : ℕ) : ‖W j‖^2 ≤ ‖f‖^2 * dampingCommutatorSq S u hu ε (residualCollarProfile S hR) (B.fermionKet j) :=
    hW j
  -- pointwise bound on the defect
  have point (j : ℕ) : p j * ‖r j - Bh j‖^2 ≤
      3 * (‖f‖ * |Kd|)^2 * p j +
        3 * ‖f‖^2 * (p j * dampingCommutatorSq S u hu ε (residualCollarProfile S hR) (B.fermionKet j)) +
        3 * (p j * ‖P j - Bv j‖^2) := by
    rw [diff]
    have t : ‖(W j - D j) + (P j - Bv j)‖ ≤ ‖D j‖ + ‖W j‖ + ‖P j - Bv j‖ := by
      calc _ ≤ ‖W j - D j‖ + ‖P j - Bv j‖ := norm_add_le _ _
        _ ≤ ‖W j‖ + ‖D j‖ + ‖P j - Bv j‖ := by gcongr; exact norm_sub_le _ _
        _ = _ := by ring
    have sq := (pow_le_pow_left₀ (norm_nonneg _) t 2).trans sq_sum_three
    have hD2 : ‖D j‖^2 ≤ (‖f‖ * |Kd|)^2 := pow_le_pow_left₀ (norm_nonneg _) (hDb j) 2
    calc p j * ‖(W j - D j) + (P j - Bv j)‖^2 ≤ p j * (3*(‖D j‖^2 + ‖W j‖^2 + ‖P j - Bv j‖^2)) :=
          mul_le_mul_of_nonneg_left sq (p0 j)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hD2 (p0 j), mul_le_mul_of_nonneg_left (hWj j) (p0 j)]
  have rhsS : Summable (fun j => 3 * (‖f‖ * |Kd|)^2 * p j +
      3 * ‖f‖^2 * (p j * dampingCommutatorSq S u hu ε (residualCollarProfile S hR) (B.fermionKet j)) +
      3 * (p j * ‖P j - Bv j‖^2)) :=
    ((psum.mul_left _).add (hWs.mul_left _)).add (hPs.mul_left _)
  have lhsS : Summable (fun j => p j * ‖r j - Bh j‖^2) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (p0 j) (sq_nonneg _)) point rhsS
  -- summability of the residual itself
  have rS : Summable (fun j => p j * ‖r j‖^2) := by
    have bound (j : ℕ) : p j * ‖r j‖^2 ≤ 5 * (p j * ‖Bk j‖^2) + 5 * (‖f‖ * |Kd|)^2 * p j +
        5 * ‖f‖^2 * (p j * dampingCommutatorSq S u hu ε (residualCollarProfile S hR) (B.fermionKet j)) +
        5 * (p j * ‖P j - Bv j‖^2) + 5 * (p j * ‖Bv j‖^2) := by
      have e : r j = Bk j - D j + W j + (P j - Bv j) + Bv j := by simp only [r]; abel
      have t : ‖r j‖ ≤ ‖Bk j‖ + ‖D j‖ + ‖W j‖ + ‖P j - Bv j‖ + ‖Bv j‖ := by
        rw [e]
        calc _ ≤ ‖Bk j - D j + W j + (P j - Bv j)‖ + ‖Bv j‖ := norm_add_le _ _
          _ ≤ ‖Bk j - D j + W j‖ + ‖P j - Bv j‖ + ‖Bv j‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖Bk j - D j‖ + ‖W j‖ + ‖P j - Bv j‖ + ‖Bv j‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖Bk j‖ + ‖D j‖ + ‖W j‖ + ‖P j - Bv j‖ + ‖Bv j‖ := by gcongr; exact norm_sub_le _ _
      have sq := (pow_le_pow_left₀ (norm_nonneg _) t 2).trans sq_sum_five
      have hD2 : ‖D j‖^2 ≤ (‖f‖ * |Kd|)^2 := pow_le_pow_left₀ (norm_nonneg _) (hDb j) 2
      have := mul_le_mul_of_nonneg_left sq (p0 j)
      nlinarith [mul_le_mul_of_nonneg_left hD2 (p0 j), mul_le_mul_of_nonneg_left (hWj j) (p0 j)]
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (p0 j) (sq_nonneg _)) bound ?_
    exact (((((B.dampedTransferKet_cost u hu hε hb hp (probeKinOp S f hf)).mul_left 5).add
      (psum.mul_left _)).add (hWs.mul_left _)).add (hPs.mul_left _)).add
      ((B.dampedTransferKet_cost u hu hε hb hp fv).mul_left 5)
  refine ⟨r, rS, fun j => ⟨hv j, ?_⟩, ?_⟩
  · -- the residual equation
    have hid : (B.levels.energy j : ℂ) • v j + r j =
        sectorKinOp S (v j) (hv j) + (allProbeColumn S u hu Jf
          (⟨B.wardCoulombKet j, B.wardCoulombKet_fermionic j⟩ : FermionSpace S (M.q*l^3)) f).val + P j := by
      change _ = sectorKinOp S (allProbeColumn S u hu Jf (B.fermionKet j) f).val (hv j) + _ + _
      rw [eqn j]
      simp only [r, v, Bk, GibbsCell.dampedTransferKet]
      abel
    rw [hid]
    filter_upwards [Lp.coeFn_add (sectorKinOp S (v j) (hv j) + (allProbeColumn S u hu Jf
          (⟨B.wardCoulombKet j, B.wardCoulombKet_fermionic j⟩ : FermionSpace S (M.q*l^3)) f).val) (P j),
      Lp.coeFn_add (sectorKinOp S (v j) (hv j)) (allProbeColumn S u hu Jf
          (⟨B.wardCoulombKet j, B.wardCoulombKet_fermionic j⟩ : FermionSpace S (M.q*l^3)) f).val,
      hPe j] with x e1 e2 e3
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e3]
    ring
  · -- the Gibbs-weighted bound
    calc (∑' j, p j * ‖r j - Bh j‖^2)
        ≤ ∑' j, (3 * (‖f‖ * |Kd|)^2 * p j +
            3 * ‖f‖^2 * (p j * dampingCommutatorSq S u hu ε (residualCollarProfile S hR) (B.fermionKet j)) +
            3 * (p j * ‖P j - Bv j‖^2)) := lhsS.tsum_le_tsum point rhsS
      _ = 3 * (‖f‖ * |Kd|)^2 * (∑' j, p j) +
            3 * ‖f‖^2 * (∑' j, p j * dampingCommutatorSq S u hu ε (residualCollarProfile S hR) (B.fermionKet j)) +
            3 * (∑' j, p j * ‖P j - Bv j‖^2) := by
          rw [Summable.tsum_add ((psum.mul_left _).add (hWs.mul_left _)) (hPs.mul_left _),
            Summable.tsum_add (psum.mul_left _) (hWs.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]
      _ ≤ 3 * (‖f‖ * |Kd|)^2 * 1 + 3 * ‖f‖^2 * C2^2 + 3 * (C3 * ‖f‖)^2 := by
          rw [pone]
          gcongr
      _ ≤ (2 * (|Kd| + C2 + C3) * ‖f‖)^2 := by
          have h0 : 0 ≤ ‖f‖ := norm_nonneg _
          have h1 : 0 ≤ |Kd| := abs_nonneg _
          nlinarith [mul_nonneg h1 hC2, mul_nonneg h1 hC3, mul_nonneg hC2 hC3, sq_nonneg ‖f‖,
            mul_nonneg (mul_nonneg h1 hC2) (sq_nonneg ‖f‖), mul_nonneg (mul_nonneg h1 hC3) (sq_nonneg ‖f‖),
            mul_nonneg (mul_nonneg hC2 hC3) (sq_nonneg ‖f‖)]

/-- **The warm positive density floor from the two commutator bounds.** -/
theorem eventualSpectatorReadouts_of_commutators {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) (hGN : SpectatorInterpolation) (spec : CollarSpectatorCommutatorBound Λ M β)
    (coul : CollarCoulombCommutatorBound Λ M β) : EventualSpectatorReadouts Λ M β :=
  eventualSpectatorReadouts_of_residualEstimate M hβ hGN
    (collarDampedResidualEstimate_of_commutators M spec coul)

end ThermalCrystals.PhysicalBoundary
