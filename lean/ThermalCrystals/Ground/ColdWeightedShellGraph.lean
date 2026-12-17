import ThermalCrystals.Ground.GroundShellTransfer
import ThermalCrystals.WeightedShellSpectralTransfer

/-! # High Fourier modes on a shrinking ground-state bank -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary WardShell TaggedHessian PhysicalSpectator RadialCountGate GateKinetic
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
private abbrev Freq := Fin 2 × (Fin 3 → ℤ)

/-- The ground graph equation prices the four errors of a high Fourier mode.
The finite sum uses only columns at the ground energy and has no heat term. -/
theorem weighted_ground_cube_mode (Γ : GroundCell M l hl) (hN : 2 ≤ N) (y : Phys)
    {a R h₀ A : ℝ} (ha : 0 < a) (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a)
    (fit : 2*a < greenInjectivityRadius S) {m : ℕ} (Q : WeightedShellBanks S y R h₀ A m)
    (j : ℕ) {c : Index} (hc : c ∈ labels R (weightedShellSpacing h₀ (weightedShellCap j) m))
    (P : WardPilot.Profile S) (J : Finset ℕ) (e : Freq) (high : weightedShellCap j < Lattice.kin S 0 e.2)
    (X : ℕ → Fin (8*2^j) → Freq → FermionSpace S N)
    (col : ∀ t ∈ J, ∀ k i, inner ℂ (Γ.cell.fermionKet i) (X t k e) =
      replacementKernel S (cutoffPlaneWave S P.val e.1 e.2) ((Q.cube j c e.1).g k)
        (coulomb M l hl Γ.cell.green) (Γ.cell.fermionKet i) (physicalShell S N (physicalCountProfile S y ha).val j (Γ.cell.fermionKet t))) :
    let χ := physicalCountProfile S y ha
    let f := cutoffPlaneWave S P.val e.1 e.2
    let g k s := (Q.cube j c s).g k
    let p := Γ.weight
    let lam := Lattice.kin S 0 e.2
    lam^2 * (∑ t ∈ J, p t * annihilatorSquare S f (physicalShell S N χ.val j (Γ.cell.fermionKet t)).val) ≤
      8 * ((((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, ∑ t ∈ J, p t *
        shellCubeResidualWork Γ.cell χ P j t (g k) (fun s => (Q.cube j c s).domain k) (X t k) e) := by
  intro χ f g p lam
  let bank := Q.cube j c e.1
  let v t := physicalShell S N χ.val j (Γ.cell.fermionKet t)
  let G t := shellGateKineticKet χ j (Γ.cell.fermionKet t) (Γ.cell.graph t)
  let D k t := shellCubeResidualWork Γ.cell χ P j t (g k) (fun s => (Q.cube j c s).domain k) (X t k) e
  let anchor k t := taggedReplacement S f (probeKinOp S (bank.g k) (bank.domain k)) N (v t)
  let cut k t := shellCubeCutoffMode P (g k) (v t) e
  let gate k t := taggedReplacement S f (bank.g k) N (G t)
  let rest k t := anchor k t - taggedReplacement S (probeKinOp S f (clipped_mode_graph S P e.1 e.2))
    (bank.g k) N (v t) + (lam:ℂ) • taggedReplacement S f (bank.g k) N (v t) + gate k t + X t k e
  let avg := (((8*2^j:ℕ):ℝ))⁻¹
  have hs := weightedShellSpacing_bounds (weightedShellCap_one_le j) hh₀ m
  have kms := Γ.shell_anchor_transfer hN J e.1 f (clipped_mode_graph S P e.1 e.2) (cutoffPlaneWave_spin _ _ _ _)
    bank.g bank.domain bank.unit bank.spin χ (profile_nonneg S y ha fit) j bank.support bank.measurable bank.vanishes
    (countWindow S y (a/2)) (countProfile_plateau S y ha fit)
    (fun k => (bank.subset_ball k).trans (shell_cube_ball_subset S y hs.1 hs.2 cover hc))
    bank.disjoint (by push_cast; exact le_refl _) (by positivity)
    ((zero_lt_one.trans_le (weightedShellCap_one_le j)).trans high) (fun k t => X t k e) (fun k t ht i => col t ht k i)
  change lam^2 * _ ≤ 2*(avg * ∑ k, ∑ t ∈ J, p t * ‖rest k t‖^2) at kms
  have bound (k t) : ‖rest k t‖^2 ≤ 4*D k t := by
    have eq : rest k t = (anchor k t+cut k t)+(gate k t+X t k e) := by
      dsimp only [rest,cut,shellCubeCutoffMode,f,bank,g,lam]
      abel
    rw [eq]
    exact ShellAnchorData.norm_four_sq _ _ _ _
  have each (k) : (∑ t ∈ J, p t * ‖rest k t‖^2) ≤ 4*(∑ t ∈ J, p t * D k t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    calc p t * ‖rest k t‖^2 ≤ p t * (4 * D k t) := mul_le_mul_of_nonneg_left (bound k t) (Γ.weight_nonneg t)
      _ = _ := by ring
  calc _ ≤ 2*(avg * ∑ k, ∑ t ∈ J, p t * ‖rest k t‖^2) := kms
    _ ≤ 2*(avg * ∑ k, 4*(∑ t ∈ J, p t * D k t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => each k)
        (by dsimp [avg]; positivity)) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

end ThermalCrystals.Ground
