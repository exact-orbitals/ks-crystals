import ThermalCrystals.GibbsShellLimit
import ThermalCrystals.OrientedWardIncrement

/-! # Squared oriented Hamiltonian increments under the physical Gibbs law -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Convolution
namespace ThermalCrystals.PhysicalBoundary
open WardShell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}

/-- Sum over all active tagged moves on one physical shell, using the
new-minus-old twice-smeared frozen Hamiltonian. -/
def GibbsCell.hamiltonianWork (B : GibbsCell M β l hl) (η : NeutralSmear)
    (a : Fin 3 → ℝ) (R h : ℝ) (z : Index → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → Phys)
    (x : SectorConfig (M.q*l^3)) : ℝ :=
  let S := Λ.supercell l hl
  ∑ c ∈ labels R h, ∑ i,
    let y := inputPoint S (toCell a) (x i).1
    let H := S.lift (fun q => coulomb M l hl B.green (moveTag x i q))
    let V := η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] H
    (theta S (toCell a) h c (x i).1)^2 *
      (∫ t, V (fromCoord S a + t) * (η.profile (t-z c x i) - η.profile (t-y)))^2

theorem GibbsCell.restoredWork_eq_hamiltonianWork (B : GibbsCell M β l hl) (η : NeutralSmear)
    (a : Fin 3 → ℝ) (R h : ℝ) (z : Index → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → Phys)
    (x : SectorConfig (M.q*l^3)) :
    B.restoredWork η a R h z x = B.hamiltonianWork η a R h z x := by
  simp only [GibbsCell.restoredWork, GibbsCell.hamiltonianWork,
    shell_input_restoredMove_eq_smeared_coulomb_increment]

/-- The squared Hamiltonian work on all count shells of the full canonical
law is paid by the unweighted chart energy and one uniform self correction. -/
theorem sum_gibbs_hamiltonian_work (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0 : ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (a : Fin 3 → ℝ) (R h₀ : ℝ) (O : Set Phys)
      (z : ℕ → Index → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → Phys),
      let S := Λ.supercell l hl
      let b := toCell a
      let h := CountShell.width h₀
      let U := patch S b R h₀
      let A := CountShell.event (N := M.q*l^3) U
      IsCompact O → 0 < h₀ →
      (∀ j, ∀ c ∈ labels R (h j), ∀ v ∈ Metric.closedBall (center (h j) c) (4*h j),
        ∀ t ∈ tsupport η.profile, v-t ∈ O) →
      (∀ j, ∀ x ∈ A j, ∀ c ∈ labels R (h j), ∀ i, theta S b (h j) c (x i).1 ≠ 0 →
        z j c x i ∈ Metric.closedBall (center (h j) c) (4*h j)) →
      (∑' j, ENNReal.ofReal ((CountShell.scale j)^2) *
        ∫⁻ x in A j, ENNReal.ofReal (B.hamiltonianWork η a R (h j) (z j) x)
          ∂B.configurationLaw) ≤
        ENNReal.ofReal (32000*h₀^2*smearMass η.profile) *
          (∫⁻ x, ENNReal.ofReal (fieldEnergy O (fullSmearChart B η x a)) ∂B.configurationLaw)
          + ENNReal.ofReal (250*C*h₀^4) := by
  simpa only [GibbsCell.restoredWork_eq_hamiltonianWork] using sum_gibbs_restored_work Λ η

end ThermalCrystals.PhysicalBoundary
