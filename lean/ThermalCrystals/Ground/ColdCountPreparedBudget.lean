import ThermalCrystals.Ground.ColdCountCalibratedWindow
import ThermalCrystals.Ground.ColdCountLevelCoulombTrace

/-! # The physical scalar energy budget of one ground replacement

The occupied kinetic envelope and finite signed Coulomb trace of the prepared
kets are compared with the same gated input level. This leaves the classical
blob-energy change and the localized inside kinetic energy. -/

noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary BlobBudget RadialCountGate GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {β W : ℝ} {d : CalibratedData W}

/-- Kinetic energy of the old gated level inside the collar sphere. -/
def preparedInsideKinetic (w : CalibratedWindow d M β) (n : ℕ) : ℝ :=
  (1/2:ℝ) * ∑ k : Fin w.D.N, ∑ a : Fin 3, ∫ x,
    (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1 : ℝ)) (x k).1 *
      ‖sectorGradient w.D.S (w.D.level n) k a x‖^2 ∂fermionConfigMeasure w.D.S w.D.N

/-- Signed classical Coulomb change, averaged against the same gated input ket. -/
def preparedCoulombChange (w : CalibratedWindow d M β) (n : ℕ) : ℝ :=
  ∫ x, blobCoulombChange M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
    (w.D.inside x) (w.trial.profile x) x * ‖w.D.level n x‖^2 ∂fermionConfigMeasure w.D.S w.D.N

theorem countLevelTrace_coulombPart (w : CalibratedWindow d M β) (n : ℕ) (sgn : ℝ) :
    w.countLevelTrace n (w.countCoulombPart sgn) = w.levelKetCoulombPart sgn n :=
  (w.countLevelTrace_eq n _).trans (preparedLevelTrace_coulombPart w n sgn)

/-- The real prepared kinetic energy is bounded by the exterior cut energy
plus the occupied inside replacement cost. -/
theorem countLevelTrace_kinetic_le (w : CalibratedWindow d M β) (n : ℕ) :
    (w.countLevelTrace n (TraceForm.sectorKinENN w.D.S)).toReal ≤
      w.D.kinForm (w.D.level n) - preparedInsideKinetic w n +
      ((1/2:ℝ) * ∑ a : Fin 3, w.occupiedBound a) * ‖w.D.level n‖^2 := by
  have exterior : 0 ≤ w.D.kinForm (w.D.level n) - preparedInsideKinetic w n := by
    rw [show w.D.kinForm (w.D.level n) - preparedInsideKinetic w n = _ from (PhysicalBoundary.CalibratedWindow.exterior_level_kinetic_eq w n).symm]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => integral_nonneg fun x => ?_)
    apply mul_nonneg _ (sq_nonneg _)
    exact sub_nonneg.mpr (Set.indicator_le_self' (fun _ _ => zero_le_one) _)
  have price : 0 ≤ (1/2:ℝ) * ∑ a : Fin 3, w.occupiedBound a :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => occupiedBound_nonneg w a)
  apply ENNReal.toReal_le_of_le_ofReal (add_nonneg exterior (mul_nonneg price (sq_nonneg _)))
  rw [w.countLevelTrace_eq]
  exact prepared_level_kinetic_le w n

/-- A classical scalar budget buys the requested gain on the actual prepared
replacement in the original physical sector. -/
theorem GroundCell.levelCountReplacement_of_calibrated_budget (w : CalibratedWindow d M 1)
    (Γ : GroundCell M w.D.l w.D.hl) (hB : Γ.cell = w.D.B) (n : ℕ) (gain : ℝ)
    (classicalCost : gain + preparedCoulombChange w n +
      (((1/2:ℝ) * ∑ a : Fin 3, w.occupiedBound a) + calibratedCoulombConst d w.D.A w.D.r * w.D.K^(3/2:ℝ)) *
        ‖w.D.level n‖^2 ≤ preparedInsideKinetic w n) : Γ.LevelCountReplacement w.D.gate n gain := by
  apply GroundCell.levelCountReplacement_of_prepared_traces w Γ hB n gain
  rw [countLevelTrace_coulombPart, countLevelTrace_coulombPart]
  have ket : w.D.level n = mult w.D.S w.D.gate (Γ.cell.ψ n) := by
    rw [hB]
    apply Lp.ext
    unfold CountWindow.level GibbsCell.radialGatedKet
    exact (MemLp.coeFn_toLp _).trans (mult_ae _ _ _).symm
  have old : Γ.countFormEnergy (mult w.D.S w.D.gate (Γ.cell.ψ n)) =
      w.D.kinForm (w.D.level n) + w.D.coulForm (w.D.level n) := by
    rw [← ket, GroundCell.countFormEnergy, hB]
    rfl
  rw [old]
  have kinetic := countLevelTrace_kinetic_le w n
  have potential := prepared_level_coulomb_le w n
  change _ ≤ w.D.coulForm (w.D.level n) + preparedCoulombChange w n +
    calibratedCoulombConst d w.D.A w.D.r * w.D.K^(3/2:ℝ) * ‖w.D.level n‖^2 at potential
  linarith only [kinetic, potential, classicalCost]

/-- Specialize the prepared budget to the gate selected from the actual ground
law. The original ket and every replacement use this gate and centre. -/
theorem GroundCountGate.levelCountReplacement_of_prepared_budget {l : ℕ} {hl : 1 ≤ l}
    {z : Phys} {A r K : ℝ} (G : GroundCountGate (Λ.supercell l hl) (M.q*l^3) z W r K (A*K))
    (Γ : GroundCell M l hl) (hA : 0 < A) (hK : 4 ≤ K) (cal : G.Calibration Γ hA hK d)
    (n : ℕ) (hn : mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) ≠ 0) (gain : ℝ)
    (h : let w := G.calibratedWindow Γ hA hK d cal n hn
         gain + preparedCoulombChange w n +
           (((1/2:ℝ) * ∑ a : Fin 3, w.occupiedBound a) + calibratedCoulombConst d A r * K^(3/2:ℝ)) *
             ‖mult (Λ.supercell l hl) G.f (Γ.cell.ψ n)‖^2 ≤ preparedInsideKinetic w n) :
    Γ.LevelCountReplacement G.f n gain := by
  let w := G.calibratedWindow Γ hA hK d cal n hn
  apply GroundCell.levelCountReplacement_of_calibrated_budget w Γ rfl n gain
  rw [show w.D.level n = _ from G.countWindow_level Γ hA hK n]
  exact h

end ThermalCrystals.Ground
