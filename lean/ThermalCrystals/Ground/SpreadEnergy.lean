module

public import ThermalCrystals.Ground.CountGain
public import ThermalCrystals.Ground.SpreadCoulombEnergy

/-! # The energy of the state with spread electrons

Compared with the cut off eigenfunction, the state with spread electrons loses the kinetic energy of
the electrons in the ball. It gains the kinetic energy of the clouds and the change of the Coulomb
energy. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace ThermalCrystals.Ground
open Interacting Crowding RadialCountCutoff SmoothMultiplier

variable {Λ : Lattice} {M : NeutralMotif Λ} {β W : ℝ} {d : CalibratedData W}

/-- The change of the Coulomb energy when the electrons in the ball are spread, averaged over the
positions in `f ψ_n`. -/
def spreadCoulombChange (w : CalibratedWindow d M β) (n : ℕ) : ℝ :=
  ∫ x, bumpCoulombChange M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
    (w.D.inside x) (w.trial.profile x) x * ‖w.D.level n x‖^2 ∂fermionConfigMeasure w.D.S w.D.N

/-- The kinetic energy of the state with spread electrons is at most that of `f ψ_n`, minus the
kinetic energy in the ball, plus the kinetic energy of the clouds. -/
theorem countLevelTrace_kinetic_le (w : CalibratedWindow d M β) (n : ℕ) :
    (w.countLevelTrace n (TraceForm.sectorKinENN w.D.S)).toReal ≤
      w.D.kinForm (w.D.level n) - w.D.levelInsideKinetic n +
      ((1/2:ℝ) * ∑ a : Fin 3, w.occupiedBound a) * ‖w.D.level n‖^2 := by
  have exterior : 0 ≤ w.D.kinForm (w.D.level n) - w.D.levelInsideKinetic n := by
    rw [← w.exterior_level_kinetic_eq n]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => integral_nonneg fun x => ?_)
    apply mul_nonneg _ (sq_nonneg _)
    exact sub_nonneg.mpr (Set.indicator_le_self' (fun _ _ => zero_le_one) _)
  have price : 0 ≤ (1/2:ℝ) * ∑ a : Fin 3, w.occupiedBound a :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => CalibratedWindow.occupiedBound_nonneg w a)
  apply ENNReal.toReal_le_of_le_ofReal (add_nonneg exterior (mul_nonneg price (sq_nonneg _)))
  rw [w.countLevelTrace_eq]
  exact w.level_sectorKinENN_le n

/-- Spreading the electrons lowers the energy by `gain` if the change of the Coulomb energy and the
kinetic energy of the clouds are smaller than the kinetic energy in the ball by that amount. -/
theorem GroundCell.countGainInequality_of_calibrated_bound (w : CalibratedWindow d M 1)
    (Γ : GroundCell M w.D.l w.D.hl) (hB : Γ.cell = w.D.B) (n : ℕ) (gain : ℝ)
    (classicalCost : gain + spreadCoulombChange w n +
      (((1/2:ℝ) * ∑ a : Fin 3, w.occupiedBound a) + calibratedCoulombConst d w.D.A w.D.r * w.D.K^(3/2:ℝ)) *
        ‖w.D.level n‖^2 ≤ w.D.levelInsideKinetic n) : Γ.CountGainInequality w.D.cutoff n gain := by
  apply GroundCell.countGainInequality_of_trial_traces w Γ hB n gain
  rw [countLevelTrace_coulombPart, countLevelTrace_coulombPart]
  have ket : w.D.level n = mult w.D.S w.D.cutoff (Γ.cell.ψ n) := by
    rw [hB]
    apply Lp.ext
    unfold CountWindow.level GibbsCell.radialTruncatedEigenfunction
    exact (MemLp.coeFn_toLp _).trans (mult_ae _ _ _).symm
  have old : Γ.countFormEnergy (mult w.D.S w.D.cutoff (Γ.cell.ψ n)) =
      w.D.kinForm (w.D.level n) + w.D.coulForm (w.D.level n) := by
    rw [← ket, GroundCell.countFormEnergy, hB]
    rfl
  rw [old]
  have kinetic := countLevelTrace_kinetic_le w n
  have potential := w.level_coulomb_le n
  change _ ≤ w.D.coulForm (w.D.level n) + spreadCoulombChange w n +
    calibratedCoulombConst d w.D.A w.D.r * w.D.K^(3/2:ℝ) * ‖w.D.level n‖^2 at potential
  linarith only [kinetic, potential, classicalCost]

/-- The same for the cutoff that is chosen for a ground state. -/
theorem CrowdingCutoff.countGainInequality_of_trial_bound {l : ℕ} {hl : 1 ≤ l}
    {z : Phys} {A r K : ℝ} (G : CrowdingCutoff (Λ.supercell l hl) (M.q*l^3) z W r K (A*K))
    (Γ : GroundCell M l hl) (hA : 0 < A) (hK : 4 ≤ K) (cal : G.Calibration Γ hA hK d)
    (n : ℕ) (hn : mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) ≠ 0) (gain : ℝ)
    (h : let w := G.calibratedWindow Γ hA hK d cal n hn
         gain + spreadCoulombChange w n +
           (((1/2:ℝ) * ∑ a : Fin 3, w.occupiedBound a) + calibratedCoulombConst d A r * K^(3/2:ℝ)) *
             ‖mult (Λ.supercell l hl) G.f (Γ.cell.ψ n)‖^2 ≤ w.D.levelInsideKinetic n) :
    Γ.CountGainInequality G.f n gain := by
  let w := G.calibratedWindow Γ hA hK d cal n hn
  apply GroundCell.countGainInequality_of_calibrated_bound w Γ rfl n gain
  rw [show w.D.level n = _ from G.countWindow_level Γ hA hK n]
  exact h

end ThermalCrystals.Ground
