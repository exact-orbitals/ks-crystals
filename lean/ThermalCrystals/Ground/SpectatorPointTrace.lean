module

public import ThermalCrystals.Ground.BlochCoefficientsSummable
public import ThermalCrystals.Ground.TaggedColumn
public import ThermalCrystals.H2Cont
public import ThermalCrystals.FourierCoefficients

/-!
# Spectator point traces from fractional Fourier regularity

For coefficients `z m` in a spectator Hilbert space, the point trace is the squared norm of the
Fourier-series value.  If `(1 + |m|²)^t ‖z m‖²` is summable with `3/2 < t`, Cauchy--Schwarz and
the three-dimensional lattice sum give absolute convergence, a pointwise bound independent of the
point, and continuity of the trace.  With `H = ColumnSpace S n` the value is an `n`-spectator
vector.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate BigOperators

namespace ThermalCrystals.Ground

local notation "Modes" => Fin 3 → ℤ

/-- The continuous Fourier representative of a spectator-valued vector at the point `R`. -/
def spectatorPointValue {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (z : Modes → H) (R : Cell) : H :=
  ∑' m, UnitAddTorus.mFourier m R • z m

/-- The spectator density at `R`: the squared fibre norm of the Fourier representative. -/
def spectatorPointTrace {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (z : Modes → H) (R : Cell) : ℝ :=
  ‖spectatorPointValue z R‖ ^ 2

private theorem spectator_coefficient_cancel {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (t : ℝ) (z : Modes → H) (m : Modes) :
    (modeWeight m ^ t * ‖z m‖ ^ 2) * modeWeight m ^ (-t) =
      ‖z m‖ ^ 2 := by
  have hcancel : modeWeight m ^ t * modeWeight m ^ (-t) = 1 := by
    rw [← Real.rpow_add (modeWeight_pos m)]
    simp
  calc
    (modeWeight m ^ t * ‖z m‖ ^ 2) * modeWeight m ^ (-t) =
        (modeWeight m ^ t * modeWeight m ^ (-t)) * ‖z m‖ ^ 2 := by ring
    _ = ‖z m‖ ^ 2 := by rw [hcancel, one_mul]

/-- Fractional `H^t` regularity in dimension three implies absolute Fourier convergence. -/
theorem summable_spectator_coefficient_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {t : ℝ} (ht : 3 / 2 < t) (z : Modes → H)
    (hz : Summable fun m => modeWeight m ^ t * ‖z m‖ ^ 2) :
    Summable fun m => ‖z m‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((hz.add (summable_modeWeight_rpow ht)).mul_left (1 / 2 : ℝ))
  have hprod := (spectator_coefficient_cancel t z m).ge
  have h := two_mul_le_add_of_sq_le_mul
    (mul_nonneg (Real.rpow_nonneg (modeWeight_pos m).le _) (sq_nonneg ‖z m‖))
    (Real.rpow_nonneg (modeWeight_pos m).le _) hprod
  change ‖z m‖ ≤ (1 / 2 : ℝ) *
    (modeWeight m ^ t * ‖z m‖ ^ 2 + modeWeight m ^ (-t))
  linarith

/-- The Fourier series defining the point value converges absolutely in the spectator fibre. -/
theorem summable_spectatorPointValue {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {t : ℝ} (ht : 3 / 2 < t) (z : Modes → H)
    (hz : Summable fun m => modeWeight m ^ t * ‖z m‖ ^ 2) (R : Cell) :
    Summable fun m => UnitAddTorus.mFourier m R • z m := by
  apply Summable.of_norm
  simpa only [norm_smul, norm_mFourier_apply, one_mul] using
    summable_spectator_coefficient_norm ht z hz

end ThermalCrystals.Ground
