module

public import ThermalCrystals.Ground.CountGain
public import ThermalCrystals.CountCalibratedCoulomb
public import ThermalCrystals.L2Norm

/-! # The law of the positions for one eigenfunction

The law with the density `|ψ_k|²` is absolutely continuous with respect to that of the canonical
mixture. The mass of the cutoff and the change of the Coulomb energy for `f ψ_k` are integrals over
it. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical
namespace ThermalCrystals.Ground
open Interacting RadialCountCutoff Crowding SmoothMultiplier

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The law of the positions and spins in the state `ψ_k`, with the density `|ψ_k|²`. -/
def levelLaw (B : GibbsCell M β l hl) (k : ℕ) : Measure (SectorConfig (M.q*l^3)) :=
  (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)).withDensity
    fun x => ENNReal.ofReal (‖B.ψ k x‖^2)

instance levelLaw_probability (B : GibbsCell M β l hl) (k : ℕ) : IsProbabilityMeasure (levelLaw B k) := by
  constructor
  rw [levelLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_Lp (B.ψ k)) (ae_of_all _ fun _ => sq_nonneg _),
    integral_norm_sq_Lp, B.ortho.norm_eq_one k]
  norm_num

theorem levelLaw_ac (B : GibbsCell M β l hl) (k : ℕ) :
    levelLaw B k ≪ fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) :=
  withDensity_absolutelyContinuous _ _

/-- The law of one eigenfunction is absolutely continuous with respect to the canonical law. -/
theorem levelLaw_ac_reference (B : GibbsCell M β l hl) (k : ℕ) :
    levelLaw B k ≪ B.configurationLaw := by
  apply Measure.absolutelyContinuous_sum_right k
  exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr (canonicalGibbs_pos B.levels k)).ne'

theorem levelLaw_integrable (B : GibbsCell M β l hl) (k : ℕ)
    {f : SectorConfig (M.q*l^3) → ℝ} (hi : Integrable f B.configurationLaw) :
    Integrable f (levelLaw B k) := by
  apply (integrable_smul_measure (ENNReal.ofReal_pos.mpr (canonicalGibbs_pos B.levels k)).ne'
    ENNReal.ofReal_ne_top).mp
  exact hi.mono_measure (Measure.le_sum (fun j => ENNReal.ofReal (canonicalGibbs B.levels j) • levelLaw B j) k)

theorem levelLaw_integral (B : GibbsCell M β l hl) (k : ℕ) (f : SectorConfig (M.q*l^3) → ℝ) :
    (∫ x, f x ∂levelLaw B k) = ∫ x, ‖B.ψ k x‖^2 * f x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
  have hm : Measurable fun x => ENNReal.ofReal (‖B.ψ k x‖^2) :=
    ENNReal.measurable_ofReal.comp (((Lp.stronglyMeasurable (B.ψ k)).measurable.norm).pow_const 2)
  rw [levelLaw, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

variable {W : ℝ} {d : CalibratedData W}

/-- The expectation of `f²` in the state `ψ_k` is `‖f ψ_k‖²`. -/
theorem levelLaw_cutoff_mass (w : CalibratedWindow d M β) (k : ℕ) :
    (∫ x, (w.D.cutoff x)^2 ∂levelLaw w.D.B k) = ‖w.D.level k‖^2 := by
  rw [levelLaw_integral, ← integral_norm_sq_Lp]
  have hrep : ⇑(w.D.level k) =ᵐ[fermionConfigMeasure w.D.S w.D.N] fun x => (w.D.cutoff x : ℂ) * w.D.B.ψ k x := by
    unfold CountWindow.level GibbsCell.radialTruncatedEigenfunction
    exact MemLp.coeFn_toLp _
  exact integral_congr_ae (hrep.mono fun x hx => by
    dsimp only at hx ⊢
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm])

/-- The change of the Coulomb energy when the electrons of `f ψ_k` are spread, as an expectation in
the state `ψ_k`. -/
theorem levelLaw_even_coulomb (w : CalibratedWindow d M β) (k : ℕ) :
    (∫ x, w.trial.coulomb x ∂levelLaw w.D.B k) =
    ∫ x, bumpCoulombChange M w.D.l w.D.hl (evenGreen w.D.B.green_eq) (w.D.inside x)
      (w.trial.profile x) x * ‖w.D.level k x‖^2 ∂fermionConfigMeasure w.D.S w.D.N := by
  rw [levelLaw_integral]
  have hrep : ⇑(w.D.level k) =ᵐ[fermionConfigMeasure w.D.S w.D.N] fun x => (w.D.cutoff x : ℂ) * w.D.B.ψ k x := by
    unfold CountWindow.level GibbsCell.radialTruncatedEigenfunction
    exact MemLp.coeFn_toLp _
  apply integral_congr_ae
  filter_upwards [hrep, w.bumpCoulombChange_even_ae_eq.1] with x hx hΔ
  rw [← hΔ, hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end ThermalCrystals.Ground
