module

public import ThermalCrystals.DensityMatrixDensity
public import ThermalCrystals.ReferenceMeasure
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ground states of non-interacting electrons in a periodic potential

The density matrices of the fibres count both spins, so an occupation is at most two.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

local instance occupationOperatorNormedGroup : NormedAddCommGroup
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance occupationOperatorNormedSpace : NormedSpace ℂ
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

instance : IsProbabilityMeasure zoneMeasure where
  measure_univ := by rw [zoneMeasure, Measure.restrict_apply_univ, volume_BZ]

namespace GroundOccupation

variable {L : Lattice} {v : Cell → ℝ} {μ q : ℝ} (G : GroundOccupation L v μ q)

/-- One-spin trace of the spatial occupation against a bounded operator. -/
def pair (κ : Fin 3 → ℝ) (B : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) : ℂ :=
  (1 / 2) * (G.matrix κ).traceFunctional B

private theorem diagonal_integrable :
    Integrable (fun p : (Fin 3 → ℝ) × Cell => (G.matrix p.1).density p.2)
      (zoneMeasure.prod μcell) := by
  refine (integrable_prod_iff G.measurable_diagonal).2 ⟨?_, ?_⟩
  · exact Eventually.of_forall fun κ => (G.matrix κ).density_integrable
  · convert G.integrable_trace using 1
    funext κ
    simp only [DensityMatrix.density, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (G.matrix κ).integral_density

private theorem integrated_diagonal_integrable :
    Integrable (fun x => ∫ κ, (G.matrix κ).density x ∂zoneMeasure) μcell :=
  G.diagonal_integrable.integral_prod_right

theorem density_integrable : Integrable G.density (cellMeasure L) :=
  (G.integrated_diagonal_integrable.const_mul _).smul_measure ENNReal.ofReal_ne_top

end GroundOccupation

/-- The integrated spatial trace against a bounded multiplier, times spin two, is the
physical density pairing. The test is represented in normalized cell coordinates. -/
theorem groundOccupation_density_pairing {L : Lattice} {v : Cell → ℝ} {μ q : ℝ}
    (G : GroundOccupation L v μ q) (f : Lp ℂ ∞ μcell) :
    2 * (∫ κ, G.pair κ (DensityMatrix.multiplication f) ∂zoneMeasure) =
      (∫ x, f x * (G.density x : ℂ) ∂cellMeasure L) := by
  have hV := vol_pos L
  let D : (Fin 3 → ℝ) × Cell → ℂ := fun p => f p.2 * ((G.matrix p.1).density p.2 : ℂ)
  have hD : Integrable D (zoneMeasure.prod μcell) := by
    apply G.diagonal_integrable.ofReal.bdd_mul
    · exact (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    · exact Measure.quasiMeasurePreserving_snd.ae (DensityMatrix.bounded_function_ae_norm f)
  calc
    _ = ∫ κ, (G.matrix κ).traceFunctional (DensityMatrix.multiplication f) ∂zoneMeasure := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun κ => by simp only [GroundOccupation.pair]; ring
    _ = ∫ κ, (∫ x, D (κ, x) ∂μcell) ∂zoneMeasure := by
      simp only [D, DensityMatrix.traceFunctional_multiplication]
    _ = ∫ x, (∫ κ, D (κ, x) ∂zoneMeasure) ∂μcell := integral_integral_swap hD
    _ = ∫ x, f x * ((∫ κ, (G.matrix κ).density x ∂zoneMeasure : ℝ) : ℂ) ∂μcell := by
      congr 1
      funext x
      rw [← integral_complex_ofReal, ← integral_const_mul]
    _ = _ := by
      rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal hV.le, ← integral_smul]
      congr 1
      funext x
      rw [GroundOccupation.density, Complex.ofReal_mul, Complex.ofReal_inv, Complex.real_smul]
      field_simp [hV.ne']

namespace GroundOccupation

variable {L : Lattice} {v : Cell → ℝ} {μ q : ℝ} (G : GroundOccupation L v μ q)

/-- Bounded multiplier tests determine the physical density up to a null set. -/
theorem density_unique {n : Cell → ℝ} (hn : Integrable n (cellMeasure L))
    (h : ∀ f : Lp ℂ ∞ μcell,
      2 * (∫ κ, G.pair κ (DensityMatrix.multiplication f) ∂zoneMeasure) =
        (∫ x, f x * (n x : ℂ) ∂cellMeasure L)) :
    G.density =ᵐ[cellMeasure L] n := by
  have heq : (fun x => (G.density x : ℂ)) =ᵐ[cellMeasure L] fun x => (n x : ℂ) := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ G.density_integrable.ofReal hn.ofReal ?_
    intro s hs _
    let indicator := s.indicator (fun _ : Cell => (1 : ℂ))
    have hi : MemLp indicator ∞ μcell := (memLp_const (1 : ℂ)).indicator hs.nullMeasurableSet
    let f := hi.toLp indicator
    have hf : (f : Cell → ℂ) =ᵐ[cellMeasure L] indicator :=
      Measure.ae_smul_measure hi.coeFn_toLp (ENNReal.ofReal L.vol)
    have htest (r : Cell → ℝ) : (∫ x, f x * (r x : ℂ) ∂cellMeasure L) =
        (∫ x in s, (r x : ℂ) ∂cellMeasure L) := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      by_cases hxS : x ∈ s <;> simp [hx, indicator, hxS]
    simpa only [htest] using (groundOccupation_density_pairing G f).symm.trans (h f)
  filter_upwards [heq] with x hx using Complex.ofReal_injective hx

/-- The density integrates to the number of electrons per cell. -/
theorem density_mass : (∫ x, G.density x ∂cellMeasure L) = q := by
  let h : MemLp (fun _ : Cell => (1 : ℂ)) ∞ μcell := memLp_const 1
  let f := h.toLp (fun _ => (1 : ℂ))
  have hf : (f : Cell → ℂ) =ᵐ[μcell] fun _ => 1 := h.coeFn_toLp
  have hM : DensityMatrix.multiplication f = ContinuousLinearMap.id ℂ (Lp ℂ 2 μcell) := by
    ext u : 1
    apply Lp.ext
    filter_upwards [DensityMatrix.multiplication_coe f u, hf] with x hx hx'
    simpa only [ContinuousLinearMap.id_apply, hx', one_mul] using hx
  have hpair := groundOccupation_density_pairing G f
  rw [hM] at hpair
  have htest : (∫ x, f x * (G.density x : ℂ) ∂cellMeasure L) =
      (∫ x, (G.density x : ℂ) ∂cellMeasure L) := by
    rw [cellMeasure, integral_smul_measure, integral_smul_measure]
    congr 1
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx, one_mul]
  rw [htest, integral_complex_ofReal] at hpair
  have htrace : 2 * (∫ κ, G.pair κ (ContinuousLinearMap.id ℂ (Lp ℂ 2 μcell)) ∂zoneMeasure) =
      (q : ℂ) := by
    calc
      _ = ∫ κ, ((G.matrix κ).trace : ℂ) ∂zoneMeasure := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
        change 2 * ((1 / 2 : ℂ) * (G.matrix κ).traceFunctional
          (ContinuousLinearMap.id ℂ (Lp ℂ 2 μcell))) = ((G.matrix κ).trace : ℂ)
        rw [DensityMatrix.traceFunctional_id]
        ring
      _ = _ := by rw [integral_complex_ofReal, G.filling]
  simpa only [Complex.ofReal_re] using congrArg Complex.re (hpair.symm.trans htrace)

/-- The filling of a ground occupation is the integral of its density over the cell. -/
theorem filling_eq_of_density {n : Cell → ℝ} (same : G.density =ᵐ[μcell] n) :
    q = ∫ x, n x ∂cellMeasure L :=
  G.density_mass.symm.trans (integral_congr_ae (Measure.ae_smul_measure same (ENNReal.ofReal L.vol)))

end GroundOccupation
end ThermalCrystals.Ground
