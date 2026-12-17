import ThermalCrystals.OperatorLayerDensity
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ground occupation on a primitive torus

The one-fibre record of `OperatorLayerDefs` already sums the two spins. Its half is the spatial operator;
the trace and density of the stored matrix already include the factor two.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace

noncomputable section
namespace ThermalCrystals.Ground

local instance occupationOperatorNormedGroup : NormedAddCommGroup
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance occupationOperatorNormedSpace : NormedSpace ℂ
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

/-- Haar probability on the reciprocal torus, in the half-open reduced zone coordinates. -/
def zoneMeasure : Measure (Fin 3 → ℝ) := volume.restrict BZ

instance : IsProbabilityMeasure zoneMeasure where
  measure_univ := by rw [zoneMeasure, Measure.restrict_apply_univ, volume_BZ]

/-- Physical integration on the primitive torus in reduced coordinates. -/
def cellVolume (L : Lattice) : Measure Cell := ENNReal.ofReal L.vol • μcell

/-- A field at one chemical level. The fibre matrices use spin-summed occupations in `[0, 2]`.
On almost every fibre their orbitals form an eigenbasis, with a freely chosen occupation in
`[0, 2]` at equality. The eigenbasis may be chosen separately inside each degenerate eigenspace.
Only the integrated trace is prescribed. -/
structure GroundOccupation (L : Lattice) (v : Cell → ℝ) (μ q : ℝ) where
  matrix : (Fin 3 → ℝ) → DensityMatrix
  measurable_occupation : ∀ i, AEStronglyMeasurable (fun κ => (matrix κ).n i) zoneMeasure
  measurable_vector : ∀ i, AEStronglyMeasurable (fun κ => (matrix κ).vector i) zoneMeasure
  measurable_diagonal : AEStronglyMeasurable (fun p : (Fin 3 → ℝ) × Cell =>
    (matrix p.1).density p.2) (zoneMeasure.prod μcell)
  integrable_trace : Integrable (fun κ => (matrix κ).trace) zoneMeasure
  finite_kinetic : ∀ᵐ κ ∂zoneMeasure, (matrix κ).FiniteKinetic L κ
  integrable_kinetic : Integrable (fun κ => ((matrix κ).kineticENN L κ).toReal) zoneMeasure
  spectral : ∀ᵐ κ ∂zoneMeasure, ∃ E : Eigenbasis L v κ, (matrix κ).φ = E.φ ∧
    ∀ i, (E.ε i < μ → (matrix κ).n i = 2) ∧ (μ < E.ε i → (matrix κ).n i = 0)
  filling_pos : 0 < q
  filling : (∫ κ, (matrix κ).trace ∂zoneMeasure) = q

namespace GroundOccupation

variable {L : Lattice} {v : Cell → ℝ} {μ q : ℝ} (G : GroundOccupation L v μ q)

/-- Spatial occupation, acting on the cell Hilbert space, before multiplying by spin two. -/
def operator (κ : Fin 3 → ℝ) : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell :=
  (1 / 2 : ℂ) • (G.matrix κ).operator

/-- One-spin trace of the spatial occupation against a bounded operator. -/
def pair (κ : Fin 3 → ℝ) (B : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) : ℂ :=
  (1 / 2) * (G.matrix κ).traceFunctional B

/-- A physical density representative from the integrated spin-summed diagonal. -/
def density (x : Cell) : ℝ := L.vol⁻¹ * (∫ κ, (G.matrix κ).density x ∂zoneMeasure)

private theorem spinPair_meas (B : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :
    AEStronglyMeasurable (fun κ => (G.matrix κ).traceFunctional B) zoneMeasure := by
  simp only [DensityMatrix.traceFunctional_apply]
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun N : ℕ => fun κ =>
    ∑ i ∈ Finset.range N, ((G.matrix κ).n i : ℂ) *
      inner ℂ ((G.matrix κ).vector i) (B ((G.matrix κ).vector i)))
  · intro N
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable (G.measurable_occupation i)).mul
      ((G.measurable_vector i).inner (B.continuous.comp_aestronglyMeasurable (G.measurable_vector i)))
  · refine Eventually.of_forall fun κ => ?_
    exact (((G.matrix κ).functional_summable.map
      (ContinuousLinearMap.apply ℂ ℂ B) (ContinuousLinearMap.apply ℂ ℂ B).continuous).hasSum).tendsto_sum_nat

theorem pair_integrable (B : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :
    Integrable (fun κ => G.pair κ B) zoneMeasure := by
  apply ((G.integrable_trace.const_mul (‖B‖ / 2)).mono'
    ((G.spinPair_meas B).const_mul (1 / 2)))
  refine Eventually.of_forall fun κ => ?_
  change ‖(1 / 2 : ℂ) * (G.matrix κ).traceFunctional B‖ ≤ ‖B‖ / 2 * (G.matrix κ).trace
  rw [norm_mul, norm_div, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h := (G.matrix κ).traceFunctional.le_opNorm B
  rw [DensityMatrix.norm_traceFunctional] at h
  calc
    _ ≤ (1 / 2) * ((G.matrix κ).trace * ‖B‖) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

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

theorem density_integrable : Integrable G.density (cellVolume L) :=
  (G.integrated_diagonal_integrable.const_mul _).smul_measure ENNReal.ofReal_ne_top

end GroundOccupation

/-- The integrated spatial trace against a bounded multiplier, times spin two, is the
physical density pairing. The test is represented in normalized cell coordinates. -/
theorem groundOccupation_density_pairing {L : Lattice} {v : Cell → ℝ} {μ q : ℝ}
    (G : GroundOccupation L v μ q) (f : Lp ℂ ∞ μcell) :
    2 * (∫ κ, G.pair κ (DensityMatrix.multiplication f) ∂zoneMeasure) =
      (∫ x, f x * (G.density x : ℂ) ∂cellVolume L) := by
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
      rw [cellVolume, integral_smul_measure, ENNReal.toReal_ofReal hV.le, ← integral_smul]
      congr 1
      funext x
      rw [GroundOccupation.density, Complex.ofReal_mul, Complex.ofReal_inv, Complex.real_smul]
      field_simp [hV.ne']

namespace GroundOccupation

variable {L : Lattice} {v : Cell → ℝ} {μ q : ℝ} (G : GroundOccupation L v μ q)

/-- Bounded multiplier tests determine the physical density up to a null set. -/
theorem density_unique {n : Cell → ℝ} (hn : Integrable n (cellVolume L))
    (h : ∀ f : Lp ℂ ∞ μcell,
      2 * (∫ κ, G.pair κ (DensityMatrix.multiplication f) ∂zoneMeasure) =
        (∫ x, f x * (n x : ℂ) ∂cellVolume L)) :
    G.density =ᵐ[cellVolume L] n := by
  have heq : (fun x => (G.density x : ℂ)) =ᵐ[cellVolume L] fun x => (n x : ℂ) := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ G.density_integrable.ofReal hn.ofReal ?_
    intro s hs _
    let indicator := s.indicator (fun _ : Cell => (1 : ℂ))
    have hi : MemLp indicator ∞ μcell := (memLp_const (1 : ℂ)).indicator hs.nullMeasurableSet
    let f := hi.toLp indicator
    have hf : (f : Cell → ℂ) =ᵐ[cellVolume L] indicator :=
      Measure.ae_smul_measure hi.coeFn_toLp (ENNReal.ofReal L.vol)
    have htest (r : Cell → ℝ) : (∫ x, f x * (r x : ℂ) ∂cellVolume L) =
        (∫ x in s, (r x : ℂ) ∂cellVolume L) := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      by_cases hxS : x ∈ s <;> simp [hx, indicator, hxS]
    simpa only [htest] using (groundOccupation_density_pairing G f).symm.trans (h f)
  filter_upwards [heq] with x hx using Complex.ofReal_injective hx

/-- Testing against the constant multiplier one gives the integrated filling. -/
theorem density_mass : (∫ x, G.density x ∂cellVolume L) = q := by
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
  have htest : (∫ x, f x * (G.density x : ℂ) ∂cellVolume L) =
      (∫ x, (G.density x : ℂ) ∂cellVolume L) := by
    rw [cellVolume, integral_smul_measure, integral_smul_measure]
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

end GroundOccupation
end ThermalCrystals.Ground
