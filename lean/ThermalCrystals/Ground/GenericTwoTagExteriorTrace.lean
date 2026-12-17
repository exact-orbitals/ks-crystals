import ThermalCrystals.Ground.GenericMultiplierGroundEnergy
import ThermalCrystals.Ground.GenericTwoTagExteriorFieldGate

/-! # Configuration-space traces of localized ground columns -/

noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative
open private lintegral_sq_eq_twoColumn from ThermalCrystals.Ground.TwoColumn
open private twoTag_cutoff_gradient from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private chart_norm_sq from ThermalCrystals.Ground.GenericMultiplierGroundPoleEnergy

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "X" => ProductChartSpace 6
local notation "P" => ColumnIndex' (N-2)
local notation "K" => ColumnSpace' S (N-2)
local notation "μ" => (volume : Measure X)
local notation "ν" => columnMeasure' S (N-2)

/-- The original ensemble amplitude in the physical two-tag chart, with both spins,
the full spectator configuration and the ordered-pair multiplicity. -/
def twoColumnChartEntry (Γ : GroundCell M l hl) (hn : 2 ≤ N) (w : X × P) : ℂ :=
  Γ.twoColumnFun hn (FieldTagCutoffs.pair S w.1) w.2

theorem measurable_twoColumnChartEntry (Γ : GroundCell M l hl) (hn : 2 ≤ N) :
    Measurable (Γ.twoColumnChartEntry hn) := by
  have hp := (greenProjection_openQuotient S).continuous.measurable
  have hc := jointTagCoords.continuous.measurable
  have hpair : Measurable (FieldTagCutoffs.pair S) :=
    (hp.comp (measurable_fst.comp hc)).prodMk (hp.comp (measurable_snd.comp hc))
  change Measurable (Function.uncurry (Γ.twoColumnFun hn) ∘ fun w : X × P => (FieldTagCutoffs.pair S w.1, w.2))
  exact (Γ.twoColumnFun_stronglyMeasurable hn).measurable.comp
    ((hpair.comp measurable_fst).prodMk measurable_snd)

private theorem ae_twoColumnChartEntry (Γ : GroundCell M l hl) (hn : 2 ≤ N) :
    ∀ᵐ z ∂μ, ⇑(Γ.twoColumn hn (FieldTagCutoffs.pair S z)) =ᵐ[ν]
      fun p => Γ.twoColumnChartEntry hn (z,p) := by
  have h := ae_memLp_slice (Γ.twoColumnFun_stronglyMeasurable hn) (Γ.twoColumnFun_lintegral_lt_top hn)
  have hpair := ae_twoHoleChart S 0 0 h
  simp only [zero_add] at hpair
  exact (jointTagCoords_preserving.quasiMeasurePreserving.ae hpair).mono fun z hz => coeFn_curryL2 hz

private theorem measurable_configFactor (a : X → ℝ) (ha : Measurable a) (g : GateKinetic.Rep (N-2)) :
    Measurable (fun w : X × P => a w.1*g w.2.2.2.2) :=
  (ha.comp measurable_fst).mul (g.continuous.measurable.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

/-- Squared norm of a native chart column equals its scalar configuration trace.
The tag multiplier may be a cutoff or any one of its Cartesian derivatives. -/
theorem twoColumn_chart_factor_trace (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (a : X → ℝ) (ha : Measurable a) (g : GateKinetic.Rep (N-2))
    (v : Lp K 2 μ) (hv : ⇑v =ᵐ[μ] fun z =>
      twoHoleColumnMult S g (a z • Γ.twoColumn hn (FieldTagCutoffs.pair S z))) :
    ENNReal.ofReal (‖v‖^2) = ∫⁻ w : X × P,
      ENNReal.ofReal ((a w.1*g w.2.2.2.2)^2*‖Γ.twoColumnChartEntry hn w‖^2) ∂(μ).prod ν := by
  have hm := (measurable_configFactor a ha g).pow_const 2
  have he := (Γ.measurable_twoColumnChartEntry hn).norm.pow_const 2
  rw [chart_norm_sq, ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v))
    (.of_forall fun _ => sq_nonneg _), lintegral_prod (fun w : X × P => ENNReal.ofReal ((a w.1*g w.2.2.2.2)^2*‖Γ.twoColumnChartEntry hn w‖^2)) (hm.mul he).ennreal_ofReal.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hv, Γ.ae_twoColumnChartEntry hn] with z vz fz
  rw [←lintegral_sq_eq_twoColumn]
  apply lintegral_congr_ae
  let F := Γ.twoColumn hn (FieldTagCutoffs.pair S z)
  filter_upwards [twoHoleColumnMult_ae g (a z • F), Lp.coeFn_smul (a z) F, fz] with p hp sp fp
  rw [vz]
  change ‖twoHoleColumnMult S g (a z • F) p‖ₑ^2 = _
  rw [hp, sp, Pi.smul_apply, fp]
  rw [←ofReal_norm, ←ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, mul_pow, sq_abs]
  ring

/-- The joint cutoff has measurable first derivatives on the packed physical chart. -/
theorem _root_.ThermalCrystals.Ground.FieldTagCutoffs.measurable_delta
    (c : FieldTagCutoffs S) (j : Fin 6) : Measurable (c.delta j) := by
  change Measurable (fun z : X => c.delta j z)
  refine Fin.addCases (m:=3) (n:=3) (fun i => ?_) (fun i => ?_) j
  · simp only [FieldTagCutoffs.delta, Fin.addCases_left]
    exact ((((twoTag_cutoff_gradient c.sx c.cx i).1).comp (continuous_fst.comp jointTagCoords.continuous)).mul
      (c.sy.continuous.comp (continuous_snd.comp jointTagCoords.continuous))).measurable
  · simp only [FieldTagCutoffs.delta, Fin.addCases_right]
    exact ((c.sx.continuous.comp (continuous_fst.comp jointTagCoords.continuous)).mul
      (((twoTag_cutoff_gradient c.sy c.cy i).1).comp (continuous_snd.comp jointTagCoords.continuous))).measurable

theorem twoColumn_chart_mass_trace (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (c : FieldTagCutoffs S) (g : GateKinetic.Rep (N-2)) :
    ENNReal.ofReal (‖Γ.fieldChartValue hn c (twoHoleColumnMult S g) Γ.cell.ψ‖^2) =
      ∫⁻ w : X × P, ENNReal.ofReal ((jointTagCutoff c.χ c.η w.1*g w.2.2.2.2)^2*
        ‖Γ.twoColumnChartEntry hn w‖^2) ∂(μ).prod ν := by
  apply Γ.twoColumn_chart_factor_trace hn
  · exact ((c.sx.continuous.comp (continuous_fst.comp jointTagCoords.continuous)).mul
      (c.sy.continuous.comp (continuous_snd.comp jointTagCoords.continuous))).measurable
  · exact Γ.fieldChartValue_ae hn c _ _

theorem twoColumn_chart_tag_derivative_trace (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (c : FieldTagCutoffs S) (g : GateKinetic.Rep (N-2)) (j : Fin 6) :
    ENNReal.ofReal (‖Γ.fieldChartMaskD hn c (twoHoleColumnMult S g) j Γ.cell.ψ‖^2) =
      ∫⁻ w : X × P, ENNReal.ofReal ((c.delta j w.1*g w.2.2.2.2)^2*
        ‖Γ.twoColumnChartEntry hn w‖^2) ∂(μ).prod ν :=
  Γ.twoColumn_chart_factor_trace hn _ (c.measurable_delta j) _ _ (Γ.fieldChartMaskD_ae hn c _ j _)

/-- Square integrability of the scalar joint column on the next padded chart,
including its spectator multiplier. -/
theorem memLp_twoColumnChartEntry_mask (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (c : FieldTagCutoffs S) (g : GateKinetic.Rep (N-2)) :
    MemLp (fun w : X × P => (jointTagCutoff c.χ c.η w.1*g w.2.2.2.2) •
      Γ.twoColumnChartEntry hn w) 2 ((μ).prod ν) := by
  have hm : Measurable (jointTagCutoff c.χ c.η) :=
    ((c.sx.continuous.comp (continuous_fst.comp jointTagCoords.continuous)).mul
      (c.sy.continuous.comp (continuous_snd.comp jointTagCoords.continuous))).measurable
  have meas := (measurable_configFactor _ hm g).smul (Γ.measurable_twoColumnChartEntry hn)
  apply (memLp_two_iff_lintegral meas.aestronglyMeasurable).mpr
  calc
    _ = ∫⁻ w : X × P, ENNReal.ofReal ((jointTagCutoff c.χ c.η w.1*g w.2.2.2.2)^2*
        ‖Γ.twoColumnChartEntry hn w‖^2) ∂(μ).prod ν := by
      apply lintegral_congr
      intro w
      rw [←ofReal_norm, ←ENNReal.ofReal_pow (norm_nonneg _)]
      simp [mul_pow]
    _ = _ := (Γ.twoColumn_chart_mass_trace hn c g).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

end GroundCell
end ThermalCrystals.Ground
