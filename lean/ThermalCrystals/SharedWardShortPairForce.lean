import ThermalCrystals.SharedWardElectronicForce
import ThermalCrystals.SharedWardSingularPair

/-! # Short pair force: chart form of the periodized short defect

First step toward discharging `UniformShortPairForce`: once a supercell chart
contains the support of the short Newton defect, its `greenPeriodize` and
`periodizedSmear` periodizations agree almost everywhere on the cell. This is
the form in which the weak first variation `periodic_short_pair_ward` is stated.
The per-pair rewrite of the Ward row and the uniform `L^(3/2)` bound on the
resulting expected singular force are not done here. -/
noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- On a chart containing the support, the two periodizations agree a.e. -/
theorem greenPeriodize_ae_periodizedSmear (S : Lattice) (b : Fin 3 → ℝ) {f : Phys → ℝ}
    (hf : Integrable f volume) (hm : Measurable f) (hc : HasCompactSupport f)
    (supp : tsupport f ⊆ hardyChartRegion S b) (hg : Integrable (greenPeriodize S f) μcell) :
    greenPeriodize S f =ᵐ[μcell] periodizedSmear S f := by
  let P := hardyChartPosition S b
  let ν := cellMeasure S
  have mp := measurePreserving_hardyChartPosition S b
  have inv := chart_relative_inverse S b
  have val (θ : Cell) : periodizedSmear S f θ = f (P θ) := periodized_chart_value S b supp θ
  have vol0 : ENNReal.ofReal S.vol ≠ 0 := by simpa using vol_pos S
  have ac : μcell ≪ ν := Measure.absolutelyContinuous_smul vol0
  have ac' : ν ≪ μcell := Measure.smul_absolutelyContinuous
  have hgν : Integrable (greenPeriodize S f) ν := hg.smul_measure ENNReal.ofReal_ne_top
  have hpν : Integrable (periodizedSmear S f) ν := by
    have := mp.integrable_comp_of_integrable (hf.integrableOn (s := hardyChartRegion S b))
    exact this.congr (ae_of_all _ fun θ => (val θ).symm)
  apply ac.ae_eq
  apply hgν.ae_eq_of_forall_setIntegral_eq _ _ hpν
  intro s hs _
  let g : Cell → ℝ := s.indicator fun _ => 1
  have mg : Measurable g := measurable_const.indicator hs
  have lift_eq (y : Phys) : S.lift g y = g (greenProjection S y) := rfl
  have mproj : Measurable (greenProjection S) := by
    exact measurable_liftId S
  have hfg : Integrable (fun y => f y • S.lift g y) volume := by
    refine hf.norm.mono' (hm.smul (mg.comp mproj)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [lift_eq, norm_smul]
    have : ‖g (greenProjection S y)‖ ≤ 1 := by
      by_cases h : greenProjection S y ∈ s <;> simp [g, h]
    calc ‖f y‖ * ‖g (greenProjection S y)‖ ≤ ‖f y‖ * 1 := by gcongr
      _ = ‖f y‖ := mul_one _
  have left := greenPeriodize_pairing (E := ℝ) S hc hfg
  have right : (∫ θ, periodizedSmear S f θ • g θ ∂ν) = ∫ y, f y • S.lift g y := by
    have hF : AEStronglyMeasurable (fun y => f y • g (greenProjection S y))
        (Measure.map P ν) := (hm.smul (mg.comp mproj)).aestronglyMeasurable
    have e1 : (∫ θ, periodizedSmear S f θ • g θ ∂ν) =
        ∫ y in hardyChartRegion S b, f y • g (greenProjection S y) := by
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hF]
      exact integral_congr_ae (ae_of_all _ fun θ => by
        simp only [val, P, inv.2 θ])
    rw [e1]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (supp h)), zero_smul]
  have ind (F : Cell → ℝ) : (∫ θ in s, F θ ∂ν) = ∫ θ, F θ • g θ ∂ν := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (ae_of_all _ fun θ => by
      by_cases h : θ ∈ s <;> simp [g, h])
  rw [ind, ind, right]
  exact left

end ThermalCrystals.PhysicalBoundary
