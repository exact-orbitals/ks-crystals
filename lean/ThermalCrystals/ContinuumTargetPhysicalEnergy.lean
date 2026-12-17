import ThermalCrystals.ContinuumTargetEnergyReadout
import ThermalCrystals.ContinuumTargetSpectralAverage

/-! Physical signed spectral-energy readout. All cell tests and their
normalization are recovered from the continuous signed Bloch integral. -/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget
attribute [local instance] Measure.Subtype.measureSpace
local notation "R" => C(Cell,ℝ)

private def normalizedCellIntegral : R →L[ℝ] ℝ :=
  L1.integralCLM.comp (ContinuousMap.toLp 1 μcell ℝ)

private theorem normalizedCellIntegral_apply (v : R) : normalizedCellIntegral v = ∫ x, v x ∂μcell := by
  change L1.integral ((ContinuousMap.toLp 1 μcell ℝ) v) = _
  rw [L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p:=1) (𝕜:=ℝ) _ v)

/-- At every chemical level the signed energy obtained by full-zone
Bochner integration passes every continuous spatial test. -/
theorem physical_energy_readout {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v d : Cell → ℝ}
    (hv : MemLp v 2 μcell) (B : BlochFDRep L β μ v d) :
    IsEnergyReadout B (physicalZoneField L (fun k : BZ => energyFibre (B.E k) β μ)) := by
  let F := fun k : BZ => energyFibre (B.E k) β μ
  have iF : Integrable F := (integrable_fibre_fields (μ:=μ) hβ hv (fun k : BZ => B.E k)).2
  intro u
  let A := normalizedCellIntegral.comp (ContinuousLinearMap.mul ℝ R u)
  have pairing (w : R) : A w = ∫ x, u x*w x ∂μcell := normalizedCellIntegral_apply (u*w)
  let test k := ∫ x, u x*(∑' i, (fd β μ ((B.E k).ε i)*(B.E k).ε i)*‖(B.E k).φ i x‖^2) ∂μcell
  have ae k : A (F k) = test k.val := by
    rw [pairing]
    apply integral_congr_ae
    filter_upwards [(fibre_fields_ae (μ:=μ) hβ hv k (B.E k)).2] with x hx
    change u x * energyFibre (B.E k) β μ x = _
    simpa only [mul_comm ((B.E k).ε _) (fd ..)] using congrArg (u x * ·) hx
  have ti : Integrable (fun k : BZ => test k.val) := (A.integrable_comp iF).congr (.of_forall ae)
  refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_BZ).mpr ti,?_⟩
  change (∫ k in BZ, test k) = L.vol * ∫ x, u x*(physicalZoneField L F x) ∂μcell
  rw [←integral_subtype measurableSet_BZ test, ←integral_congr_ae (.of_forall ae),
    A.integral_comp_comm iF,←pairing,physicalZoneField,map_smul,smul_eq_mul]
  field_simp [(vol_pos L).ne']

/-- Uniform square integral of the actual full-zone signed energy density
at the represented targets, for the same local potential and every β≥b. -/
theorem exact_target_physical_energy (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∃ C ≥ (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v d l : Cell → ℝ}, MemLp v 2 μcell →
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ B : BlochFDRep L β 0 v d,
      (∫ x, (physicalZoneField L (fun k : BZ => energyFibre (B.E k) β 0) x)^2 ∂cellMeasure L) ≤ C := by
  obtain ⟨A,hA,bound⟩ := exact_target_energy_density L (M:=M) (K:=K) hb hm
  exact ⟨A,hA,fun {β} hbβ {v d l} hv hl hbox hK B =>
    bound hbβ hv hl hbox hK B _ (physical_energy_readout (hb.trans_le hbβ) hv B)⟩

end ThermalCrystals.ContinuumTarget
