module

public import ThermalCrystals.ForceBalanceRelativeDensity
public import ThermalCrystals.FoldedDensityRegularity

/-! # Singular functions of the relative position are integrable -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.ForceBalance
variable {N : ℕ}

/-- The density of the relative position of two electrons is continuous. -/
theorem relative_square_continuous (S : Lattice) (i j : Fin N) (ne : j≠i) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) :
    ∃ D : C(Cell,ℝ), Measure.map (fun q : SectorConfig N => (q i).1-(q j).1)
      ((fermionConfigMeasure S N).withDensity fun q => ENNReal.ofReal (‖u q‖^2)) =
      μcell.withDensity (fun x => ENNReal.ofReal (D x)) := by
  obtain ⟨d,hi,hs,rep⟩ := relative_square_fourier S i j ne u hu
  obtain ⟨_,_,synth⟩ := Interacting.folded_density_synthesis S
  obtain ⟨D,_,ae,_,_,_,_⟩ := synth hi hs le_rfl
  exact ⟨D,rep.trans (withDensity_congr_ae (ae.mono fun _ h => congrArg ENNReal.ofReal h))⟩

/-- An integrable function of the relative position is integrable with respect to `|u|²`, for
equal and opposite spins. -/
theorem relative_force_integrable (S : Lattice) (i j : Fin N) (ne : j≠i) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) {f : Cell → ℝ} (mf : Measurable f) (hf : Integrable f μcell) :
    Integrable (fun q => ‖u q‖^2 * f ((q i).1-(q j).1)) (fermionConfigMeasure S N) := by
  let μ := fermionConfigMeasure S N
  let V q := (‖u q‖^2).toNNReal
  let δ (q : SectorConfig N) := (q i).1-(q j).1
  have mv : Measurable V := ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).real_toNNReal
  have md : Measurable δ := by dsimp [δ]; fun_prop
  obtain ⟨D,rep⟩ := relative_square_continuous S i j ne u hu
  have d : Measurable (fun x => (D x).toNNReal) := D.continuous.measurable.real_toNNReal
  have bounded : Integrable (fun x => ((D x).toNNReal:ℝ) • f x) μcell := by
    let g : C(Cell,ℝ) := ⟨fun x => ((D x).toNNReal:ℝ),by fun_prop⟩
    exact hf.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ fun x => g.norm_coe_le_norm x)
  have target := (integrable_withDensity_iff_integrable_coe_smul d).2 bounded
  change Integrable f (μcell.withDensity (fun x => ENNReal.ofReal (D x))) at target
  rw [←rep] at target
  have pull := (integrable_map_measure mf.aestronglyMeasurable md.aemeasurable).mp target
  have out := (integrable_withDensity_iff_integrable_coe_smul mv).1 pull
  simpa only [V,δ,Function.comp_apply,Real.coe_toNNReal _ (sq_nonneg _),smul_eq_mul] using out

/-- A square integrable function of the relative position times `u` is square integrable. -/
theorem relative_potential_column (S : Lattice) (i j : Fin N) (ne : j≠i) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) {f : Cell → ℝ} (mf : Measurable f) (hf : MemLp f 2 μcell) :
    MemLp (fun q => f ((q i).1-(q j).1)*‖u q‖) 2 (fermionConfigMeasure S N) := by
  let δ (q : SectorConfig N) := (q i).1-(q j).1
  have md : Measurable δ := by dsimp only [δ]; fun_prop
  apply (memLp_two_iff_integrable_sq ((mf.comp md).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).norm)).mpr
  have hi := relative_force_integrable S i j ne u hu (mf.pow_const 2) hf.integrable_sq
  apply hi.congr
  exact ae_of_all _ fun q => by simp only [Pi.mul_apply, Function.comp_apply, δ]; ring

end ThermalCrystals.ForceBalance
