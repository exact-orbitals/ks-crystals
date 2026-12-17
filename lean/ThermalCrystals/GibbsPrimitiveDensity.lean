import ThermalCrystals.GibbsCellMass
import ThermalCrystals.ClampedChargePeriodicity

/-! # The physical folded density of the canonical Gibbs state -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Density with respect to physical primitive volume, with all electronic tags and spins traced. -/
def GibbsCell.primitiveDensity (B : GibbsCell M β l hl) (x : Cell) : ℝ :=
  (B.primitiveMeasure.rnDeriv (cellMeasure Λ) x).toReal

theorem GibbsCell.primitiveMeasure_ac (B : GibbsCell M β l hl) : B.primitiveMeasure ≪ cellMeasure Λ := by
  let S := Λ.supercell l hl
  have base : B.configurationLaw ≪ fermionConfigMeasure S (M.q*l^3) :=
    Measure.absolutelyContinuous_sum_left fun j => (withDensity_absolutelyContinuous _ _).smul_left _
  have one : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) (cellMeasure S) :=
    Measure.quasiMeasurePreserving_fst
  have fold := cellFold_preserving l hl
  have tag (i : Fin (M.q*l^3)) : QuasiMeasurePreserving (fun x => l • (x i).1)
      B.configurationLaw μcell := by
    exact ((fold.quasiMeasurePreserving.comp (one.mono_right Measure.smul_absolutelyContinuous)).comp
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (M.q*l^3) => spaceSpinMeasure S) i)).mono_left base
  unfold GibbsCell.primitiveMeasure
  rw [← Measure.sum_fintype]
  exact ((Measure.absolutelyContinuous_sum_left fun i => (tag i).absolutelyContinuous).smul_left _).trans
    (Measure.absolutelyContinuous_smul (by simpa using vol_pos Λ))

theorem GibbsCell.primitiveDensity_represents (B : GibbsCell M β l hl) :
    B.primitiveMeasure = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (B.primitiveDensity x)) := by
  let : IsFiniteMeasure B.primitiveMeasure := ⟨by simp [B.mass]⟩
  calc
    B.primitiveMeasure = (cellMeasure Λ).withDensity (B.primitiveMeasure.rnDeriv (cellMeasure Λ)) :=
      (Measure.withDensity_rnDeriv_eq _ _ B.primitiveMeasure_ac).symm
    _ = _ := withDensity_congr_ae ((Measure.rnDeriv_lt_top _ _).mono fun x hx =>
      (ENNReal.ofReal_toReal hx.ne).symm)

theorem GibbsCell.measurable_primitiveDensity (B : GibbsCell M β l hl) :
    Measurable B.primitiveDensity := (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Every continuous probe sees the physical normalization of the very same folded density. -/
theorem GibbsCell.primitiveDensity_test (B : GibbsCell M β l hl) (h : C(Cell,ℝ)) :
    (∫ x, h x ∂B.primitiveMeasure) = Λ.vol * ∫ x, B.primitiveDensity x * h x ∂μcell := by
  conv_lhs => rw [B.primitiveDensity_represents]
  rw [integral_withDensity_eq_integral_toReal_smul₀ B.measurable_primitiveDensity.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hp (x : Cell) : 0 ≤ B.primitiveDensity x := ENNReal.toReal_nonneg
  simp only [ENNReal.toReal_ofReal (hp _),
    cellMeasure,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (vol_pos Λ).le]

/-- The true folded tag expectation is the density Fourier coefficient multiplied by
the physical primitive volume. All spin labels remain in the canonical joint law. -/
theorem GibbsCell.primitiveDensity_coeff (B : GibbsCell M β l hl) (n : Fin 3 → ℤ) :
    (Λ.vol : ℂ) * coeff (fun x => (B.primitiveDensity x : ℂ)) n =
      (((l:ℝ)^3)⁻¹ : ℝ) • ∑ i : Fin (M.q*l^3),
        ∫ x, UnitAddTorus.mFourier (-n) (l • (x i).1) ∂B.configurationLaw := by
  let z := UnitAddTorus.mFourier (-n)
  let q (i : Fin (M.q*l^3)) (x : SectorConfig (M.q*l^3)) := l • (x i).1
  have qm i : Measurable (q i) := by dsimp [q]; fun_prop
  have hp (x : Cell) : 0 ≤ B.primitiveDensity x := ENNReal.toReal_nonneg
  have test : (∫ x, z x ∂B.primitiveMeasure) =
      (Λ.vol : ℂ) * coeff (fun x => (B.primitiveDensity x : ℂ)) n := by
    conv_lhs => rw [B.primitiveDensity_represents]
    rw [integral_withDensity_eq_integral_toReal_smul₀
      B.measurable_primitiveDensity.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _),cellMeasure,integral_smul_measure,
      ENNReal.toReal_ofReal (vol_pos Λ).le,Complex.real_smul,coeff,z]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [← test, GibbsCell.primitiveMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),integral_finsetSum_measure]
  · congr 1
    exact Finset.sum_congr rfl fun i _ => integral_map (qm i).aemeasurable z.continuous.aestronglyMeasurable
  · intro i _
    exact z.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

end ThermalCrystals.PhysicalBoundary
